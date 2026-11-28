#define BLYNK_TEMPLATE_ID   "TMPL659c-cKRm"
#define BLYNK_TEMPLATE_NAME "Smart Wearable Fall Detector"
#define BLYNK_AUTH_TOKEN    "lyjd-dddj3vGGMtC5OF333gF1dJTBNcK"
char ssid[] = "ya";
char pass[] = "kecipakkecipuk";

#define BLYNK_PRINT Serial

#include <Arduino.h>
#include <Wire.h>
#include <WiFi.h>
#include <WiFiClient.h>
#include <BlynkSimpleEsp32.h>
#include <esp_timer.h>
#include <math.h>

// Pin
const uint8_t PIN_SDA      = 21;
const uint8_t PIN_SCL      = 22;
const uint8_t PIN_BUZZER_A = 23;   // ke pin + buzzer
const uint8_t PIN_BUZZER_B = 19;   // ke pin - buzzer (diferensial, bukan GND)
const uint8_t PIN_LED      = 2;

// Threshold
const float FALL_ACC_G     = 3.0f;    // a_total >= ini (JATUH)       [g]
const float FALL_GYRO_DPS  = 150.0f;  // gyro    >= ini (JATUH)       [deg/s]
const float WARN_ACC_G     = 1.8f;    // a_total >= ini (PERINGATAN)  [g]
const float WARN_GYRO_DPS  = 100.0f;  // gyro    >= ini (PERINGATAN)  [deg/s]

// Selisih waktu maksimum puncak accel dan gyro agar dihitung jatuh (0 = harus sampel yang sama)
const uint32_t COINCIDENCE_MS = 100;

// Lama PERINGATAN ditahan setelah kondisi terakhir
const uint32_t WARN_HOLD_MS   = 500;
// Jeda arming setelah reset V3 (cegah pemicu ulang dari ekor kejadian)
const uint32_t REARM_MS       = 1000;

// Blynk datastream
const float    BLYNK_A_MAX   = 10.0f;   // V0 Double 0-10 g
const float    BLYNK_G_MAX   = 360.0f;  // V1 Double 0-360 deg/s
const uint32_t TELEMETRY_MS  = 500;     // jangan diturunkan (batas laju Blynk)
const bool     TELEMETRY_PEAK_HOLD = true;  // true = kirim puncak, false = nilai sesaat

const char* TXT_AMAN         = "✅ AMAN";
const char* TXT_PERINGATAN   = "⚠️ PERINGATAN";
const char* TXT_JATUH        = "🚨 JATUH";
const char* TXT_SENSOR_ERROR = "⚠️ SENSOR ERROR";   // MPU6050 tidak terbaca

// Sampling dan bus
const uint32_t SAMPLE_PERIOD_US  = 5000;    // 200 Hz
const uint32_t I2C_HZ            = 100000;  // 100 kHz; naikkan ke 400000 bila kabel pendek
const uint32_t SENSOR_RETRY_MS   = 250;
const uint8_t  SENSOR_FAIL_LIMIT = 10;      // gagal baca berturut-turut sebelum retry mode

// Sensor error
const uint32_t SENSOR_ERROR_NOTIFY_AFTER_MS = 5000;  // notifikasi push hanya bila gangguan lebih lama dari ini
const bool     SENSOR_ERROR_BEEP           = false;  // false = buzzer diam (LED tetap kedip lambat)
const uint32_t SENSOR_ERROR_BEEP_PERIOD_MS = 5000;   // satu bip tiap 5 detik
const uint32_t SENSOR_ERROR_BEEP_ON_MS     = 120;    // lama bip
const uint16_t SENSOR_ERROR_BEEP_FREQ_HZ   = 1200;   // beda dari nada PERINGATAN/JATUH

// Diagnostik
const uint32_t DEBUG_PRINT_MS = 250;   // 0 = matikan log sensor
const uint32_t NET_PRINT_MS   = 3000;  // 0 = matikan log jaringan

// Timing umpan balik lokal (frekuensi disetel ke resonansi piezo pasif 12 mm)
const uint32_t LED_WARN_BLINK_MS    = 150;
const uint32_t WARN_CHIRP_PERIOD_MS = 500;
const uint32_t WARN_CHIRP_ON_MS     = 100;
const uint16_t WARN_FREQ_HZ         = 2500;
const uint16_t ALARM_FREQ1_HZ       = 2450;
const uint16_t ALARM_FREQ2_HZ       = 2750;
const uint32_t ALARM_TONE_MS        = 250;

// MPU6050
const uint8_t MPU_ADDR = 0x68;
const float GYRO_LSB_TABLE[4] = {131.0f, 65.5f, 32.8f, 16.4f};  // FS_SEL 0..3
static float accLsbPerG    = 4096.0f;   // diperbarui dari register saat init
static float gyroLsbPerDps = 65.5f;

// State
enum : uint8_t { STATE_AMAN = 0, STATE_PERINGATAN = 1, STATE_JATUH = 2 };

// Shared antar-core
volatile uint8_t  gState            = STATE_AMAN;
volatile uint32_t gStateSeq         = 0;      // naik tiap state / sensorOk berubah
volatile float    gA                = 1.0f;
volatile float    gG                = 0.0f;
volatile bool     gResetRequested   = false;  // diset Blynk, diproses di loop()
volatile bool     gFallEventPending = false;  // diset loop(), dikirim Blynk task
volatile bool     sensorOk          = false;  // true setelah sampel valid pertama
volatile uint32_t gSensorNotifySeq  = 0;      // naik saat gangguan > NOTIFY_AFTER_MS

static portMUX_TYPE peakMux = portMUX_INITIALIZER_UNLOCKED;
static float pkA = 0.0f, pkG = 0.0f;          // puncak sejak telemetri terakhir

// Internal (Core 1)
static const int64_t NEVER = -1000000000LL;
static uint8_t  failCount      = 0;
static int64_t  warmupUntilMs  = 0;
static int64_t  nextRetryMs    = 0;
static uint32_t lastSampleUs   = 0;
static int64_t  stateEntryMs   = 0;
static int64_t  lastAccFallMs  = NEVER;
static int64_t  lastGyroFallMs = NEVER;
static int64_t  lastWarnMs     = NEVER;
static int64_t  rearmUntilMs   = 0;
static int      lastBuzzFreq   = -1;
static int64_t  sensorFaultSinceMs  = 0;      // awal gangguan sensor saat ini
static bool     sensorFaultNotified = false;  // sudah memicu notifikasi pada gangguan ini
// Gating sampling (bus dan register siap). Beda dengan sensorOk yang baru true
// setelah ada sampel valid pertama.
static bool     sensorInit          = false;

// Internal (Blynk task)
static uint32_t sentSeq = 0;
static uint32_t sentSensorNotifySeq = 0;

BlynkTimer timer;

// Helper
static inline int64_t ms() { return esp_timer_get_time() / 1000; }

static const char* statusText(uint8_t s) {
  switch (s) {
    case STATE_AMAN:       return TXT_AMAN;
    case STATE_PERINGATAN: return TXT_PERINGATAN;
    default:               return TXT_JATUH;
  }
}

// Penentu teks V2. Prioritas: JATUH terkunci > SENSOR ERROR > status deteksi biasa.
// Alarm jatuh yang sudah terkunci tidak boleh tertutup oleh error sensor.
static const char* displayStatus() {
  const uint8_t s = gState;
  if (s == STATE_JATUH) return TXT_JATUH;
  if (!sensorOk)        return TXT_SENSOR_ERROR;
  return statusText(s);
}

// Driver MPU6050
static void i2cRestart() {
  Wire.end();
  Wire.begin(PIN_SDA, PIN_SCL);
  Wire.setClock(I2C_HZ);
  Wire.setTimeOut(20);
}

static bool mpuWrite(uint8_t reg, uint8_t val) {
  Wire.beginTransmission(MPU_ADDR);
  Wire.write(reg);
  Wire.write(val);
  return Wire.endTransmission() == 0;
}

static bool mpuReadReg(uint8_t reg, uint8_t &val) {
  Wire.beginTransmission(MPU_ADDR);
  Wire.write(reg);
  if (Wire.endTransmission(false) != 0) return false;
  if (Wire.requestFrom((uint8_t)MPU_ADDR, (uint8_t)1) != 1) return false;
  val = Wire.read();
  return true;
}

static bool mpuInit() {
  if (!mpuWrite(0x6B, 0x01)) return false;           // wake, clock = PLL gyro X

  uint8_t who = 0;
  if (!mpuReadReg(0x75, who)) return false;
  if (who != 0x68) Serial.printf("[MPU] WHO_AM_I=0x%02X (expected 0x68), continuing\n", who);

  bool ok = true;
  ok &= mpuWrite(0x1A, 0x02);   // DLPF ~94 Hz
  ok &= mpuWrite(0x19, 0x04);   // 1 kHz / (1+4) = 200 Hz
  ok &= mpuWrite(0x1B, 0x08);   // gyro +-500 deg/s
  ok &= mpuWrite(0x1C, 0x10);   // accel +-8 g
  if (!ok) return false;

  uint8_t accCfg = 0, gyroCfg = 0;
  if (!mpuReadReg(0x1C, accCfg) || !mpuReadReg(0x1B, gyroCfg)) return false;
  accLsbPerG    = 16384.0f / (float)(1 << ((accCfg >> 3) & 0x03));
  gyroLsbPerDps = GYRO_LSB_TABLE[(gyroCfg >> 3) & 0x03];
  Serial.printf("[MPU] ACCEL_CONFIG=0x%02X (%.0f LSB/g), GYRO_CONFIG=0x%02X (%.1f LSB/dps)\n",
                accCfg, accLsbPerG, gyroCfg, gyroLsbPerDps);
  return true;
}

static bool mpuRead(float &ax, float &ay, float &az, float &gx, float &gy, float &gz) {
  Wire.beginTransmission(MPU_ADDR);
  Wire.write(0x3B);
  if (Wire.endTransmission(false) != 0) return false;
  if (Wire.requestFrom((uint8_t)MPU_ADDR, (uint8_t)14) != 14) return false;
  int16_t r[7];
  for (int i = 0; i < 7; i++) {
    uint8_t hi = Wire.read();
    uint8_t lo = Wire.read();
    r[i] = (int16_t)((hi << 8) | lo);
  }
  ax = r[0] / accLsbPerG;     ay = r[1] / accLsbPerG;     az = r[2] / accLsbPerG;
  gx = r[4] / gyroLsbPerDps;  gy = r[5] / gyroLsbPerDps;  gz = r[6] / gyroLsbPerDps;
  return true;
}

// State machine
static void enterState(uint8_t s) {
  gState = s;
  stateEntryMs = ms();
  switch (s) {
    case STATE_AMAN:
      Serial.println("[STATE] AMAN");
      break;
    case STATE_PERINGATAN:
      Serial.printf("[STATE] PERINGATAN  a=%.2f g  gyro=%.1f dps\n", (double)gA, (double)gG);
      break;
    case STATE_JATUH:
      gFallEventPending = true;   // satu notifikasi per insiden (diset sebelum seq naik)
      Serial.printf("[STATE] JATUH  a=%.2f g  gyro=%.1f dps\n", (double)gA, (double)gG);
      break;
  }
  gStateSeq = gStateSeq + 1;      // beri tahu Blynk task: kirim status sekarang
}

// Satu-satunya tempat sensorOk diubah; hanya dipanggil dari Core 1.
// Core 1 satu-satunya penulis gStateSeq, jadi increment tanpa lock.
// Urutan: set sensorOk dulu, baru naikkan seq.
static void setSensorOk(bool ok) {
  if (sensorOk == ok) return;
  if (!ok) {
    sensorFaultSinceMs  = ms();   // dasar timer notifikasi dan bip
    sensorFaultNotified = false;
  }
  sensorOk  = ok;
  gStateSeq = gStateSeq + 1;      // V2 dikirim sekarang, tidak menunggu timer 500 ms
  Serial.println(ok ? "[SENSOR] OK" : "[SENSOR] ERROR -> V2 = SENSOR ERROR");
}

// Picu notifikasi sensor_error sekali per gangguan bila sudah > NOTIFY_AFTER_MS.
// Pengiriman dilakukan Blynk task (Core 0) lewat gSensorNotifySeq.
static void checkSensorErrorNotify(int64_t now) {
  if (sensorOk || sensorFaultNotified) return;
  if (now - sensorFaultSinceMs > (int64_t)SENSOR_ERROR_NOTIFY_AFTER_MS) {
    sensorFaultNotified = true;
    gSensorNotifySeq = gSensorNotifySeq + 1;
    Serial.printf("[SENSOR] gangguan > %lu ms -> notifikasi sensor_error\n",
                  (unsigned long)SENSOR_ERROR_NOTIFY_AFTER_MS);
  }
}

static void sensorFailed(const char* why) {
  if (++failCount >= SENSOR_FAIL_LIMIT) {
    sensorInit = false;           // kembali ke retry mode
    setSensorOk(false);
    nextRetryMs = 0;              // coba pulih segera
    Serial.printf("[MPU] %s -> retry mode\n", why);
  }
}

static void processSample(int64_t now) {
  float ax, ay, az, gx, gy, gz;
  if (!mpuRead(ax, ay, az, gx, gy, gz)) { sensorFailed("read failed"); return; }
  const float A = sqrtf(ax * ax + ay * ay + az * az);   // a_total [g]
  const float G = sqrtf(gx * gx + gy * gy + gz * gz);   // gyro    [deg/s]
  if (A < 0.01f) { sensorFailed("zero data"); return; } // bus beku / sensor mati
  failCount = 0;
  if (!sensorOk) setSensorOk(true);                     // pulih = sampel valid pertama
  gA = A; gG = G;

  // Puncak untuk telemetri Blynk
  portENTER_CRITICAL(&peakMux);
  if (A > pkA) pkA = A;
  if (G > pkG) pkG = G;
  portEXIT_CRITICAL(&peakMux);

  // Log diagnostik: puncak per DEBUG_PRINT_MS
  if (DEBUG_PRINT_MS > 0) {
    static float dA = 0, dG = 0;
    static int64_t lastDbg = 0;
    if (A > dA) dA = A;
    if (G > dG) dG = G;
    if (now - lastDbg >= (int64_t)DEBUG_PRINT_MS) {
      Serial.printf("A=%.2f G=%.1f | peakA=%.2f peakG=%.1f | state=%d\n",
                    A, G, dA, dG, (int)gState);
      dA = dG = 0; lastDbg = now;
    }
  }

  if (gState == STATE_JATUH) return;     // latching: keluar hanya via reset V3
  if (now < rearmUntilMs)    return;     // jeda setelah reset

  if (A >= FALL_ACC_G)    lastAccFallMs  = now;
  if (G >= FALL_GYRO_DPS) lastGyroFallMs = now;

  const bool fallCond = (now - lastAccFallMs  <= (int64_t)COINCIDENCE_MS) &&
                        (now - lastGyroFallMs <= (int64_t)COINCIDENCE_MS);
  const bool warnCond = (A >= WARN_ACC_G) || (G >= WARN_GYRO_DPS);

  if (fallCond) {                                   // a >= 3.0g && gyro >= 150
    enterState(STATE_JATUH);
  } else if (warnCond) {                            // a >= 1.8g || gyro >= 100
    lastWarnMs = now;
    if (gState != STATE_PERINGATAN) enterState(STATE_PERINGATAN);
  } else if (gState == STATE_PERINGATAN &&
             (now - lastWarnMs) >= (int64_t)WARN_HOLD_MS) {
    enterState(STATE_AMAN);                         // normal
  }
}

// Reset V3: hanya menghapus alarm (JATUH -> AMAN). sensorOk tidak disentuh,
// jadi bila sensor masih mati, displayStatus() tetap SENSOR ERROR.
static void handleReset(int64_t now) {
  if (!gResetRequested) return;
  gResetRequested   = false;
  gFallEventPending = false;
  lastAccFallMs = lastGyroFallMs = lastWarnMs = NEVER;
  rearmUntilMs  = now + REARM_MS;
  if (gState != STATE_AMAN) enterState(STATE_AMAN);
}

// Output lokal (non-blocking)
// Buzzer diferensial: pin B memakai sinyal PWM yang sama dengan pin A tetapi
// dibalik saat bunyi (6,6 V peak-to-peak). Saat diam kedua pin LOW, tanpa DC bias.
static void setBuzzer(int freq) {
  if (freq == lastBuzzFreq) return;
  lastBuzzFreq = freq;
  if (freq == 0) {
    ledcOutputInvert(PIN_BUZZER_B, false);
    ledcWriteTone(PIN_BUZZER_A, 0);
  } else {
    ledcOutputInvert(PIN_BUZZER_B, true);
    ledcWriteTone(PIN_BUZZER_A, freq);
  }
}

static void updateOutputs(int64_t now) {
  // Tampilkan error lokal bila belum ada sampel valid, kecuali selama warm-up
  // 100 ms setelah init sukses (cegah LED/bip palsu saat boot).
  const bool ok = sensorOk || (sensorInit && now < warmupUntilMs);
  bool led = false;
  int  freq = 0;
  const int64_t t = now - stateEntryMs;

  switch (gState) {
    case STATE_AMAN:
      if (!ok) {                                         // SENSOR ERROR
        led = ((now / 1000) % 2) == 0;                   // kedip lambat
        if (SENSOR_ERROR_BEEP) {                         // bip opsional tiap 5 detik
          const int64_t te = now - sensorFaultSinceMs;
          if (te >= 0 && (te % (int64_t)SENSOR_ERROR_BEEP_PERIOD_MS) <
                         (int64_t)SENSOR_ERROR_BEEP_ON_MS)
            freq = SENSOR_ERROR_BEEP_FREQ_HZ;
        }
      }
      break;
    case STATE_PERINGATAN:
      led  = ((t / LED_WARN_BLINK_MS) % 2) == 0;
      freq = ((t % WARN_CHIRP_PERIOD_MS) < WARN_CHIRP_ON_MS) ? WARN_FREQ_HZ : 0;
      break;
    case STATE_JATUH:
      led  = true;                                       // menyala solid
      freq = (((t / ALARM_TONE_MS) % 2) == 0) ? ALARM_FREQ1_HZ : ALARM_FREQ2_HZ;
      break;
  }
  digitalWrite(PIN_LED, led ? HIGH : LOW);
  setBuzzer(freq);
}

// Blynk
// Kirim status V2 (+ notifikasi push sekali per insiden jatuh / per gangguan sensor)
static void pushStatus() {
  Blynk.virtualWrite(V2, displayStatus());
  if (gFallEventPending) {
    gFallEventPending = false;
    Blynk.logEvent("fall_detected", "Darurat! Lansia terdeteksi jatuh!");
  }
  const uint32_t ns = gSensorNotifySeq;
  if (ns != sentSensorNotifySeq) {
    sentSensorNotifySeq = ns;
    // Kirim hanya bila sensor masih error (jangan kirim notifikasi basi setelah pulih)
    if (!sensorOk) Blynk.logEvent("sensor_error", "Peringatan! Sensor MPU6050 tidak terbaca");
  }
}

BLYNK_CONNECTED() {
  Blynk.virtualWrite(V3, 0);
  sentSeq = gStateSeq;
  pushStatus();                  // sinkronkan dashboard setelah (re)connect
}

// V3 (Integer 0-1): caregiver reset -> matikan buzzer/LED, status kembali AMAN
// (bila sensor masih mati, V2 tetap SENSOR ERROR; lihat handleReset)
BLYNK_WRITE(V3) {
  if (param.asInt() == 1) {
    gResetRequested = true;
    Blynk.virtualWrite(V3, 0);   // kembalikan switch ke OFF
  }
}

static void sendTelemetry() {
  if (!Blynk.connected()) return;

  float a = 0.0f, g = 0.0f;
  bool  have = true;
  if (TELEMETRY_PEAK_HOLD) {
    portENTER_CRITICAL(&peakMux);
    a = pkA; g = pkG;
    pkA = 0.0f; pkG = 0.0f;      // mulai jendela puncak berikutnya
    portEXIT_CRITICAL(&peakMux);
    have = (a > 0.0f || g > 0.0f);   // tidak ada sampel baru -> jangan kirim data basi
  } else {
    a = gA; g = gG;
  }

  if (have) {
    Blynk.virtualWrite(V0, fminf(a, BLYNK_A_MAX));   // Total Accel [g]
    Blynk.virtualWrite(V1, fminf(g, BLYNK_G_MAX));   // Gyro        [deg/s]
  }
  sentSeq = gStateSeq;
  pushStatus();                  // heartbeat status
}

static void blynkTask(void *) {
  WiFi.mode(WIFI_STA);
  WiFi.setSleep(false);          // matikan modem-sleep: latensi paket turun
  WiFi.setAutoReconnect(true);
  WiFi.begin(ssid, pass);
  Blynk.config(BLYNK_AUTH_TOKEN);
  timer.setInterval(TELEMETRY_MS, sendTelemetry);

  uint32_t lastConnTry = 0, lastWifiKick = 0, lastNetPrint = 0;
  for (;;) {
    const uint32_t nowMs = millis();

    if (WiFi.status() == WL_CONNECTED) {
      if (Blynk.connected()) {
        Blynk.run();
        // state / sensorOk berubah, atau notifikasi sensor baru -> kirim instan
        if (gStateSeq != sentSeq || gSensorNotifySeq != sentSensorNotifySeq) {
          sentSeq = gStateSeq;
          pushStatus();
        }
      } else if (lastConnTry == 0 || nowMs - lastConnTry > 5000) {
        lastConnTry = nowMs;
        Blynk.connect(3000);                 // blocking hanya di task ini
      }
    } else if (nowMs - lastWifiKick > 15000) {
      lastWifiKick = nowMs;
      WiFi.disconnect();
      WiFi.begin(ssid, pass);
    }
    timer.run();

    if (NET_PRINT_MS > 0 && nowMs - lastNetPrint >= NET_PRINT_MS) {
      lastNetPrint = nowMs;
      Serial.printf("[NET] wifi=%d rssi=%d dBm blynk=%d\n",
                    (int)(WiFi.status() == WL_CONNECTED), (int)WiFi.RSSI(),
                    (int)Blynk.connected());
    }
    vTaskDelay(pdMS_TO_TICKS(5));
  }
}

// Setup dan loop
void setup() {
  Serial.begin(115200);
  pinMode(PIN_LED, OUTPUT);
  digitalWrite(PIN_LED, LOW);

  // PWM diferensial ESP32 Arduino Core v3.x: dua pin berbagi LEDC channel 0
  ledcAttachChannel(PIN_BUZZER_A, 2000, 8, 0);
  ledcAttachChannel(PIN_BUZZER_B, 2000, 8, 0);
  ledcOutputInvert(PIN_BUZZER_B, false);
  ledcWriteTone(PIN_BUZZER_A, 0);

  i2cRestart();

  // sensorOk dimulai false: bila init gagal, status langsung SENSOR ERROR;
  // bila sukses, sensorOk jadi true saat sampel valid pertama (~100 ms).
  sensorFaultSinceMs = ms();                // gangguan dihitung sejak boot
  if (mpuInit()) {
    sensorInit    = true;
    warmupUntilMs = ms() + 100;             // warm-up tanpa delay()
  } else {
    Serial.println("[MPU] init failed -> SENSOR ERROR, will retry in loop()");
  }

  lastSampleUs = micros();
  enterState(STATE_AMAN);
  sentSeq = gStateSeq;

  xTaskCreatePinnedToCore(blynkTask, "blynk", 8192, nullptr, 1, nullptr, 0);
}

void loop() {
  const int64_t now = ms();

  if (!sensorInit) {
    if (gState == STATE_PERINGATAN) enterState(STATE_AMAN);   // jangan menggantung
    if (now >= nextRetryMs) {
      nextRetryMs = now + SENSOR_RETRY_MS;
      i2cRestart();                                           // bebaskan bus bila macet
      if (mpuInit()) {
        sensorInit = true;
        failCount = 0;
        warmupUntilMs = now + 100;
        lastSampleUs = micros();
        // sensorOk (dan V2) kembali normal di processSample() saat sampel valid pertama
        Serial.println("[MPU] re-init OK, menunggu sampel valid");
      }
    }
  } else if (now >= warmupUntilMs) {
    const uint32_t us  = micros();
    const uint32_t lag = us - lastSampleUs;
    if (lag >= SAMPLE_PERIOD_US) {
      if (lag > 10 * SAMPLE_PERIOD_US) lastSampleUs = us;     // ketinggalan jauh: resync
      else                              lastSampleUs += SAMPLE_PERIOD_US;
      processSample(now);
    }
  }

  checkSensorErrorNotify(now);
  handleReset(now);
  updateOutputs(now);
}