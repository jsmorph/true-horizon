#pragma once
// The cabin unit v2's motion sensor and compass, read by a task of their own. Included by CabinSensors.cpp, in place
// of the BNO085's code. The chips themselves are in libraries/CabinV2; what is made of them is ImuProcessing.h's, as
// for the BNO085.
#include <CabinV2Board.h>
#include <CabinV2Motion.h>
#include <Preferences.h>
#include <driver/i2c_master.h>
#include <esp32-hal-i2c.h>

namespace {
// The loop reads the barometer over Wire1, whose one buffer two tasks cannot share. The driver under it
// takes turns by itself, so this task speaks to that, with a handle of its own for each chip.
struct MotionBus {
  i2c_master_dev_handle_t motion = nullptr, compass = nullptr;
  bool begin() {
    auto bus = static_cast<i2c_master_bus_handle_t>(i2cBusHandle(1));
    if (!bus) return false;
    auto add = [bus](uint8_t address, i2c_master_dev_handle_t& out) {
      i2c_device_config_t c = {};
      c.dev_addr_length = I2C_ADDR_BIT_LEN_7;
      c.device_address = address;
      c.scl_speed_hz = 400000;
      return out || i2c_master_bus_add_device(bus, &c, &out) == ESP_OK;
    };
    return add(cabin2::Motion<MotionBus>::address, motion) && add(cabin2::Compass<MotionBus>::address, compass);
  }
  i2c_master_dev_handle_t at(uint8_t address) { return address == cabin2::Compass<MotionBus>::address ? compass : motion; }
  bool read(uint8_t address, uint8_t reg, uint8_t* out, uint8_t n) {
    return i2c_master_transmit_receive(at(address), &reg, 1, out, n, 20) == ESP_OK;
  }
  bool write(uint8_t address, uint8_t reg, uint8_t value) {
    const uint8_t both[2] = {reg, value};
    return i2c_master_transmit(at(address), both, 2, 20) == ESP_OK;
  }
  void wait(int ms) { delay(ms); }
};
volatile float unitSpeed = NAN;  // m/s, from the loop: whether the unit is parked (StillBias).
portMUX_TYPE biasLock = portMUX_INITIALIZER_UNLOCKED;
cabin2::RestTable restToKeep;    // Learned while parked, for the loop to store: this task's stack is in PSRAM, which is
bool restWaiting = false;        // out of reach while the flash is written.
cabin2::StillBias still;

void motionTask(void*) {
  static MotionBus bus;
  static cabin2::Motion<MotionBus> motion{bus};
  static cabin2::Compass<MotionBus> compass{bus};
  uint32_t compassAt = 0;
  while (!bus.begin()) delay(500);
  for (;;) {
    processor.reset();
    still.restart();
    start.sessions++;
    start.openedAt = millis();
    if (!motion.begin()) {
      if (start.sessions % 20 == 1) logNote("PANEL IMU ISM330DHCX does not answer at 0x%02x", motion.address);
      delay(500);
      continue;
    }
    if (!start.heardAt) start.heardAt = start.reportsAt = millis();
    bool compassUp = compass.begin();
    compassAt = millis();
    if (!compassUp) logNote("PANEL IMU no MMC5983MA at 0x%02x: heading from the gyro and GPS alone", compass.address);
    int silent = 0;
    uint32_t lastSample = millis(), lastRead = 0, gapAt = millis();
    uint64_t us = 0;
    while (silent < 5 && millis() - lastSample < imuLostMs) {
      uint32_t now = millis();
      if (now - lastRead >= 10) {
        lastRead = now;
        cabin2::Sample s;
        if (!motion.take(s)) {
          silent++;
          start.lineErrors++;
        } else if (s.count) {
          silent = 0;
          if (!processor.repeating()) lastSample = now;  // Stuck on one reading is silent, and started again as that is.
          start.frames++;
          still.update(s.gyro, s.accel, s.celsius, unitSpeed);
          if (still.learned) {
            still.learned = false;
            portENTER_CRITICAL(&biasLock);
            restToKeep = still.table;
            restWaiting = true;
            portEXIT_CRITICAL(&biasLock);
          }
          if (still.stepped) {
            still.stepped = false;
            processor.restFound(still.step);
          }
          // Timed by the chip's own count of samples: after a hold-up what waited comes in several reads one after
          // another, and by the clock alone each would count for the few milliseconds between them, and the turn made
          // meanwhile be lost. The clock's again once the queue is empty.
          uint64_t clock = esp_timer_get_time();
          us = motion.waiting && us ? us + uint64_t(s.count * motion.sampleUs) : clock;
          if (now - gapAt > start.longestGap) start.longestGap = now - gapAt;
          gapAt = now;
          processor.countsOwn = true;
          processor.reported(s.gyro, s.accel);
          processor.accelerometer(s.accel[0], s.accel[1], s.accel[2], us, now);
          processor.gyroscope(s.gyro[0] - still.bias[0], s.gyro[1] - still.bias[1], s.gyro[2] - still.bias[2], us, now);
        }
        start.overflows = motion.overruns;
      }
      if (compassUp) {
        float field[3];
        bool answered;
        if (compass.take(now, field, answered)) {
          compassAt = now;
          // Quality 0: it is the field as measured, with whatever the installation adds.
          processor.magneticField(field[0], field[1], field[2], 0, now);
          processor.magneticUncalibrated(field[0], field[1], field[2], now);
        }
        if (now - compassAt > 1000) compassUp = false;
      } else if (now - compassAt > 5000) {
        compassUp = compass.begin();
        compassAt = now;
      }
      delay(2);
    }
    logNote("PANEL IMU ISM330DHCX went quiet; session %lu restarting", (unsigned long)start.sessions);
  }
}
}  // namespace
void imuWriteFlag(bool) {}
void requestCompassSave() { processor.setCompassSave(-1); }  // No calibration of its own to save: CompassCal.h's is kept.
void setMagnetometerSelfCalibration(bool) {}
static cabin2::RestTable storedRest;
void beginCabinSensors() {
  Wire1.begin(cabin2::sda, cabin2::scl, 400000);
  Wire1.setTimeOut(50);
  Preferences kept;
  // A store from before 26 December 2026 is one rate with no temperature: of another size, and not taken.
  if (kept.begin("motion", true) && kept.getBytes("still", &storedRest, sizeof(storedRest)) == sizeof(storedRest)) still.restore(storedRest);
  kept.end();
  storedRest = still.table;
  xTaskCreatePinnedToCoreWithCaps(motionTask, "motion", 6144, nullptr, 3, nullptr, 0, MALLOC_CAP_SPIRAM);
}
void cabinStillBias(float dps[3]) {
  for (int i = 0; i < 3; i++) dps[i] = still.bias[i] / cabin2::degree;
}
float cabinMotionCelsius() { return still.celsius; }
// From the loop. Stores what was learned while parked, at most once a minute and only when it has moved.
void keepCabinBias(uint32_t now) {
  static uint32_t storedAt = 0;
  static cabin2::RestTable rest;
  portENTER_CRITICAL(&biasLock);
  bool waiting = restWaiting && (!storedAt || now - storedAt >= 60000);
  if (waiting) {
    rest = restToKeep;
    restWaiting = false;
  }
  portEXIT_CRITICAL(&biasLock);
  if (!waiting) return;
  int moved = 0, known = 0;
  for (int k = 0; k < cabin2::RestTable::places; k++) {
    const auto &is = rest.place[k], &was = storedRest.place[k];
    known += isfinite(is.celsius);
    bool differs = isfinite(is.celsius) != isfinite(was.celsius);
    for (int i = 0; i < 3; i++) differs |= !(fabsf(is.rate[i] - was.rate[i]) < .02f * cabin2::degree);
    moved += differs;
  }
  if (!moved) return;
  Preferences kept;
  if (kept.begin("motion", false)) kept.putBytes("still", &rest, sizeof(rest));
  kept.end();
  storedRest = rest;
  storedAt = now ? now : 1;
  float dps[3];
  cabinStillBias(dps);
  logNote("PANEL IMU rest error %.2f %.2f %.2f deg/s at %.0f C kept, %d temperatures known", dps[0], dps[1], dps[2], cabinMotionCelsius(), known);
}
