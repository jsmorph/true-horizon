#pragma once
// The cabin unit v2's motion sensor (ST ISM330DHCX) and compass (MEMSIC MMC5983MA), each on I2C.
//
// They stand in for the BNO085, which did three things these do not: it averaged its samples, took out its gyro's
// error at rest, and calibrated its own compass. Averaging is in Motion, the rest error in StillBias. The compass is
// given raw: the installation's calibration (CompassCal.h) is what makes a heading of it, and until the unit has been
// swung the heading is relative.
//
// `Bus` has bool read(address, register, bytes, count) and bool write(address, register, value).
// Every vector leaves in the unit's axes: x forward (into the panel), y left, z up.
// Tested on a desktop against made-up chips (tests/CabinV2Checks.cpp), and run on the real ones; the rest error by
// temperature has only been tested on the desktop.
#include <math.h>
#include <stdint.h>

namespace cabin2 {
// Which of a chip's axes points along each of the unit's, 1 to 3, negative when it points the other way.
struct Axes {
  int8_t forward, left, up;
  void turn(const float chip[3], float unit[3]) const {
    const int8_t from[3] = {forward, left, up};
    for (int i = 0; i < 3; i++) unit[i] = from[i] > 0 ? chip[from[i] - 1] : -chip[-from[i] - 1];
  }
  // On a right-handed chip a mirror image here would turn every rotation backwards.
  constexpr bool rightHanded() const {
    return sign(forward) * sign(left) * sign(up) * order(mag(forward), mag(left), mag(up)) == 1;
  }

 private:
  static constexpr int mag(int v) { return v < 0 ? -v : v; }
  static constexpr int sign(int v) { return v < 0 ? -1 : 1; }
  static constexpr int order(int a, int b, int c) {
    return (a == 1 && b == 2 && c == 3) || (a == 2 && b == 3 && c == 1) || (a == 3 && b == 1 && c == 2)   ? 1
           : (a == 1 && b == 3 && c == 2) || (a == 3 && b == 2 && c == 1) || (a == 2 && b == 1 && c == 3) ? -1
                                                                                                          : 0;
  }
};
// How the boards lie in the case is in hardware/cabin-unit-v2/modules.py; how each chip lies on its board is from the makers.
// ISM330DHCX: x to the board's right, y up it, z out of it (ST DS13012 figure 4; the arrows printed on Adafruit's board).
// MMC5983MA: x to the right and y up SparkFun's board, but z INTO it. The chip is left-handed (MEMSIC's package drawing, Rev A
// page 20; PX4 and others turn one axis for it), so its map must be a mirror image. Up the wrong way round would look right
// in level flight and give a wrong heading in every bank.
// From drawings, not yet seen on the real boards: the wiring check's `m` proves both.
constexpr Axes motionAxes{3, 1, 2}, compassAxes{1, 2, -3};
static_assert(motionAxes.rightHanded(), "the motion chip is right-handed: its map is a rotation");
static_assert(!compassAxes.rightHanded(), "the compass chip is left-handed: its map is a mirror image");

constexpr float degree = 0.017453292f, standardGravity = 9.80665f;

struct Sample {
  float accel[3], gyro[3];  // m/s^2 and rad/s, the unit's axes, averaged over `count` samples.
  int count;
  float celsius;            // The motion chip's own temperature.
};
// 417 samples a second into the chip's own queue, taken about every 10 ms and averaged: vibration above 50 Hz would
// otherwise fold down into the attitude's band, and a late read loses nothing.
template <class Bus>
struct Motion {
  static constexpr uint8_t address = 0x6a, identity = 0x6b;
  static constexpr float accelScale = 0.244e-3f * standardGravity;  // +-8 g.
  static constexpr float gyroScale = 17.5e-3f * degree;             // +-500 degrees a second.
  static constexpr float sampleUs = 1e6f / 417;  // Between two of its samples.
  static constexpr int wordBytes = 7, wordsPerRead = 18;            // 126 bytes: Wire holds 128.
  Bus& bus;
  uint32_t overruns = 0;
  bool waiting = false;  // The queue still held samples after the last take.

  // False when the chip is not there or does not keep what it is given.
  bool begin() {
    uint8_t v = 0;
    if (!bus.read(address, 0x0f, &v, 1) || v != identity) return false;
    if (!bus.write(address, 0x12, 0x01)) return false;  // Reset.
    for (int i = 0; i < 20; i++) {
      bus.wait(1);
      if (bus.read(address, 0x12, &v, 1) && !(v & 1)) break;
      if (i == 19) return false;
    }
    static const uint8_t setup[][2] = {
        {0x12, 0x44},  // Whole samples only; registers follow on.
        {0x18, 0xe2},  // ST's advice for this part (DEVICE_CONF).
        {0x10, 0x6c},  // Accelerometer 417 Hz, +-8 g.
        {0x13, 0x02},  // The gyro's own low-pass on.
        {0x11, 0x64},  // Gyro 417 Hz, +-500 degrees a second.
        {0x09, 0x66},  // Both into the queue at that rate.
        {0x0a, 0x06},  // The queue keeps the newest.
    };
    for (const auto& s : setup)
      if (!bus.write(address, s[0], s[1]) || !bus.read(address, s[0], &v, 1) || v != s[1]) return false;
    return true;
  }
  // What has come since the last call, averaged. count 0: nothing yet. False: the chip did not answer.
  bool take(Sample& out) {
    out = {};
    uint8_t status[2];
    if (!bus.read(address, 0x3a, status, 2)) return false;
    uint8_t warmth[2];
    if (!bus.read(address, 0x20, warmth, 2)) return false;
    out.celsius = 25 + int16_t(warmth[0] | warmth[1] << 8) / 256.f;
    if (status[1] & 0x40) overruns++;
    int words = status[0] | (status[1] & 3) << 8;
    waiting = false;
    float accel[3] = {}, gyro[3] = {};
    int accels = 0, gyros = 0;
    // Bounded: a queue that filled while the loop was away is emptied over a few calls.
    for (int budget = 2; words > 0 && budget > 0; budget--) {
      uint8_t raw[wordsPerRead * wordBytes];
      int n = words < wordsPerRead ? words : wordsPerRead;
      if (!bus.read(address, 0x78, raw, uint8_t(n * wordBytes))) return false;
      words -= n;
      for (int i = 0; i < n; i++) {
        const uint8_t* w = raw + i * wordBytes;
        int tag = w[0] >> 3;
        if (tag != 1 && tag != 2) continue;
        for (int a = 0; a < 3; a++) (tag == 1 ? gyro : accel)[a] += int16_t(w[1 + 2 * a] | w[2 + 2 * a] << 8);
        (tag == 1 ? gyros : accels)++;
      }
    }
    waiting = words > 0;
    if (!accels || !gyros) return true;
    for (int a = 0; a < 3; a++) accel[a] *= accelScale / accels, gyro[a] *= gyroScale / gyros;
    motionAxes.turn(accel, out.accel);
    motionAxes.turn(gyro, out.gyro);
    out.count = gyros;
    return true;
  }
};

// The compass is measured twice, its core magnetised one way and then the other. Half the difference is the field; the
// part's own offset, which drifts with temperature, is in both and cancels.
template <class Bus>
struct Compass {
  static constexpr uint8_t address = 0x30, identity = 0x30;
  static constexpr uint32_t settleMs = 2, measureMs = 9;
  Bus& bus;
  enum Step : uint8_t { Magnetise, Start, Read } step = Magnetise;
  bool reversed = false, haveForward = false;
  uint32_t since = 0;
  float first[3] = {};

  bool begin() {
    uint8_t v = 0;
    if (!bus.read(address, 0x2f, &v, 1) || v != identity) return false;
    if (!bus.write(address, 0x0a, 0x80)) return false;  // Reset, 10 ms.
    bus.wait(12);
    step = Magnetise, reversed = haveForward = false;
    return bus.write(address, 0x0a, 0x00);  // 8 ms a measurement, the quietest.
  }
  // Call every few milliseconds. True when `field` has a new value, microtesla in the unit's axes: about 40 a second.
  // `answered` goes false when the chip stops answering.
  bool take(uint32_t now, float field[3], bool& answered) {
    answered = true;
    if (step == Magnetise) {
      answered = bus.write(address, 0x09, reversed ? 0x10 : 0x08);
      step = Start, since = now;
      return false;
    }
    if (step == Start) {
      if (now - since < settleMs) return false;
      answered = bus.write(address, 0x09, 0x01);
      step = Read, since = now;
      return false;
    }
    if (now - since < measureMs) return false;
    uint8_t status = 0, raw[7];
    if (!bus.read(address, 0x08, &status, 1)) return answered = false;
    if (!(status & 1)) {
      if (now - since > 50) step = Magnetise, reversed = haveForward = false;  // Never finished: from the start.
      return false;
    }
    if (!bus.read(address, 0x00, raw, 7)) return answered = false;
    float v[3];
    for (int a = 0; a < 3; a++) {
      int32_t counts = int32_t(raw[2 * a]) << 10 | int32_t(raw[2 * a + 1]) << 2 | (raw[6] >> (6 - 2 * a) & 3);
      v[a] = (counts - 131072) * (100.f / 16384);
    }
    step = Magnetise;
    if (!reversed) {
      for (int a = 0; a < 3; a++) first[a] = v[a];
      haveForward = true, reversed = true;
      return false;
    }
    reversed = false;
    if (!haveForward) return false;
    haveForward = false;
    for (int a = 0; a < 3; a++) v[a] = (first[a] - v[a]) / 2;
    compassAxes.turn(v, field);
    return true;
  }
};

// The gyro's reading at rest, by the chip's temperature, so that what was learned cold is not wrong once the case is warm.
// One place for every five degrees; between two it is worked out, and past the last one that one is held, never carried on.
struct RestTable {
  static constexpr int places = 25;
  static constexpr float coldest = -40, width = 5;
  // The whole of what is stored. A place not yet learned has no temperature.
  struct Place {
    float celsius = NAN, rate[3] = {};
  } place[places];

  bool known() const {
    for (const Place& p : place)
      if (isfinite(p.celsius)) return true;
    return false;
  }
  // Zero with nothing known. `away`: degrees to the nearest temperature it was learned at.
  void at(float celsius, float rate[3], float* away = nullptr) const {
    const Place *below = nullptr, *above = nullptr;
    for (const Place& p : place) {
      if (!isfinite(p.celsius)) continue;
      if (p.celsius <= celsius) below = &p;
      else if (!above) above = &p;
    }
    float t = below && above ? (celsius - below->celsius) / (above->celsius - below->celsius) : above ? 1 : 0;
    for (int i = 0; i < 3; i++) rate[i] = (below ? below->rate[i] * (1 - t) : 0) + (above ? above->rate[i] * t : 0);
    if (away) *away = fminf(below ? celsius - below->celsius : INFINITY, above ? above->celsius - celsius : INFINITY);
  }
  void learn(float celsius, const float rate[3]) {
    int k = int((celsius - coldest) / width);
    Place& p = place[k < 0 ? 0 : k < places ? k : places - 1];
    float share = 1.f / 8;  // Averaged with what it had, unless that was something else.
    for (int i = 0; i < 3; i++)
      if (!(fabsf(rate[i] - p.rate[i]) < .1f * degree)) share = 1;
    if (!isfinite(p.celsius)) share = 1, p.celsius = celsius;
    p.celsius += (celsius - p.celsius) * share;
    for (int i = 0; i < 3; i++) p.rate[i] += (rate[i] - p.rate[i]) * share;
  }
  // Whether every place is empty or can be right: its own five degrees, and a rate the part can have.
  bool sound(float most) const {
    for (int k = 0; k < places; k++) {
      const Place& p = place[k];
      if (isnan(p.celsius)) continue;
      if (!(p.celsius >= coldest + k * width - .01f || !k) || !(p.celsius <= coldest + (k + 1) * width + .01f || k == places - 1)) return false;
      if (!(fabsf(p.celsius) < 200)) return false;
      for (float v : p.rate)
        if (!(fabsf(v) <= most)) return false;
    }
    return true;
  }
};

// What is taken off every sample of the gyro as its error at rest. The attitude filter learns this about the two level
// axes from gravity, slowly, and never about the vertical one, where a degree a second would show as a turn. The turn's
// push it then takes out of the accelerometer is wrong too: 0.4 degrees a second is 3 to 4 of bank at 120 to 170 kt.
//
// A steady turn looks the same to a gyro as an error at rest, so it is learned only when it cannot be a turn:
//   - the unit is known to be stopped (a speed under 1 m/s), or
//   - no speed is known, and what is seen is within half a degree a second of what was kept from earlier stops, or,
//     with nothing ever kept, under 1.5 degrees a second in all. This is used until the next stop or power-off, and not kept.
// With a speed of 1 m/s or more it never learns: what was kept is only followed as the chip warms and cools.
struct StillBias {
  static constexpr float restless = 0.12f * degree, shaking = 0.06f;  // Within two seconds: rad/s and m/s^2, RMS.
  static constexpr float most = 5 * degree, unproved = 1.5f * degree, drift = 0.5f * degree;
  static constexpr float perCelsius = 0.015f * degree;  // The most the maker lets it move with temperature.
  static constexpr int wanted = 200;                    // Two seconds.
  RestTable table;       // From stops, now or before: worth storing.
  float bias[3] = {};    // What to take off now.
  float extra[3] = {};   // What the last rest read beyond the table: a power-up's own small shift.
  float celsius = NAN;   // The chip's, over a second.
  bool learned = false;  // The table has changed since this was last cleared.
  float step[3] = {};    // How far a rest just moved `bias`: what has been correcting for it until now is to take it back.
  bool stepped = false;  // There is one, until cleared.
  bool moved = false;    // A speed has been seen since power-on.
  float sum[6] = {}, squares[6] = {};
  int n = 0;

  void restart() {
    for (float& v : sum) v = 0;
    for (float& v : squares) v = 0;
    n = 0;
  }
  void restore(const RestTable& t) {
    if (t.sound(most)) table = t;
  }
  // `speed`: m/s, NAN when nothing gives one.
  void update(const float gyro[3], const float accel[3], float chipCelsius, float speed) {
    celsius = isfinite(celsius) ? celsius + (chipCelsius - celsius) * .01f : chipCelsius;
    // Its first speed a flying one: it was started in the air, and what it took for a rest there was none.
    if (!moved && speed >= 20) extra[0] = extra[1] = extra[2] = 0;
    moved |= speed >= 1;
    float before[3];
    table.at(celsius, before);
    for (int i = 0; i < 3; i++) before[i] += extra[i];
    bool rested = rest(gyro, accel, speed);
    table.at(celsius, bias);
    for (int i = 0; i < 3; i++) bias[i] += extra[i];
    if (rested) {
      for (int i = 0; i < 3; i++) step[i] = (stepped ? step[i] : 0) + bias[i] - before[i];
      stepped = true;
    }
  }

 private:
  // True when a rest was learned.
  bool rest(const float gyro[3], const float accel[3], float speed) {
    // Moving, or it has moved and nothing says it has stopped: in the air with the GPS lost, a slow smooth turn is as
    // quiet as a rest. One of 0.4 deg/s was learned as the gyro's error, and read 2 degrees of bank and a turn the other
    // way for the rest of the flight.
    if (speed >= 1 || (moved && !isfinite(speed))) {
      restart();
      return false;
    }
    for (int i = 0; i < 6; i++) {
      float v = i < 3 ? gyro[i] : accel[i - 3];
      sum[i] += v, squares[i] += v * v;
    }
    if (++n < wanted) return false;
    float mean[6], worstGyro = 0, worstAccel = 0;
    for (int i = 0; i < 6; i++) {
      mean[i] = sum[i] / n;
      float spread = sqrtf(fmaxf(0, squares[i] / n - mean[i] * mean[i]));
      float& worst = i < 3 ? worstGyro : worstAccel;
      worst = fmaxf(worst, spread);
    }
    restart();
    if (worstGyro > restless || worstAccel > shaking) return false;
    float expected[3], away;
    table.at(celsius, expected, &away);
    float size = sqrtf(mean[0] * mean[0] + mean[1] * mean[1] + mean[2] * mean[2]);
    float apart = sqrtf((mean[0] - expected[0]) * (mean[0] - expected[0]) + (mean[1] - expected[1]) * (mean[1] - expected[1]) +
                        (mean[2] - expected[2]) * (mean[2] - expected[2]));
    bool kept = table.known(), stopped = isfinite(speed);
    if (size > most || (!stopped && (kept ? apart > drift : size > unproved))) return false;
    if (stopped) {
      // One of them was no rest, such as a slow pivot on one wheel. A next stop settles which: this one is all that is kept.
      if (kept && apart > drift + perCelsius * away) table = RestTable();
      table.learn(celsius, mean);
      learned = true;
    }
    table.at(celsius, expected);
    for (int i = 0; i < 3; i++) extra[i] = mean[i] - expected[i];
    return true;
  }
};
}  // namespace cabin2
