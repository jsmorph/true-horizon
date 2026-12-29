// The cabin unit v2's motion sensor and compass, read from made-up chips.
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <algorithm>
#include <deque>
#include <random>
#include <set>
#include "../firmware/libraries/CabinV2/src/CabinV2Board.h"
#include "../firmware/libraries/CabinV2/src/CabinV2Motion.h"
#include "../firmware/panel/Traffic.h"
#include <string>
using namespace cabin2;

int failures = 0, checks = 0;
void check(bool good, const char* what) {
  checks++;
  if (!good) failures++, printf("FAIL %s\n", what);
}
bool near(float a, float b, float within) { return fabsf(a - b) <= within; }

// Both chips behind one bus, written from their datasheets and not from the driver.
struct Chips {
  uint8_t motion[256] = {}, compass[256] = {};
  std::deque<uint8_t> queue;
  bool motionThere = true, compassThere = true, magnetised = true, stuckSetting = false;
  float fieldGauss[3] = {}, offsetGauss[3] = {};
  Chips() { motion[0x0f] = 0x6b, compass[0x2f] = 0x30; }
  void wait(int) {}
  void push(int tag, const int16_t v[3]) {
    queue.push_back(uint8_t(tag << 3));
    for (int i = 0; i < 3; i++) queue.push_back(uint8_t(v[i])), queue.push_back(uint8_t(uint16_t(v[i]) >> 8));
  }
  bool read(uint8_t address, uint8_t reg, uint8_t* out, uint8_t n) {
    if (address == 0x6a && motionThere) {
      if (reg == 0x3a) {
        unsigned words = unsigned(queue.size() / 7);
        out[0] = uint8_t(words), out[1] = uint8_t(words >> 8 & 3);
        return true;
      }
      if (reg == 0x78) {
        for (int i = 0; i < n; i++) {
          if (queue.empty()) return false;
          out[i] = queue.front(), queue.pop_front();
        }
        return true;
      }
      memcpy(out, motion + reg, n);
      return true;
    }
    if (address == 0x30 && compassThere) return memcpy(out, compass + reg, n), true;
    return false;
  }
  bool write(uint8_t address, uint8_t reg, uint8_t v) {
    if (address == 0x6a && motionThere) {
      motion[reg] = reg == 0x12 ? v & ~1 : stuckSetting && reg == 0x11 ? 0 : v;
      return true;
    }
    if (address != 0x30 || !compassThere) return false;
    if (reg == 0x09 && v & 0x08) magnetised = true;
    if (reg == 0x09 && v & 0x10) magnetised = false;
    if (reg == 0x09 && v & 0x01) {
      compass[6] = 0;
      for (int a = 0; a < 3; a++) {
        int32_t c = 131072 + int32_t(lroundf(((magnetised ? 1 : -1) * fieldGauss[a] + offsetGauss[a]) * 16384));
        compass[2 * a] = uint8_t(c >> 10), compass[2 * a + 1] = uint8_t(c >> 2), compass[6] |= uint8_t((c & 3) << (6 - 2 * a));
      }
      compass[8] = 1;
    }
    return true;
  }
};

void motionChecks() {
  Chips chips;
  Motion<Chips> motion{chips};
  check(motion.begin(), "the motion sensor starts");
  check((chips.motion[0x10] >> 4) == 6 && (chips.motion[0x11] >> 4) == 6 && chips.motion[0x09] == 0x66, "both at 417 Hz into the queue");
  Sample s;
  check(motion.take(s) && s.count == 0, "an empty queue gives nothing");
  // Upright and still: one g along the chip's y, which points up in the case.
  for (int i = 0; i < 4; i++) {
    const int16_t a[3] = {0, int16_t(4098 + (i & 1 ? 40 : -40)), 0}, g[3] = {0, 0, 571};  // 10 degrees a second about the chip's z.
    chips.push(1, g), chips.push(2, a);
  }
  const int16_t cold = int16_t((7.5f - 25) * 256);
  chips.motion[0x20] = uint8_t(cold), chips.motion[0x21] = uint8_t(uint16_t(cold) >> 8);
  check(motion.take(s) && s.count == 4, "four samples averaged");
  check(near(s.celsius, 7.5f, .01f), "and the chip's temperature, below 25 as well");
  check(near(s.accel[2], 9.80665f, .02f) && near(s.accel[0], 0, .001f) && near(s.accel[1], 0, .001f), "one g up, vibration averaged out");
  check(near(s.gyro[0], 10 * degree, .001f) && near(s.gyro[2], 0, 1e-6f), "the chip's z is a roll about the nose");
  for (int i = 0; i < 60; i++) {
    const int16_t a[3] = {0, 4098, 0}, g[3] = {};
    chips.push(1, g), chips.push(2, a);
  }
  check(motion.take(s) && s.count == 18 && chips.queue.size() / 7 == 84, "a long queue is emptied a part at a time");
  chips.motionThere = false;
  check(!motion.take(s) && !motion.begin(), "a missing chip is said to be missing");
  chips.motionThere = true, chips.stuckSetting = true;
  check(!motion.begin(), "a setting that does not hold is a fault");
}

void compassChecks() {
  Chips chips;
  Compass<Chips> compass{chips};
  check(compass.begin(), "the compass starts");
  // Facing north in Canada the field points ahead and down. The chip's z goes into its board, so down reads positive.
  const float field[3] = {.18f, -.05f, .52f}, offset[3] = {.31f, -.4f, .22f};
  memcpy(chips.fieldGauss, field, sizeof(field)), memcpy(chips.offsetGauss, offset, sizeof(offset));
  float got[3] = {};
  int given = 0;
  bool answered = true;
  for (uint32_t now = 0; now < 1000; now += 4) {
    float f[3];
    if (compass.take(now, f, answered)) memcpy(got, f, sizeof(f)), given++;
  }
  check(answered && given >= 25 && given <= 45, "about 30 fields a second");
  check(near(got[0], 18, .02f) && near(got[1], -5, .02f) && near(got[2], -52, .02f), "the field, with the chip's own offset gone");
  // The same field in a 30 degree right bank, facing north, made from MEMSIC's drawing: chip x ahead, y left, z down.
  const float bank = 30 * degree, ahead = 18, down = 52;
  const float left = down * -sinf(bank), below = down * cosf(bank);
  chips.fieldGauss[0] = ahead / 100, chips.fieldGauss[1] = left / 100, chips.fieldGauss[2] = below / 100;
  for (uint32_t now = 1000; now < 1200; now += 4) {
    float f[3];
    if (compass.take(now, f, answered)) memcpy(got, f, sizeof(f));
  }
  // Levelled by the bank, left must cancel: any that remains is a false turn away from north.
  float levelLeft = got[1] * cosf(bank) - got[2] * sinf(bank);
  check(near(got[0], ahead, .02f) && near(levelLeft, 0, .03f), "a bank does not turn the heading away from north");
  chips.compassThere = false;
  for (uint32_t now = 2000; now < 2040 && answered; now += 4) compass.take(now, got, answered);
  check(!answered, "a compass that stops answering is said to have");
}

void biasChecks() {
  std::mt19937 random(7);
  std::normal_distribution<float> noise(0, 1);
  auto run = [&](StillBias& b, float seconds, const float rate[3], float speed, float shake = .01f, float celsius = 25) {
    for (int i = 0; i < int(seconds * 100); i++) {
      float g[3], a[3];
      for (int k = 0; k < 3; k++) g[k] = rate[k] + .03f * degree * noise(random), a[k] = (k == 2 ? 9.81f : 0) + shake * noise(random);
      b.update(g, a, celsius, speed);
    }
  };
  const float error[3] = {.4f * degree, -.7f * degree, .9f * degree}, turn[3] = {.1f * degree, .2f * degree, -3 * degree};
  const float slow[3] = {0, 0, -1.4f * degree};
  StillBias b;
  run(b, 5, error, 0);
  check(b.table.known() && b.learned && near(b.bias[2], error[2], .02f * degree) && near(b.bias[1], error[1], .02f * degree), "parked, the error at rest is learned");
  run(b, 60, turn, 55);
  check(near(b.bias[2], error[2], .02f * degree), "a standard-rate turn in flight is never learned");
  run(b, 60, turn, NAN);
  check(near(b.bias[2], error[2], .02f * degree), "nor with the speed lost");
  run(b, 60, slow, NAN);
  check(near(b.bias[2], error[2], .02f * degree), "nor a slow one");
  // Proves SNS-205.
  // As quiet as a rest and slow enough to pass for one: 1.9 degrees of bank at 100 kt.
  const float slower[3] = {error[0], error[1], error[2] - .4f * degree};
  run(b, 60, slower, NAN);
  check(near(b.bias[2], error[2], .02f * degree), "nor the slowest, once a speed has been seen");
  StillBias aloft;
  run(aloft, 5, turn, 55), run(aloft, 60, slow, NAN);
  check(aloft.bias[2] == 0, "nor with nothing kept");
  StillBias restarted;
  run(restarted, 10, slow, NAN), run(restarted, 1, slow, 55);
  check(restarted.bias[2] == 0, "and what was learned before a first speed of 55 m/s, a start in the air, is dropped");
  // The step a rest makes is told, for the attitude filter to give back what it had learned of the same error.
  StillBias told;
  run(told, 5, error, 0);
  check(told.stepped && near(told.step[1], error[1], .03f * degree), "how far a rest moved the correction is told");
  StillBias fresh;
  run(fresh, 30, turn, NAN);
  check(fresh.bias[2] == 0, "powered up in a turn with nothing kept, it is not learned");
  run(fresh, 5, error, NAN);
  check(near(fresh.bias[2], error[2], .02f * degree) && !fresh.table.known(), "on a bench it is used, and not stored");
  StillBias shaken;
  run(shaken, 10, error, 0, .3f);
  check(shaken.bias[0] == 0, "with an engine running it waits");
  RestTable wild, large, misplaced;
  wild.place[3].celsius = -23, wild.place[3].rate[0] = NAN;
  large.place[3].celsius = -23, large.place[3].rate[0] = .2f;
  misplaced.place[3].celsius = 40;
  shaken.restore(wild), shaken.restore(large), shaken.restore(misplaced);
  check(!shaken.table.known(), "a stored value that cannot be right is refused");
}

// Proves SNS-198.
// Proves part of SNS-199.
// The rates are what this panel's own sensor read at rest on 25 December 2026: indoors, and out in the cold.
void warmthChecks() {
  std::mt19937 random(11);
  std::normal_distribution<float> noise(0, 1);
  const float warm[3] = {.12f, -.07f, -.43f}, cold[3] = {.34f, -.25f, -.57f};
  auto truth = [&](float celsius, float rate[3]) {
    for (int k = 0; k < 3; k++) rate[k] = (cold[k] + (warm[k] - cold[k]) * (celsius - 7) / 18) * degree;
  };
  // A minute at each temperature a degree apart, from one to another. Gives the most it is left wrong by, degrees a second.
  auto run = [&](StillBias& b, float from, float to, float speed, float own = 0, float turning = 0) {
    float worst = 0;
    const int steps = int(fabsf(to - from)) + 1;
    for (int s = 0; s < steps * 6000; s++) {
      float celsius = steps == 1 ? from : from + (to - from) * s / (steps * 6000), rate[3], g[3], a[3];
      truth(celsius, rate);
      for (int k = 0; k < 3; k++) {
        rate[k] += own * degree;
        g[k] = rate[k] + (k == 2 ? turning * degree : 0) + .04f * degree * noise(random);
        a[k] = (k == 2 ? 9.81f : 0) + .01f * noise(random);
      }
      b.update(g, a, celsius, speed);
      if (s > 500)
        for (int k = 0; k < 3; k++) worst = fmaxf(worst, fabsf(b.bias[k] - rate[k]) / degree);
    }
    return worst;
  };
  StillBias b;
  check(run(b, 7, 7, 0) < .02f, "learned in the cold");
  float before = run(b, 7, 25, 55);
  check(before > .15f && before < .3f, "warmed in flight with one temperature known, it is left as wrong as it ever was");
  check(run(b, 25, 25, 0) < .02f, "learned warm too, at the next stop");
  run(b, 7, 7, 0);
  float after = run(b, 7, 25, 55, 0, 3);
  printf("rest error left after warming 7 to 25 C in flight: %.3f deg/s with one temperature known, %.3f with two\n", before, after);
  check(after < .03f, "with both known it is followed as the chip warms, in a turn");
  float hot[3], hottest[3];
  b.table.at(25, hot), b.table.at(70, hottest);
  check(!memcmp(hot, hottest, sizeof(hot)), "past the warmest known, that one is held and not carried on");

  // Through the store, as the panel does it, and a power-up's own small shift.
  StillBias next;
  next.restore(b.table);
  check(run(next, 16, 16, 55) < .03f, "kept through a power-off, and worked out between two temperatures");
  next = StillBias(), next.restore(b.table);
  check(run(next, 16, 16, NAN, .05f) < .02f && !next.learned, "a power-up's small shift is taken up at rest with no speed, and not kept");
  run(next, 16, 16, 3, .05f);  // Driven off.
  check(run(next, 16, 25, 55, .05f) < .03f, "and carried along as it warms");

  // A slow pivot on one wheel at under 1 m/s cannot be told from a rest. It must not outlive the next stop, at any temperature.
  auto stopped = [&](StillBias& b, float celsius, float turning) {
    float rate[3], g[3], a[3];
    truth(celsius, rate);
    for (int s = 0; s < 1000; s++) {
      for (int k = 0; k < 3; k++) g[k] = rate[k] + (k == 2 ? turning * degree : 0), a[k] = k == 2 ? 9.81f : 0;
      b.update(g, a, celsius, 0);
    }
    return fabsf(b.bias[2] - rate[2]) / degree;
  };
  check(stopped(b, 25, 3) > 2.9f, "a steady pivot is taken for an error");
  check(stopped(b, 16, 0) < .01f, "and gone at the next stop");
  check(run(b, 16, 25, 55) < .15f, "with nothing of it left at the temperature it was taken at");
}

// Every pin the unit uses, once, and none that the board has a use for of its own.
void pinChecks() {
  const int ours[] = {sda, scl, gpsOut, gpsIn, adsbOut, adsbIn, monitorOut, monitorIn};
  const int boards[] = {boardSda, boardScl, bitClock, wordSelect, audio, ampOff, dimming, touchReset, touchInterrupt, cardClock, cardCommand,
                        cardData, radioClock, radioCommand, radioData[0], radioData[1], radioData[2], radioData[3], radioReset,
                        41 /* the screen's reset */, 37, 38 /* the USB console */, 34, 35, 36 /* read as the chip starts */};
  std::set<int> seen;
  for (int pin : ours) check(seen.insert(pin).second, "a pin is given to two things");
  for (int pin : boards) check(seen.insert(pin).second, "a pin the board uses itself");
  auto on = [](const int (&header)[24], int pin) { return std::count(header, header + 24, pin) == 1; };
  for (int pin : {sda, scl, gpsOut, gpsIn, adsbOut, adsbIn, monitorOut, monitorIn}) check(on(headerV10, pin) && on(headerV12, pin), "it is on every version's header");
}

// The ADS-B receiver's lines, as its datasheet has them. Made-up aircraft.
void trafficChecks() {
  check(traffic::checksum("123456789", 9) == 0xb129, "the checksum is the datasheet's: CCITT-FALSE, its bytes the other way round");
  traffic::Table t;
  traffic::Reader r;
  auto say = [&](std::string body, bool comma = true, int spoil = 0) {
    char sum[8];
    snprintf(sum, sizeof(sum), "%X", (traffic::checksum(body.c_str(), body.size() - !comma) ^ spoil) & 0xffff);
    return body + sum + "\r\n";
  };
  auto hear = [&](const std::string& s, uint32_t now) {
    int lines = 0;
    for (char c : s) lines += r.receive(c, t, now);
    return lines;
  };
  // Airborne; altitude, position, track, speed and rate given.
  std::string one = "#A:ABC123,1000007B,TEST1   ,1200,1,50.50000,-100.25000,4500,4600,271,105,-500,-520,0,0,2,-60,20,1,5,";
  check(hear(say(one), 1000) == 1 && t.count(1000) == 1, "an aircraft is read");
  const traffic::Aircraft& a = t.list[0];
  check(a.icao == 0xabc123 && !strcmp(a.call, "TEST1") && a.airborne && a.placed && a.altitudeFt == 4500 && a.trackDeg == 271 &&
            a.hasTrack && a.speedKt == 105 && a.rateFpm == -500, "and what it says of itself");
  check(hear(say(one, false), 1500) == 1 && t.count(1500) == 1, "the checksum may leave its comma out; the same aircraft keeps its place");
  check(hear(say(one, true, 1), 1600) == 0 && t.badLines == 1, "a bad checksum is refused");
  check(hear("OK\r\nPROTOCOL_OUT=CONSOLE,CSBEE\r\n#A:\r\n#A:1,2\r\n,,,,\r\n", 1700) == 0, "answers and broken lines are not aircraft");
  check(hear(std::string(5000, 'A') + "\r\n" + say(one), 1800) == 1, "a line with no end does no harm");
  check(hear(say("#A:ABC124,00000001,,1200,0,0.0,0.0,0,0,0,0,0,0,0,0,2,-60,20,1,5,"), 1800) == 1 && !t.list[1].placed && !t.list[1].hasAltitude,
        "one heard without a position is not put at the equator");
  float nm = 0;
  const traffic::Aircraft* n = t.nearest(50.5, -100, 1900, nm);
  check(n && n->icao == 0xabc123 && near(nm, 9.54f, .05f), "the nearest is the one with a position");
  check(near(traffic::Table::distanceNm(10, 179.9, 10, -179.9), 11.8f, .1f), "across the date line");
  check(hear(say("#S:3,106,150,20,15,3,5,4,20,13999415,13456,"), 2000) == 1 && t.valid == 23 && t.heard == 165, "the receiver's own counts");
  check(a.squawk == 0x280 && a.category == 1 && a.signalDbm == -60 && a.frames == 6, "its squawk, category, signal and frames");
  // The receiver goes on repeating one for a minute after it was last heard.
  std::string repeated = "#A:ABC123,1000007B,TEST1   ,1200,1,50.50000,-100.25000,4500,4600,271,105,-500,-520,0,0,2,-60,20,0,0,";
  check(hear(say(repeated), 9000) == 1 && t.list[0].at == 1800 && t.list[0].placedAt == 1000, "one repeated is not one heard again, nor has it moved");
  double lat, lon;
  // Proves TFC-002.
  t.list[0].now(1000 + 12000, lat, lon);
  check(near(traffic::Table::distanceNm(50.5, -100.25, lat, lon), .35f, .01f) && lon < -100.25, "it is carried on along its track between positions");
  check(t.placed(t.list[0], 15000) && !t.placed(t.list[0], 1000 + traffic::Table::placeStaleMs), "an airborne one that has stopped moving is not drawn");
  check(t.count(1800 + traffic::Table::staleMs) == 0, "one not heard for 15 s is gone");
  // Proves TFC-007, TFC-008, TFC-009.
  // What else it sends: our reading of the fields past the thirteenth, and of a squawk not heard.
  {
    traffic::Table more;
    uint32_t now = 1000;
    for (char c : say("#A:C01234,310035,TEST2,7600,7,50.50000,-100.25000,4500,4725,271,105,-640,-600,39A8,48C8,2,-71,14,3,5,")) r.receive(c, more, now);
    const traffic::Aircraft& b = more.list[0];
    check(b.icao == 0xC01234 && b.hasSquawk && b.squawk == 07600 && !strcmp(traffic::squawkMeaning(b.squawk), "Radio failure"), "a squawk set aside for trouble is said");
    check(!strcmp(traffic::kindName(b.category), "Helicopter") && !strcmp(traffic::kindName(8), "Type not given") && !strcmp(traffic::kindName(255), "Type not given"), "its kind");
    check(b.accuracyM() == 30 && b.version == 2 && b.widthM == 50 && b.lengthM == 36 && b.signalDbm == -71 && b.frames == 8, "how good its position is, its size and its signal");
    check(b.flags & traffic::Aircraft::Ident && b.hasGpsAltitude == bool(0x310035 & 4), "its flags");
    for (char c : say("#A:C01235,1,TEST3,?,0,0,0,0,0,0,0,0,0,")) r.receive(c, more, now);
    check(more.count(now) == 2 && !more.list[1].hasSquawk, "a squawk not heard is none");
    float nm, seconds;
    check(traffic::closest({3, 4, 0, -240}, nm, seconds) && near(nm, 3, .01f) && near(seconds, 60, .5f), "how near one crossing will come, and when");
    check(traffic::closest({3, 4, 0, 240}, nm, seconds) && near(nm, 5, .01f) && seconds == 0, "one going away is at its nearest now");
    check(!traffic::closest({3, 4, 1, 1}, nm, seconds), "one keeping its distance has no nearest");
  }
  // Too close, by the traffic advisory systems' limits: seconds away, or within the distance; and the height.
  using traffic::Encounter;
  auto soon = [](Encounter e, bool low = false) { return traffic::threatSeconds(e, low ? traffic::lowLimits : traffic::highLimits); };
  // Head on, both at 120 kt: 240 kt of closing is 4 NM a minute.
  check(!std::isfinite(soon({3, 0, -240, 0, 0, 0})) && std::isfinite(soon({2.1f, 0, -240, 0, 0, 0})), "head on at our height: at 30 s, not 45");
  check(near(soon({2, 0, -240, 0, 0, 0}), 27.7f, .1f), "and how long there is");
  check(!std::isfinite(soon({2, 0, -240, 0, 0, 0}, true)) && std::isfinite(soon({1.3f, 0, -240, 0, 0, 0}, true)), "near the ground at 20 s");
  check(!std::isfinite(soon({2, 0, 240, 0, 0, 0})), "one going away is none");
  check(!std::isfinite(soon({1.5f, 1.2f, -240, 0, 0, 0})) && std::isfinite(soon({1.5f, .8f, -240, 0, 0, 0})), "nor one that passes over a mile abeam");
  check(soon({.3f, .3f, 60, 60, 0, 0}) == 0 && !std::isfinite(soon({.3f, .3f, 60, 60, 0, 0}, true)), "within 0.55 NM whichever way it goes; near the ground 0.2");
  check(!std::isfinite(soon({1, 0, -240, 0, 900, 0})) && std::isfinite(soon({1, 0, -240, 0, 790, 0})), "over 800 ft apart is none");
  check(std::isfinite(soon({1, 0, -240, 0, 1000, -2500})) && !std::isfinite(soon({1, 0, -240, 0, 1000, 2500})) && std::isfinite(soon({1, 0, -240, 0, -1000, 2500})),
        "unless the heights are closing as fast");
  check(!std::isfinite(soon({1.9f, 0, -240, 0, NAN, 0})) && std::isfinite(soon({1.3f, 0, -240, 0, NAN, 0})), "one that gives no height: at 20 s");
  traffic::Aircraft close;
  for (uint32_t ms = 5000; ms < 5900; ms += 100) close.judged(true, ms);
  check(!close.alerted, "not told before it has been a threat for a second");
  close.judged(true, 6000);
  check(close.alerted, "then told");
  close.judged(false, 9900);
  check(close.alerted, "still told a moment after");
  close.judged(false, 10000);
  check(!close.alerted, "and no longer after 4 s");
  // Proves TFC-003.
  // Our own transponder, heard with all the others; an aircraft that only passes close is not it.
  traffic::OwnShip own;
  traffic::Aircraft us;
  us.icao = 7, us.airborne = us.hasSpeed = us.hasTrack = true, us.speedKt = 118, us.trackDeg = 358;
  for (uint32_t ms = 1000; ms < 30000; ms += 100) own.judge(us, .06f, 40, 2, 121, ms);
  check(!own.icao, "not ours before it has gone with us for 30 s");
  own.judge(us, .1f, 40, 2, 121, 30000);
  for (uint32_t ms = 30100; ms < 60000; ms += 100) own.judge(us, .06f, 40, 2, 121, ms);
  check(!own.icao, "and from the start again once it has not");
  for (uint32_t ms = 60000; ms < 61000; ms += 100) own.judge(us, .06f, 40, 2, 121, ms);
  check(own.icao == 7, "ours after it");
  // Proves TFC-019.
  // One that has been seen well away from us in flight is not ours, however long it then stays close.
  traffic::OwnShip overtaken;
  traffic::Aircraft behind = us;
  behind.apart = true;
  for (uint32_t ms = 1000; ms < 90000; ms += 100) overtaken.judge(behind, .06f, 40, 2, 121, ms);
  check(!overtaken.icao, "an aircraft that came up from behind is not taken for ours");
  traffic::OwnShip parked;
  for (uint32_t ms = 1000; ms < 90000; ms += 100) parked.judge(us, .06f, 40, 2, 0, ms);
  check(!parked.icao, "none is ours while we stand still");
  for (int i = 0; i < 200; i++) hear(say("#A:" + std::to_string(200000 + i) + ",00000001,,1200,0,0.0,0.0,0,0,0,0,0,0,0,0,2,-60,20,1,5,"), 3000 + i);
  bool newest = false;
  for (const auto& b : t.list) newest |= b.icao == strtoul("200199", nullptr, 16);
  check(t.count(3200) == traffic::Table::most && newest, "a full table gives up the one not heard for longest");
}

int main() {
  trafficChecks();
  motionChecks(), compassChecks(), biasChecks(), warmthChecks(), pinChecks();
  printf("Cabin v2: %d checks, %d failed\n", checks, failures);
  return failures ? 1 : 0;
}
