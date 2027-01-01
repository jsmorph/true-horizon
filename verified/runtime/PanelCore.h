#pragma once
#include <math.h>
#include <initializer_list>
#include <string.h>
#include "Backend.h"
#include "Psram.h"

#define HORIZON_SHADOW_CORE 1

namespace chooserShadow {
struct Comparison {
  unsigned frames = 0, differences = 0, rejected = 0;
  void observe(bool same) { ++frames; differences += !same; }
  void report(const char* label) const {
#ifdef ARDUINO
    Serial.printf(
#else
    printf(
#endif
        "CORE %s frames=%u differences=%u skipped=%u\n", label, frames, differences, rejected);
  }
};

struct Clock {
  uint32_t previous = 0;
  bool started = false;
  bool elapsed(uint32_t now, uint64_t (&dt)[1]) {
    bool ok = engine.call<Op::phase_tick32>({started ? previous : now,now}, dt);
    previous = now;
    started = true;
    return ok;
  }
};

struct Core {
  bool running = false;
  unsigned tested = 0, faults = 0;
  Comparison phase, alerts, encounters, sources, escapes, lead, size, better;

  bool fail() {
    ++faults;
    running = false;
    engine.end();
    return false;
  }

  bool start() {
    // The panel's external heap becomes available after global construction.
    if (!history) history = psram::make<HistoryBuffers>();
    if (!history || !engine.begin()) return fail();
    static constexpr uint64_t expected[][maxResults] = {
#include "Probes.inc"
    };
    static_assert(sizeof expected / sizeof expected[0] == operationCount);
    uint64_t input[maxArgs], output[maxResults];
    for (unsigned i=0; i<maxArgs; ++i) input[i] = 0x100000001ULL * (i+1);
    for (unsigned i=0; i<operationCount; ++i) {
      auto sig = signatures[i];
      if (!engine.invoke(i, input, sig.args, output, sig.results) ||
          memcmp(output, expected[i], sig.results * sizeof(uint64_t))) return fail();
      ++tested;
    }
    return running = true;
  }

  void report() const {
#ifdef ARDUINO
    Serial.printf(
#else
    printf(
#endif
        "CORE boot=%u/%u faults=%u\n", tested, operationCount, faults);
    phase.report("flight");
    alerts.report("traffic");
    encounters.report("advisory");
    sources.report("altitude");
    escapes.report("escape");
    lead.report("lead");
    size.report("hold");
    better.report("better");
  }

  struct Flight {
    Clock clock;
    uint64_t state = 0, candidate = 0, age = 0, blind = 0;
  } flight;

  void resetFlight(unsigned state = 0) { flight = {{},state,state,0,0}; }

  static uint64_t speed(float x) {
    return isfinite(x) && x >= 0 ? 1 + uint64_t(lroundf(x * 10)) : 0;
  }

  void air(uint32_t now, float ias, float gs, float height, float threshold, unsigned actual) {
    if (!running) return;
    if (!(threshold >= 5 && threshold <= 300) || ias > 1000 || gs > 1000 || height > 100000) {
      ++phase.rejected;
      return resetFlight();
    }
    const uint64_t i = speed(ias), g = speed(gs), f = speed(threshold)-1;
    const uint64_t h = isfinite(height) ? 1 + uint64_t(lroundf(fmaxf(0,height))) : 0;
    auto& x = flight;
    uint64_t dt[1], fast[1], run[1], seen[1], y[3];
    if (!x.clock.elapsed(now,dt) ||
        !engine.call<Op::phase_fastEnough>({x.state,i,g,h,f}, fast) ||
        !engine.call<Op::phase_blindRun>({x.blind,dt[0],fast[0],h}, run) ||
        !engine.call<Op::phase_evidence>({x.state,i,g,h,fast[0],run[0]}, seen) ||
        !engine.call<Op::phase_confirmFlight>({x.state,x.candidate,x.age,dt[0],seen[0]}, y) ||
        y[0]>2 || y[1]>2 || y[2]>=1000 || run[0]>10001) {
      fail();
      return;
    }
    x = {x.clock,y[0],y[1],y[2],run[0]};
    phase.observe(x.state == actual);
  }

  // Observe the source decision given the panel's time since the pod
  // became healthy. Use an elapsed clock starting at zero across tick wrap.
  void altitude(bool pod, bool cabin, unsigned prior, uint32_t age, unsigned actual) {
    if (!running) return;
    uint64_t y[3];
    if (!engine.call<Op::horizon_altitude>({pod,cabin,prior,pod,0,age}, y) ||
        y[0]>2 || y[1]!=pod || y[2]) {
      fail();
      return;
    }
    sources.observe(y[0] == actual);
  }

  static uint64_t clearance(float x) {
    return isfinite(x) ? uint64_t(1048576 + int32_t(floorf(x * 16))) : 0;
  }

  void escape(float climb, float left, float right, bool heading, bool glide, unsigned actual) {
    if (!running) return;
    for (float x : {climb,left,right}) {
      if (isfinite(x) && !(x > -65536 && x <= 65536)) {
        ++escapes.rejected;
        return;
      }
    }
    uint64_t y[1];
    if (!engine.call<Op::horizon_escape>({clearance(climb),clearance(left),clearance(right),
                                         heading,glide}, y) || y[0]>3) {
      fail();
      return;
    }
    escapes.observe(y[0] == actual);
  }

  void advisory(bool low, float north, float east, float vn, float ve, float h, float rate,
                bool actual) {
    if (!running) return;
    if (!(fabsf(north)<=70 && fabsf(east)<=70 && fabsf(vn)<=2000 && fabsf(ve)<=2000 &&
          (!isfinite(h) || fabsf(h)<=1000000) && fabsf(rate)<=1000000)) {
      ++encounters.rejected;
      return;
    }
    uint64_t metrics[3], y[3];
    const bool known = isfinite(h);
    const uint64_t height = known ? scaled(fabsf(h),1) : 0;
    const uint64_t closing = known && h*rate < 0 ? scaled(fabsf(rate),1) : 0;
    if (!engine.call<Op::encounter_metrics>({scaled(fabsf(north),100),scaled(fabsf(east),100),
        scaled(fabsf(vn),1),scaled(fabsf(ve),1),north*vn<0,east*ve<0}, metrics) ||
        metrics[0]>100000000 || metrics[1]>100000000 || metrics[2]>10000000 ||
        !engine.call<Op::encounter_advisoryTime>({low,known,metrics[0],metrics[1],metrics[2],
                                                   height,closing}, y) || y[0]>1 || !y[2]) {
      fail();
      return;
    }
    encounters.observe(y[0] == actual);
  }

  struct Contact {
    Clock clock;
    uint32_t id = 0;
    uint64_t state = 0, age = 0;
  };

  struct HistoryBuffers {
    Contact contacts[2][64]{};
    uint8_t reported[8192]{};  // One bit per uint16_t key. Zero means no candidate.
  };
  HistoryBuffers* history = nullptr;

  void forget(bool sim, unsigned slot) {
    if (running) history->contacts[sim][slot] = {};
  }

  void traffic(bool sim, unsigned slot, uint32_t id, uint32_t now, bool danger, bool actual) {
    if (!running) return;
    auto& c = history->contacts[sim][slot];
    if (c.id != id) c = {{},id,0,0};
    uint64_t dt[1], y[2];
    if (!c.clock.elapsed(now,dt) ||
        !engine.call<Op::phase_watch>({c.state,c.age,dt[0],danger}, y) ||
        y[0]>2 || y[1]>=4000 || (!y[0] && y[1]) || (y[0]==1 && y[1]>=1000)) {
      fail();
      return;
    }
    c.state = y[0];
    c.age = y[1];
    alerts.observe((c.state == 2) == actual);
  }

  struct Offers {
    Clock clock;
    uint64_t pending = 0, age = 0;
  } offers;

  void resetOffers() {
    offers.clock = {};
    offers.pending = offers.age = 0;
    if (history) memset(history->reported, 0, sizeof history->reported);
  }
  void alternative(uint32_t now, uint16_t id, bool shortNow, bool actual) {
    if (!running) return;
    auto& x = offers;
    auto& byte = history->reported[id >> 3];
    const uint8_t mask = 1u << (id & 7);
    const bool seen = byte & mask;
    uint64_t dt[1], y[3];
    if (!x.clock.elapsed(now, dt) ||
        !engine.call<Op::better_betterDwell>({x.pending,x.age,dt[0],id,seen,shortNow}, y) ||
        (y[0] && y[0] != id) || y[1] >= 5000 || y[2] > 2 || (y[2] && (!id || seen))) {
      fail();
      return;
    }
    x.pending = y[0];
    x.age = y[1];
    if (y[2]) byte |= mask;
    better.observe((y[2] == 1) == actual);
  }

  static uint64_t scaled(double x, double factor = 1e6) { return uint64_t(x * factor + .5); }
  void turn(float kt, float degrees, float actual) {
    if (!running) return;
    if (!(kt >= 0 && kt <= 1000) || !isfinite(degrees) || !isfinite(actual)) {
      ++lead.rejected;
      return;
    }
    double radians = fmin(fabs(double(degrees)),120.) * .017453292519943295;
    uint64_t y[1];
    if (!engine.call<Op::turns_turnLead>({scaled(kt,1000),scaled(sin(radians)),
                                         scaled(1+cos(radians))}, y) || y[0]>11000000) {
      fail();
      return;
    }
    lead.observe(fabs(y[0]*1e-6 - actual) <= 0.00005);
  }

  void hold(float kt, float distance, float minutes, float leg, float width) {
    if (!running) return;
    if (!(kt>=0 && kt<=1000 && distance>=0 && distance<=200 && minutes>=0 && minutes<=12)
        || (distance>0 && !scaled(distance)) || !isfinite(leg) || !isfinite(width)) {
      ++size.rejected;
      return;
    }
    uint64_t y[2];
    if (!engine.call<Op::turns_holdSize>({scaled(kt,1000),scaled(distance),scaled(minutes,1000)}, y)
        || y[0]>200000000 || y[1]>11000000) {
      fail();
      return;
    }
    size.observe(fabs(y[0]*1e-6 - leg) <= 0.0002 && fabs(y[1]*1e-6 - width) <= 0.00001);
  }
};

inline Core core;
}  // namespace chooserShadow
