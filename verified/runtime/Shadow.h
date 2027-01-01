#pragma once
#include "Glide.h"
#include "History.h"

namespace chooserShadow {
constexpr uint32_t freshMs = 5000;  // Same freshness limit as stepGlide.
enum class Status { ok, input, runtime, output };
struct Decision {
  Status status;
  int index = -1;  // Always an original Result::field index, never a compacted index.
  bool reachable = false;
};

inline uint64_t key(uint16_t airport) {
  return airport == glide::noAirport ? 0 : uint64_t(airport) + 1;
}

inline bool inTable(uint16_t airport) {
  return airport != glide::noAirport && airport < navdata::airportCount;
}

// Convert only after checking the bounds. Floor before applying the bias so
// that even a tiny negative float stays strictly below the zero threshold.
inline uint64_t margin(float feet) {
  return uint64_t(1048576 + int32_t(floorf(feet * 16)));
}

// An invalid observation breaks continuous dwell. The caller resets history
// on failure. This function commits only a complete, checked result.
template<class Engine>
Decision step(Engine& engine, History& history, const glide::Result& r, uint32_t tick,
              uint16_t except = glide::noAirport) {
  if (!r.valid || r.fieldCount < 0 || r.fieldCount > glide::fieldCapacity ||
      (except != glide::noAirport && !inTable(except))) return {Status::input};

  const uint32_t delta = tick - uint32_t(history.time);
  const bool resume = history.started && history.excluded == except && delta < freshMs;
  const History prev = resume ? history : History{};
  const uint64_t now = resume ? prev.time + delta : tick;
  if (resume && now < prev.time) return {Status::input};
  const uint64_t ex = key(except);
  struct Row {
    uint64_t id = 0, raw = 0, surface = 0, length = 0;
    int index = -1;
  };
  Row best, old;
  bool available = false, any = false;
  for (int i = 0; i < r.fieldCount; ++i) {
    const auto& f = r.field[i];
    const float ft = f.spare.ft;
    if (f.airport == glide::noAirport || ft == -99999) continue;
    if (!inTable(f.airport) || !isfinite(ft) || ft < -65536 || ft > 65536)
      return {Status::input};
    for (int j = 0; j < i; ++j)
      if (r.field[j].airport == f.airport && r.field[j].spare.ft != -99999)
        return {Status::input};

    const Row row{key(f.airport), margin(ft), uint64_t(glide::surfaceRank(f.airport)),
                  uint64_t(glide::lengthRank(f.airport)), i};
    if (row.id != ex) {
      any = true;
      available |= ft >= 0;
      if (row.id == prev.airport) old = row;
    }
    uint64_t flag;
    if (!engine.offer({row.id, row.raw, row.surface, row.length, best.id, best.raw,
                       best.surface, best.length, prev.airport, ex}, flag))
      return {Status::runtime};
    if (flag > 1 || (flag && row.id == ex)) return {Status::output};
    if (flag) best = row;
  }
  if ((best.id != 0) != any) return {Status::output};

  uint64_t out[3];
  if (!engine.settle({best.id, best.raw, old.id, old.raw, prev.rival, prev.since, now}, out))
    return {Status::runtime};
  const auto [chosen, rival, since] = out;
  const Row& selected = chosen == best.id ? best : old;
  if (selected.id != chosen || (chosen != 0) != any ||
      (available && selected.raw < 1048576) ||
      (chosen == best.id ? (rival || since)
                         : (rival != best.id || since > now ||
                            since != (rival == prev.rival ? prev.since : now))))
    return {Status::output};
  history = {chosen, rival, since, now, except, true};
  return {Status::ok, selected.index, available};
}

struct Stats {
  uint32_t frames = 0, different = 0, afterGap = 0, baselineMisses = 0;
  uint32_t badInput = 0, failedCall = 0, badOutput = 0;
  int baseline = -1, shadow = -1;
#ifdef ARDUINO
  uint32_t worstUs = 0;
  void report(const char* name) const {
    Serial.printf("PANEL SHADOW %s frames=%u different=%u after_gap=%u stock_misses=%u input_errors=%u "
                  "call_errors=%u output_errors=%u worst_us=%u\n", name, unsigned(frames),
                  unsigned(different), unsigned(afterGap), unsigned(baselineMisses), unsigned(badInput),
                  unsigned(failedCall), unsigned(badOutput), unsigned(worstUs));
  }
#endif
  Status status = Status::ok;

  // No reference to the live chooser, display, alerts or guidance.
  template<class Engine>
  void observe(Engine& engine, History& history, const glide::Result& r,
               uint32_t tick, int actual, uint16_t except = glide::noAirport) {
#ifdef ARDUINO
    const uint32_t start = micros();
#endif
    const bool gap = history.started && tick - uint32_t(history.time) >= freshMs;
    const auto result = step(engine, history, r, tick, except);
#ifdef ARDUINO
    const uint32_t elapsed = micros() - start;
    if (elapsed > worstUs) worstUs = elapsed;
#endif
    status = result.status;
    baseline = actual;
    shadow = result.index;
    if (status != Status::ok) {
      badInput += status == Status::input;
      failedCall += status == Status::runtime;
      badOutput += status == Status::output;
      history = {};
      return;
    }
    ++frames;
    different += actual != shadow;
    afterGap += gap && actual != shadow;
    if (result.reachable && (actual < 0 || actual >= r.fieldCount ||
                             !(r.field[actual].spare.ft >= 0))) ++baselineMisses;
  }
};
}  // namespace chooserShadow
