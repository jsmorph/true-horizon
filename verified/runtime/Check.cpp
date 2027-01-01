#include "Backend.h"
#include "Shadow.h"
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <random>

using namespace chooserShadow;
using glide::Result;
using glide::noAirport;

namespace {
Wasm wasm;
#ifdef WITH_NATIVE
Native native;
#endif

Result fields(int count) {
  Result r{};
  r.valid = true;
  r.fieldCount = count;
  for (int i = 0; i < count; ++i) {
    r.field[i].airport = i;
    r.field[i].spare.ft = 0;
  }
  return r;
}

// Row data and stock choices from GlideChoice.cpp, expected state from Node.
void replay() {
  History histories[4]{};
#ifdef WITH_NATIVE
  History nativeHistories[4]{};
#endif
  Stats stats;
  int trial;
  while (std::cin >> trial) {
    int count, baseline;
    uint32_t tick;
    uint64_t ex, id, rival, since;
    std::cin >> tick >> ex >> baseline >> id >> rival >> since >> count;
    assert(std::cin && trial >= 0 && trial < 4 && count > 0 && count <= glide::fieldCapacity);
    Result r = fields(count);
    for (int i = 0; i < count; ++i) {
      unsigned airport;
      std::cin >> airport >> r.field[i].spare.ft;
      assert(std::cin && airport && airport <= navdata::airportCount);
      r.field[i].airport = airport - 1;
    }
    auto& h = histories[trial];
    uint16_t except = ex ? ex - 1 : noAirport;
#ifdef WITH_NATIVE
    auto& saved = nativeHistories[trial];
    auto c = step(native, saved, r, tick, except);
    assert(c.status == Status::ok && saved.airport == id && saved.rival == rival && saved.since == since);
#endif
    stats.observe(wasm, h, r, tick, baseline, except);
    assert(stats.status == Status::ok && stats.shadow >= 0 && stats.shadow < count);
    assert(key(r.field[stats.shadow].airport) == id);
    assert(h.airport == id && h.rival == rival && h.since == since);
#ifdef WITH_NATIVE
    assert(c.index == stats.shadow);
#endif
  }
  assert(std::cin.eof() && stats.frames == 33 && stats.baselineMisses == 16);
  printf("Panel replay: %u frames, %u differences, %u baseline misses, 0 shadow misses\n",
         stats.frames, stats.different, stats.baselineMisses);
}

template<class Engine>
void boundaries(Engine& engine) {
  History h;
  auto run = [&](const Result& r, uint32_t tick, int expected, uint16_t ex = noAirport) {
    auto d = step(engine, h, r, tick, ex);
    assert(d.status == Status::ok && d.index == expected);
    assert(h.airport == (expected < 0 ? 0 : key(r.field[expected].airport)));
  };
  assert(margin(-0.00000001f) == 1048575 && margin(-0.0f) == 1048576);
  assert(margin(-65536) == 0 && margin(65536) == 2097152);
  auto r = fields(4);
  r.field[0].airport = noAirport;
  r.field[1].spare.ft = -99999;
  r.field[2].spare.ft = -0.01f;
  run(r, 0, 3);
  run(r, 1, 2, 3);
  std::swap(r.field[2], r.field[0]);
  run(r, 2, 0, 3);
  run(fields(1), 3, -1, 0);
  run(fields(0), 4, -1);
  run(fields(1), 5, 0);
  assert(h.airport == 1);

  // A better challenger starts before the 32-bit wrap. Airport zero is real.
  const uint32_t start = 0xfffffc00;
  r = fields(2);
  r.field[1].spare.ft = -1;
  run(r, start-1, 0);
  r.field[1].spare.ft = 1500;
  run(r, start, 0);
  assert(h.rival == 2 && h.since == start);
  run(r, start+2999, 0);
  assert(h.time == uint64_t(start)+2999 && h.since == start);
  run(r, start+3000, 1);
  assert(!h.rival && !h.since);

  r.field[0].spare.ft = 1500;
  r.field[1].spare.ft = 0;
  run(r, 2000, 1);
  run(r, 7000, 0);
  assert(h.time == 7000 && !h.rival);

  // The renderer jumps time between scenarios. A stale incumbent should
  // not start a new dwell when all fields are short.
  Stats stats;
  History shadow;
  glide::Chooser stock;
  r.field[0].spare.ft = -100;
  r.field[1].spare.ft = -1000;
  stats.observe(engine, shadow, r, 0, stock.update(r, 0));
  r.field[0].spare.ft = -8000;
  stats.observe(engine, shadow, r, 5000, stock.update(r, 5000));
  assert(stats.baseline == 0 && stats.shadow == 1 && stats.afterGap == 1);
  assert(stats.different == 1 && !stats.baselineMisses);

  for (float bad : {NAN, INFINITY, -INFINITY, -65537.f, 65537.f}) {
    r.field[0].spare.ft = bad;
    assert(step(engine, h, r, 8000).status == Status::input);
  }
  r = fields(2);
  r.field[1].airport = 0;
  assert(step(engine, h, r, 8000).status == Status::input);
  r.field[1].airport = navdata::airportCount;
  assert(step(engine, h, r, 8000).status == Status::input);
  assert(step(engine, h, fields(0), 8000, navdata::airportCount).status == Status::input);
  r.fieldCount = glide::fieldCapacity + 1;
  assert(step(engine, h, r, 8000).status == Status::input);
  r.fieldCount = -1;
  assert(step(engine, h, r, 8000).status == Status::input);
  assert(step(engine, h, Result{}, 8000).status == Status::input);
  assert(h.time == 7000 && h.airport == 1);
}

struct Fault {
  int fault;
  bool offer(const uint64_t (&)[10], uint64_t& out) {
    out = fault == 1 ? 2 : 1;
    return fault != 0;
  }
  bool settle(const uint64_t (&)[7], uint64_t (&out)[3]) {
    out[0] = fault == 3 ? UINT64_MAX : 1;
    out[1] = fault == 4 ? 99 : 0;
    out[2] = 0;
    return fault != 2;
  }
};

void faults() {
  Stats stats;
  for (int i = 0; i <= 4; ++i) {
    History h{1, 2, 7, 9, noAirport, true};
    Fault fake{i};
    stats.observe(fake, h, fields(1), 10, 0);
    assert(!h.started && !h.rival && stats.shadow == -1 && stats.baseline == 0);
  }
  assert(!stats.frames && stats.failedCall == 2 && stats.badOutput == 3);
}

#ifdef WITH_NATIVE
void differential() {
  std::mt19937 random(37);
  History a, b;
  uint32_t tick = 0xffff0000;
  unsigned calls = 0;
  constexpr int count = 20000;
  for (int n = 0; n < count; ++n) {
    auto r = fields(random() % (glide::fieldCapacity+1));
    for (int i = 0; i < r.fieldCount; ++i)
      r.field[i].spare.ft = (int(random() % 81921) - 40960) / 32.f;
    std::shuffle(r.field, r.field+r.fieldCount, random);
    uint16_t ex = random()%8 ? noAirport : random()%glide::fieldCapacity;
    tick += random()%2000;
    auto d = step(wasm, a, r, tick, ex);
    auto e = step(native, b, r, tick, ex);
    assert(d.status == Status::ok && e.status == Status::ok && d.index == e.index);
    assert(a.airport == b.airport && a.rival == b.rival && a.since == b.since);
    calls += r.fieldCount + 1;
  }
  printf("WAMR and generated C agree on %d further frames (%u calls each)\n", count, calls);
}
#endif
}  // namespace

int main() {
  assert(wasm.begin());
#ifdef WITH_NATIVE
  assert(native.begin());
  boundaries(native);
  differential();
#endif
  boundaries(wasm);
  replay();
  faults();
  printf("WAMR peak pool use: %u bytes\n", wasm.peakPoolBytes());
  wasm.end();
  History h;
  assert(step(wasm, h, fields(1), 0).status == Status::runtime);
  assert(wasm.begin());
  assert(step(wasm, h, fields(1), 0).status == Status::ok);
  wasm.end();
}
