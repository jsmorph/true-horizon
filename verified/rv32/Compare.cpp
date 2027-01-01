// Compare the actual RV32 paths simulated by LeanExe with an independent
// WAMR state and the unmodified Watch on the three constant-margin traces.
#include "Backend.h"
#include "Glide.h"
#include <array>
#include <cassert>
#include <cstdio>

int main() {
  using namespace chooserShadow;
  Wasm wasm;
  assert(wasm.begin());
  glide::Watch stock;
  std::array<uint32_t, 2048> reported{};
  unsigned k, i, now, raw, fallback, target, event, clock, pending, age, bucket;
  uint64_t p = 0, a = 0;
  unsigned previous = 0, paths = 0, frames = 0, differences = 0;
  constexpr unsigned lengths[] = {26, 26, 26, 11, 4, 10};
  for (unsigned trace = 0; trace < 6; ++trace) {
    for (unsigned step = 0; step < lengths[trace]; ++step) {
      assert(std::scanf("%u%u%u%u%u%u%u%u%u%u%u", &k, &i, &now, &raw, &fallback,
                        &target, &event, &clock, &pending, &age, &bucket) == 11);
      assert(k == trace && i == step && raw <= 65535 && fallback <= 2);
      if (!i) {
        stock.begin();
        reported.fill(0);
        p = a = 0;
        previous = now;
      }
      const unsigned id = raw == 65535 ? 0 : raw + 1;
      uint32_t& bits = reported[id >> 5];
      const uint32_t mask = 1u << (id & 31);
      uint64_t dt[1], y[3];
      assert(wasm.call<Op::phase_tick32>({previous, now}, dt));
      assert(wasm.call<Op::better_betterDwell>({p, a, dt[0], id, (bits & mask) != 0, fallback == 2}, y));
      previous = now;
      p = y[0];
      a = y[1];
      if (y[2]) bits |= mask;
      assert(pending == p && age == a && clock == now && bucket == bits);
      assert(target == event && target == (y[2] == 1 ? 3 : fallback));
      paths |= 1u << target;
      ++frames;
      if (k < 3) {
        const auto actual = stock.update(100, 60, raw, 900, now);
        const bool different = actual != target;
        assert(different == ((k == 0 && (i == 5 || i == 10)) || (k == 1 && i == 21)));
        if (different) {
          ++differences;
          std::printf("Trace %u, second %u, airport %u, stock %u, RV32 and WAMR %u\n",
                      k, i, raw, unsigned(actual), target);
        }
      }
    }
  }
  char extra;
  assert(std::scanf(" %c", &extra) == EOF && paths == 15 && differences == 3);
  wasm.end();
  std::printf("%u RV32/WAMR frames agreed across all four continuations\n", frames);
}
