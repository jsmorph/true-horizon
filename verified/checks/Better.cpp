// The current field is tight and constant. The alternative always has 800 ft
// more. No other alert can explain a change of notice.
#include "Glide.h"
#include <cstdio>

int main() {
  for (int trial = 0; trial < 3; ++trial) {
    glide::Watch watch;
    for (unsigned i = 0; i <= 25; ++i) {
      // A changes to B on the fifth second. A, B and A each get eight seconds
      // in the second trial. The control keeps A throughout a clock wrap.
      unsigned id = trial == 0 ? (i < 5 ? 1 : 2) : trial == 1 && i >= 8 && i < 16 ? 2 : 1;
      uint32_t tick = (trial == 2 ? 0xfffff000u : 1000u) + i * 1000u;
      auto event = watch.update(100, 60, id-1, 900, tick);
      if (event != glide::Quiet && event != glide::Better) return 2;
      std::printf("%d %u %u %u %d\n", trial, i, tick, id, int(event == glide::Better));
    }
  }
}
