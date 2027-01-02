// Independent host classification for the actual isfinite guard helper.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <random>

static_assert(sizeof(float) == 4 && std::numeric_limits<float>::is_iec559);
static void row(uint32_t bits) {
  float x;
  std::memcpy(&x, &bits, 4);
  std::printf("%u %u\n", bits, std::isfinite(x) ? 1u : 0u);
}
int main() {
  constexpr uint32_t edge[] = {0,1,0x007fffff,0x00800000,0x3f800000,0x7f7ffffe,0x7f7fffff,
    0x7f800000,0x7f800001,0x7fbfffff,0x7fc00000,0x7fffffff};
  for (auto x : edge) { row(x); row(x | 0x80000000); }
  std::mt19937 gen(625819);
  for (int i=0; i<4096; ++i) row(gen());
}
