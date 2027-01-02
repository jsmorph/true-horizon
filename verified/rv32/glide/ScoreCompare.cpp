// Independent host binary32 reference for the linked Spare score path.
#include <cfenv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <random>

static_assert(sizeof(float) == 4 && std::numeric_limits<float>::is_iec559);
static uint32_t bits(float f) {
  uint32_t x;
  std::memcpy(&x, &f, 4);
  return x;
}
static void row(uint32_t score, uint32_t at) {
  volatile int64_t signed_score = int64_t(score) - 2000000000LL;
  volatile float converted = static_cast<float>(signed_score);
  volatile float feet = -99999.0f;
  volatile float along = 0.0f;
  if (score != 0) {
    feet = converted / 2000.0f;
    volatile uint32_t range = at;
    volatile float f = static_cast<float>(range);
    along = f / 1000.0f;
  }
  std::printf("%u %u %u %u %u %u\n", score, at, bits(converted),
      bits(feet), bits(along), score != 0 && at != 0 ? 1u : 0u);
}
int main() {
  if (std::fesetround(FE_TONEAREST) || std::fegetround() != FE_TONEAREST) return 1;
  constexpr uint32_t edge[] = {0,1,2,1000,16777215,16777216,16777217,
    1819999999,1820000000,1820000001,1820000008,1820000016,
    1999999999,2000000000,2000000001,2399999999,2400000000,2400000001,
    4294967294u,4294967295u};
  for (auto x : edge) for (auto y : edge) row(x,y);
  std::mt19937 gen(657271);
  for (int i = 0; i < 4096; ++i) { uint32_t x = gen(), y = gen(); row(x,y); }
}
