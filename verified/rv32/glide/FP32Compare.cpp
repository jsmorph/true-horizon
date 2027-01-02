// Independent host IEC 60559 binary32 comparison. Canonicalize only NaN
// output payloads, which may differ between the host and RISC-V.
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <random>

static_assert(sizeof(float) == 4 && std::numeric_limits<float>::is_iec559);
static float as_float(uint32_t x) {
  float f;
  std::memcpy(&f, &x, 4);
  return f;
}
static uint32_t bits(float f) {
  if (std::isnan(f)) return 0x7fc00000u;
  uint32_t x;
  std::memcpy(&x, &f, 4);
  return x;
}

static void row(uint32_t a, uint32_t b) {
  volatile float x = as_float(a), y = as_float(b);
  volatile uint32_t word = a;
  volatile float cvt = static_cast<float>(word);
  volatile float mul = x * y;
  volatile float div = x / y;
  // The actual host worker's time calculation. b is ground speed in
  // tenths of a knot; a supplies the raw binary32 distance in nm.
  volatile uint32_t speed_int = b;
  volatile float converted = static_cast<float>(speed_int);
  volatile float speed = converted / 10.0f;
  volatile float sec = std::numeric_limits<float>::infinity();
  if (speed > 1.0f) {
    volatile float hours = x / speed;
    sec = hours * 3600.0f;
  }
  std::printf("%u %u %u %u %u %u\n", a, b, bits(cvt), bits(mul), bits(div), bits(sec));
}
int main() {
  if (std::fesetround(FE_TONEAREST) != 0 || std::fegetround() != FE_TONEAREST) return 1;
  constexpr uint32_t edges[] = {
    0,1,2,3,9,10,11,12,0x007fffff,0x00800000,0x00800001,0x3f000000,
    0x3f7fffff,0x3f800000,0x3f800001,0x40000000,0x41200000,0x45610000,
    0x4b7fffff,0x4b800000,0x4b800001,0x4b800003,0x7f7ffffe,0x7f7fffff,
    0x7f800000,0x7f800001,0x7fc00000,0x80000000,0x80000001,0x807fffff,
    0x80800000,0xbf800000,0xff7fffff,0xff800000,0xff800001,0xffc00000,
    16777215,16777216,16777217,16777219,4294967295u
  };
  for (auto a : edges) for (auto b : edges) row(a,b);
  std::mt19937 gen(421711);
  for (int i = 0; i < 4096; ++i) {
    const uint32_t a = gen(), b = gen();
    row(a, b);
  }
}
