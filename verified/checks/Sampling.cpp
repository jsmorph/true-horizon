#include <cmath>
#include <cstdint>
#include <cstdio>
#include <initializer_list>

// Procedural DEM. The fixture header is extracted verbatim by compare.sh.
constexpr float base = 3;
static int16_t heights[4];
static bool spike;
static long row, col;
static unsigned samples;

static int16_t sample(int, long i, long j) {
  if (!samples) { row = i; col = j; }
  int idx = samples++ % 4;
  if (spike) return i == 59977 && j == 216000 ? 1000 : 0;
  return heights[idx];
}
#include "../build/TerrainFixture.h"

int main() {
  for (int k = 0; k < 8; ++k) {
    for (int v = 0; v < 64; ++v) {
      int lat = 39111111 + 19813*v, lon = -75433333 + 37123*v;
      heights[0] = -1234 + (v & 1);
      heights[1] = 7654 + ((v>>1)&1);
      heights[2] = -80 + ((v>>2)&1);
      heights[3] = 254 + ((v>>3)&1);
      float water;
      bool wet;
      samples = 0;
      float h = storeHeight(k,lat/1e6,lon/1e6,water);
      float peak = storeHighest(k,lat/1e6,lon/1e6,wet);
      printf("cell %d %d %d %ld %ld",k,lat,lon,row,col);
      for (auto a : heights) printf(" %d",a);
      printf(" %.9g %.9g %g %d\n",h,water,peak,wet);
    }
  }
  spike = true;
  for (int lat : {40019999,40020000,40020001}) {
    samples = 0;
    bool wet;
    float h = storeHighest(0,lat/1e6,0,wet);
    printf("spike %d %ld %ld %g\n",lat,row,col,h);
  }
}
