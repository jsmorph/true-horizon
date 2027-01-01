#pragma once
#include <stdint.h>
#include <string.h>
#include <math.h>

namespace glideKernel {
using U = uint32_t;
using Pair = uint64_t;
extern "C" {
Pair glide_quant(U,U,U);
Pair glide_cell(U,U,U,U,U);
Pair glide_vertex(U,U,U,U);
Pair glide_peak(U,U,U,U);
U glide_horizonEnd(U,U);
}
inline U lo(Pair x) { return U(x); }
inline U hi(Pair x) { return U(x >> 32); }
constexpr U gap = 20000001;
inline Pair bounds(float f, U k, U bias = 0) {
  static_assert(sizeof(f) == sizeof(U));
  U bits;
  memcpy(&bits,&f,sizeof(bits));
  return glide_quant(bits,k,bias);
}
// Tie away from zero. The multiplier and the magnitude have at most
// 14 and 24 significant bits respectively. Both endpoints come from RV32.
inline U nearest(float f, U k) {
  Pair b = bounds(f,k);
  double v = double(f)*k;
  double mid = double(int32_t(lo(b))) + .5;
  return v < mid || (v == mid && f < 0) ? lo(b) : hi(b);
}

// The four requested vertices come from an immutable view during this call.
// A fetch returns the raw signed sample biased by 32768, or 65536 on a miss.
template<class Fetch>
U terrainCode(long row, long col, float dr, float dc, long width, Fetch read) {
  if (!(width > 0 && width <= 1296000 && row >= 0 && row <= width/2 && col >= 0 &&
        col <= width && dr >= -65536 && dr < 65536 && dc >= -65536 && dc < 65536)) return gap;
  Pair origin = glide_cell(row,col,lo(bounds(dr,1,65536)),lo(bounds(dc,1,65536)),width);
  if (lo(origin) == UINT32_MAX) return gap;
  U h[4];
  for (U k = 0; k < 4; ++k) {
    Pair p = glide_vertex(lo(origin),hi(origin),width,k);
    h[k] = read(lo(p) >> 16,lo(p) & 65535,hi(p));
  }
  return lo(glide_peak(h[0],h[1],h[2],h[3]));
}
}  // namespace glideKernel
