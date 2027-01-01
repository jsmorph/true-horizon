#pragma once
#include <stdint.h>
#include <string.h>
#include <math.h>

namespace glideKernel {
using U = uint32_t;
using Pair = uint64_t;
extern "C" {
U glide_nearest(U,U);
Pair glide_quant(U,U,U);
Pair glide_cell(U,U,U,U,U);
Pair glide_vertex(U,U,U,U);
Pair glide_peak(U,U,U,U);
U glide_horizonEnd(U,U);
}
inline U lo(Pair x) { return U(x); }
inline U hi(Pair x) { return U(x >> 32); }
constexpr U gap = 20000001;
inline U binary32(float f) {
  static_assert(sizeof(f) == sizeof(U));
  U bits;
  memcpy(&bits,&f,sizeof(bits));
  return bits;
}
inline Pair bounds(float f, U k, U bias = 0) {
  return glide_quant(binary32(f),k,bias);
}
inline U nearest(float f, U k) {
  return glide_nearest(binary32(f),k);
}

#ifdef __riscv
#define GLIDE_CALC __attribute__((noipa, aligned(4), optimize("O2","no-optimize-sibling-calls"), target("arch=rv32imaf_zicsr_zifencei")))
#else
#define GLIDE_CALC
#endif
extern "C" GLIDE_CALC void horizon_grid(U* w) {
  const U dr = U(glide_quant(w[2],1,65536));
  const U dc = U(glide_quant(w[3],1,65536));
  const Pair o = glide_cell(w[0],w[1],dr,dc,w[4]);
  w[5] = U(o);
  // These are pure address calculations. Ignore all four on a rejected
  // origin. No tile is read until the origin has passed the check.
  #ifdef __riscv
  #pragma GCC unroll 4
  #endif
  for (U k = 0; k < 4; ++k) {
    const Pair p = glide_vertex(U(o),U(o >> 32),w[4],k);
    w[6+3*k] = U(p) >> 16;
    w[7+3*k] = U(p) & 65535;
    w[8+3*k] = U(p >> 32);
  }
}

// The four requested vertices come from an immutable view during this call.
// A fetch returns the raw signed sample biased by 32768, or 65536 on a miss.
template<class Fetch>
U terrainCode(long row, long col, float dr, float dc, long width, Fetch read) {
  if (!(width > 0 && width <= 1296000 && row >= 0 && row <= width/2 && col >= 0 &&
        col <= width && dr >= -65536 && dr < 65536 && dc >= -65536 && dc < 65536)) return gap;
  U w[18] = {U(row),U(col),binary32(dr),binary32(dc),U(width)};
  horizon_grid(w);
  if (w[5] == UINT32_MAX) return gap;
  U h[4];
  for (U k = 0; k < 4; ++k) h[k] = read(w[6+3*k],w[7+3*k],w[8+3*k]);
  return lo(glide_peak(h[0],h[1],h[2],h[3]));
}
}  // namespace glideKernel
