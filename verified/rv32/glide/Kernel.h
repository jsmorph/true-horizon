#pragma once
#include <stdint.h>
#include <math.h>

// Direct calls to leaf functions emitted by Lean. Under ILP32 a uint64_t
// return puts the low word in a0 and the high word in a1.
namespace glideKernel {
using U = uint32_t;
using Pair = uint64_t;
extern "C" {
Pair glide_project(U, U, U, U);
Pair glide_wind(U, U, U, U, U, U);
Pair glide_costs(U, U, U, U);
U glide_start(U, U, U);
Pair glide_point(U, U, U, U, U, U, U);
Pair glide_limit(U, U, U, U);
Pair glide_advance(U, U, U);
U glide_smooth(U, U, U);
U glide_eligible(U, U, U, U);
}
inline U lo(Pair x) { return U(x); }
inline U hi(Pair x) { return U(x >> 32); }
constexpr U zero = 2000000000u;
inline float feet(U margin) { return float(int64_t(margin) - zero) / 2000; }
inline bool height(float h) { return h >= -65536 && h <= 134464; }
inline U grid(float h, bool up) {
  return U(6553600 + (up ? ceil(double(h)*100) : floor(double(h)*100)));
}
inline U spacing(float step) {
  return step > 0 && step <= 80 ? U(fmax(1., floor(double(step)*1000))) : 0;
}
inline U smooth(float left, float centre, float right) {
  return glide_smooth(lroundf(left*1000), lroundf(centre*1000), lroundf(right*1000));
}
inline uint16_t qualify(uint16_t airport, float other, float current, bool tight) {
  if (!(fabsf(other) <= 100000 && fabsf(current) <= 100000)) return 65535;
  return uint16_t(glide_eligible(airport, U(zero + floor(double(other)*2000)),
                                 U(zero + ceil(double(current)*2000)), tight));
}

struct Path {
  U start = 0, rate = 0, speed = 0, reserve = 0;
  Pair sample(U distance, float ground, bool field) const {
    bool known = height(ground);
    if (!rate || distance > 80000 || uint64_t(distance)*rate > 750000000) return Pair(3) << 32;
    return glide_point(start, rate, distance, known ? grid(ground, true) : 0, reserve, field, known);
  }
  float spare(float nm, float ground) const {
    if (!(nm >= 0 && nm <= 80)) return -99999;
    Pair p = sample(U(ceil(double(nm)*1000)), ground, true);
    return hi(p) == 3 ? -99999 : feet(lo(p));
  }
};

template <class Ask>
Path solve(const Ask& a, float bearing, float turn, float initial) {
  float v = a.tasKt();
  if (!(v >= 1 && v <= 300 && a.ratio >= 4 && a.ratio <= 60 &&
        a.arriveFt >= 0 && a.arriveFt <= 5000 && height(a.altitudeFt) &&
        isfinite(bearing) && turn >= 0 && turn <= 180 && initial >= 0 &&
        fabsf(a.windNorthKt) <= 500 && fabsf(a.windEastKt) <= 500)) return {};
  const U ratio = lroundf(a.ratio*100);
  const U tas = lroundf(v*10);
  const Pair components = glide_project(U(lroundf(a.windNorthKt*10)), U(lroundf(a.windEastKt*10)),
      U(lroundf(cosf(bearing)*10000)), U(lroundf(sinf(bearing)*10000)));
  const int32_t along = int32_t(lo(components)), lateral = int32_t(hi(components));
  const U head = along < 0 ? U(-along + 9999)/10000 : 0;
  const U tail = along > 0 ? U(along)/10000 : 0;
  const U cross = (U(lateral < 0 ? -lateral : lateral) + 9999)/10000;
  // The core checks that this proposal is the floor of the square root.
  const U forward = cross < tas ? U(sqrt(double(tas*tas - cross*cross))) : 0;
  Pair w = glide_wind(tas, cross, forward, head, tail, ratio);
  if (!lo(w) || lo(w) > 50000) return {};
  const U speed = U(ceilf(v));
  Pair cost = glide_costs(speed, initial >= v ? speed : U(floorf(initial)), U(ceilf(turn)), ratio);
  U start = glide_start(grid(a.altitudeFt, false), lo(cost), hi(cost));
  if (start > 20000000) return {};
  return {start, lo(w), hi(w), U(ceilf(a.arriveFt))};
}

template <class Ground>
float radial(const Path& p, Ground& ground, float north, float east, float step) {
  U stride = spacing(step), reach = 0;
  if (!stride || !p.rate) return 0;
  for (U d = stride; d < 80000; d += stride) {
    if (uint64_t(d)*p.rate > 750000000) break;
    float nm = d / 1000.f;
    Pair sample = p.sample(d, ground(nm*north, nm*east), false);
    Pair update = glide_advance(hi(sample), d, reach);
    reach = lo(update);
    if (!hi(update)) break;
  }
  return reach / 1000.f;
}

template <class Spare, class Ground>
Spare field(const Path& path, Ground* ground, float nm, float north, float east, float fieldFt, float step) {
  if (!(nm >= 0 && nm <= 80)) return {};
  U distance = U(ceil(double(nm)*1000));
  Pair arrival = path.sample(distance, fieldFt, true);
  if (hi(arrival) == 3) return {};
  U margin = lo(arrival), at = 0;
  if (ground && feet(margin) >= -1500) {
    U stride = spacing(step);
    if (!stride) return {};
    for (U d = stride; d + 250 < distance; d += stride) {
      float q = d/1000.f;
      Pair point = path.sample(d, (*ground)(q*north, q*east), false);
      if (hi(point) == 3) return {};
      Pair update = glide_limit(margin, at, lo(point), d);
      margin = lo(update);
      at = hi(update);
    }
  }
  return {feet(margin), at / 1000.f, at != 0};
}
}  // namespace glideKernel
