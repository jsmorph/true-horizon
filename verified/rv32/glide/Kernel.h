#pragma once
#include "Sample.h"
#include "Psram.h"
#include <math.h>

// Direct calls to leaf functions emitted by Lean. Under ILP32 a uint64_t
// return puts the low word in a0 and the high word in a1.
namespace glideKernel {
extern "C" {
U glide_priority(U,U,U,U,U);
Pair glide_bestScan(U,U,U,U,U,U,U,const U*);
Pair glide_settleChoice(U,U,U,U,U,U,U);
Pair glide_hold(U,U,U,U,U,U,U);
Pair glide_filterStep(U,U,U,U,U);
Pair glide_projection(U,U,U,U);
Pair glide_levels(U,U);
Pair glide_resolve(U,U);
Pair glide_thresholds(U,U);
Pair glide_alert(U,U,U);
U glide_plan(U, U, U);
Pair glide_rayScan(U, U, U, U, U, U, U, const U*);
Pair glide_fieldScan(U, U, U, U, U, U, U, const U*);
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
constexpr U zero = 2000000000u;
inline float feet(U margin) { return float(int64_t(margin) - zero) / 2000; }
inline bool height(float h) { return h >= -65536 && h <= 134464; }
inline U grid(float h, bool up) {
  Pair q = bounds(h,100,6553600);
  return up ? hi(q) : lo(q);
}
inline U spacing(float step) {
  return step > 0 && step <= 80 ? U(fmax(1.,lo(bounds(step,1000)))) : 0;
}
inline U smooth(float left, float centre, float right) {
  return glide_smooth(nearest(left,1000), nearest(centre,1000), nearest(right,1000));
}
inline U level(U code, float shown) {
  return code ? lo(glide_levels(code,0)) : lo(bounds(shown,16,1600000));
}
inline uint16_t qualify(uint16_t airport, float other, U code, U current, bool tight) {
  if (current > 3200000 || (!code && !(fabsf(other) <= 100000))) return 65535;
  U raw = code ? code : lo(bounds(other,2000,zero));
  return uint16_t(glide_eligible(airport,raw,hi(glide_levels(zero,current)),tight));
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
    Pair p = sample(hi(bounds(nm,1000)), ground, true);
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
  const U ratio = nearest(a.ratio,100);
  const U tas = nearest(v,10);
  const Pair components = glide_project(U(nearest(a.windNorthKt,10)), U(nearest(a.windEastKt,10)),
      U(nearest(cosf(bearing),10000)), U(nearest(sinf(bearing),10000)));
  const Pair resolved = glide_resolve(lo(components),hi(components));
  const U head = lo(resolved) >> 16, tail = lo(resolved) & 65535, cross = hi(resolved);
  // The core checks that this proposal is the floor of the square root.
  const U forward = cross < tas ? U(sqrt(double(tas*tas - cross*cross))) : 0;
  Pair w = glide_wind(tas, cross, forward, head, tail, ratio);
  if (!lo(w) || lo(w) > 50000) return {};
  const U speed = hi(bounds(v,1));
  Pair cost = glide_costs(speed, initial >= v ? speed : lo(bounds(initial,1)), hi(bounds(turn,1)), ratio);
  U start = glide_start(grid(a.altitudeFt, false), lo(cost), hi(cost));
  if (start > 20000000) return {};
  return {start, lo(w), hi(w), hi(bounds(a.arriveFt,1))};
}

// Only the terrain worker owns this buffer. A failed allocation leaves the
// sweep unjudged. The longest supported grid has 79,999 interior points.
inline U* samples = psram::makeArray<U>(80000);
template<class G>
auto readCode(G& g, float n, float e, int) -> decltype(g.glideCode(n,e)) { return g.glideCode(n,e); }
template<class G>
U readCode(G& g, float n, float e, long) {
  float h = g(n,e);
  return height(h) ? grid(h,true) : gap;
}
template<class Ground>
void acquire(Ground& ground, U n, U stride, float north, float east) {
  for (U i = 0; i < n; ++i) {
    float q = ((i+1)*stride)/1000.f;
    samples[i] = readCode(ground,q*north,q*east,0);
  }
}
template <class Ground>
float radial(const Path& p, Ground& ground, float north, float east, float step) {
  U stride = spacing(step);
  if (!stride || !p.rate || !samples) return 0;
  // Beyond the floor no point can extend a ray, even over the lowest terrain.
  U end = glide_horizonEnd(p.start,p.rate);
  U n = glide_plan(end,stride,p.rate);
  acquire(ground,n,stride,north,east);
  return lo(glide_rayScan(p.start,p.rate,p.reserve,stride,0,0,n,samples)) / 1000.f;
}

template <class Spare, class Ground>
Spare field(const Path& path, Ground* ground, float nm, float north, float east, float fieldFt, float step) {
  if (!(nm >= 0 && nm <= 80)) return {};
  U distance = hi(bounds(nm,1000));
  Pair arrival = path.sample(distance, fieldFt, true);
  if (hi(arrival) == 3) return {};
  U margin = lo(arrival), at = 0;
  if (ground && feet(margin) >= -1500) {
    U stride = spacing(step);
    if (!stride || !samples) return {};
    U n = glide_plan(distance > 250 ? distance-250 : 1,stride,path.rate);
    acquire(*ground,n,stride,north,east);
    Pair update = glide_fieldScan(path.start,path.rate,path.reserve,stride,margin,0,n,samples);
    margin = lo(update);
    at = hi(update);
    if (!margin) return {};
  }
  return {feet(margin), at / 1000.f, at != 0, margin};
}
}  // namespace glideKernel
