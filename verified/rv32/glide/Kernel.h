#pragma once
#include "Sample.h"
#include "Psram.h"
#include <math.h>
#include <stddef.h>

// Direct calls to leaf functions emitted by Lean. Under ILP32 a uint64_t
// return puts the low word in a0 and the high word in a1.
namespace glideKernel {
extern "C" {
U glide_priority(U,U,U,U,U);
Pair glide_bestScan(U,U,U,U,U,U,U,const U*);
Pair glide_settleChoice(U,U,U,U,U,U,U);
Pair glide_pace(U,U,U,U);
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
U glide_forward(U,U);
U glide_permit(U,U);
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
// The integer entry consumes binary32 bit patterns, with no host
// floating point between scaling, the wind triangle and energy costs.
extern "C" GLIDE_CALC void horizon_flight(U* w) {
  const U n = glide_nearest(w[0],10);
  const U e = glide_nearest(w[1],10);
  const U c = glide_nearest(w[2],10000);
  const U s = glide_nearest(w[3],10000);
  const Pair dot = glide_project(n,e,c,s);
  const Pair parts = glide_resolve(U(dot),U(dot >> 32));
  const U cross = U(parts >> 32);
  const U tas = glide_nearest(w[4],10);
  const U f = glide_forward(tas,cross);
  const U ratio = glide_nearest(w[5],100);
  const Pair wind = glide_wind(tas,cross,f,U(parts) >> 16,U(parts)&65535,ratio);
  const U speed = U(glide_quant(w[4],1,0) >> 32);
  const U slower = U(glide_quant(w[9],1,0));
  const U turn = U(glide_quant(w[8],1,0) >> 32);
  const Pair cost = glide_costs(speed,slower+(speed-slower)*w[10],turn,ratio);
  const U altitude = U(glide_quant(w[6],100,6553600));
  const U start = glide_start(altitude,U(cost),U(cost >> 32));
  const U reserve = U(glide_quant(w[7],1,0) >> 32);
  const U valid = glide_permit(start,U(wind));
  w[11] = U(wind >> 32)*valid;
  w[12] = start*valid;
  w[13] = U(wind)*valid;
  w[14] = reserve*valid;
}
extern "C" GLIDE_CALC void horizon_field(U* w, const U* data) {
  const Pair a = glide_point(w[0],w[1],w[5],w[6],w[2],1,1);
  const U n = glide_plan(w[4],w[3],w[1]);
  const Pair y = glide_fieldScan(w[0],w[1],w[2],w[3],U(a),0,n,data);
  w[7] = U(y);
  w[8] = U(y >> 32);
}

extern "C" GLIDE_CALC void horizon_ray(U* w, const U* data) {
  const U limit = glide_horizonEnd(w[0],w[1]);
  const U n = glide_plan(limit,w[3],w[1]);
  const Pair y = glide_rayScan(w[0],w[1],w[2],w[3],0,0,n,data);
  w[5] = U(y);
}
extern "C" GLIDE_CALC void horizon_rank(U* w) {
  const U value = U(glide_levels(w[0],0));
  w[4] = value;
  w[5] = glide_priority(value,w[1],w[2],w[3],1);
}

// These fields live in the same storage from chooser return to alert entry.
// The alert controller updates words 5..12 in place across observations.
struct Watch {
  U now = 0, margin = 0, airport = 65535, other = 0, seconds = 0;
  U at = 0, last = 0, smooth = 0, rate = 65536;
  U shortState = 0, shortSince = 0, shrinkState = 0, shrinkSince = 0;
  void begin() { *this = Watch(); }
};
struct Selection {
  U w[49] = {};
  Watch watch;
  U keys[12] = {};
};
static_assert(sizeof(Watch) == 13*sizeof(U) && sizeof(Selection) == 74*sizeof(U));

extern "C" GLIDE_CALC void horizon_choose(Selection& packet, const U* keys) {
  U* w = packet.w;
  const U winner = U(glide_bestScan(0,0,0,0,0,0,w[0],keys));
  const Pair vote = glide_settleChoice(winner,w[1],w[5+winner],w[5+w[1]],w[2],w[3],w[4]);
  const U selected = w[18+U(vote)];
  const U challenger = w[18+winner];
  const U use = U(glide_thresholds(w[5+U(vote)],1));
  packet.watch.now = w[4];
  packet.watch.airport = 65535+(selected-65535)*use;
  packet.watch.other = w[36+U(vote)]*use;
  w[31] = winner;
  w[32] = U(vote);
  w[33] = U(vote >> 32);
  w[34] = selected;
  w[35] = challenger;
}
#undef GLIDE_CALC

struct Path {
  // The flight controller writes the exact words read by the field and
  // radial controllers. Only the suffix is populated during acquisition.
  U words[21] = {};
  Path() = default;
  Path(const Path&) = delete;
  Path& operator=(const Path&) = delete;
  template<class Ask>
  Path(const Ask& a, float bearing, float turn, float initial, float v)
      : words{binary32(a.windNorthKt), binary32(a.windEastKt), binary32(cosf(bearing)),
        binary32(sinf(bearing)), binary32(v), binary32(a.ratio), binary32(a.altitudeFt),
        binary32(a.arriveFt), binary32(turn), binary32(fminf(initial,v)), U(initial >= v)} {
    horizon_flight(words);
  }
  U speed() const { return words[11]; }
  U start() const { return words[12]; }
  U rate() const { return words[13]; }
  U reserve() const { return words[14]; }
  U* prepare(U stride, U end) {
    words[15] = stride;
    words[16] = end;
    return words+12;
  }
  Pair sample(U distance, float ground, bool field) const {
    bool known = height(ground);
    if (!rate() || distance > 80000 || uint64_t(distance)*rate() > 750000000) return Pair(3) << 32;
    return glide_point(start(), rate(), distance, known ? grid(ground, true) : 0, reserve(), field, known);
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
  return Path(a,bearing,turn,initial,v);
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
float radial(Path&& p, Ground& ground, float north, float east, float step) {
  U stride = spacing(step);
  if (!stride || !p.rate() || !samples) return 0;
  // Beyond the floor no point can extend a ray, even over the lowest terrain.
  U end = glide_horizonEnd(p.start(),p.rate());
  U n = glide_plan(end,stride,p.rate());
  acquire(ground,n,stride,north,east);
  U* w = p.prepare(stride,end);
  horizon_ray(w,samples);
  return w[5] / 1000.f;
}

template <class Spare, class Ground>
Spare field(Path&& path, Ground* ground, float nm, float north, float east, float fieldFt, float step) {
  if (!(nm >= 0 && nm <= 80)) return {};
  U distance = hi(bounds(nm,1000));
  Pair arrival = path.sample(distance, fieldFt, true);
  if (hi(arrival) == 3) return {};
  U margin = lo(arrival), at = 0;
  if (ground && feet(margin) >= -1500) {
    U stride = spacing(step);
    if (!stride || !samples) return {};
    U end = distance > 250 ? distance-250 : 1;
    U n = glide_plan(end,stride,path.rate());
    acquire(*ground,n,stride,north,east);
    U* w = path.prepare(stride,end);
    w[5] = distance;
    w[6] = grid(fieldFt,true);
    horizon_field(w,samples);
    margin = w[7];
    at = w[8];
    if (!margin) return {};
  }
  return {feet(margin), at / 1000.f, at != 0, margin};
}
}  // namespace glideKernel
