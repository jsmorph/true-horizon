// Standalone target benchmark: no Arduino tasks, WAMR or hardware.
// Includes the exact stock/staged header, selected by the include path.
#include "Glide.h"
#include <stdint.h>

struct Fixture {
  float altitude, track, indicated, northWind, eastWind, speed, ratio, reserve;
  float bearing, north, east, field, step;
  uint32_t count;
  const float* heights;
  const uint32_t* codes;
  uint32_t* scratch;
  float margin, at, rate, start, groundSpeed;
  uint32_t reads, judged, limit;
};
#ifdef __riscv
static_assert(sizeof(Fixture)==100);
#endif
struct Ground {
  Fixture& p;
  uint32_t rows=0;
  bool known() const { return true; }
  float operator()(float, float) {
    return rows<p.count ? p.heights[rows++] : NAN;
  }
  uint32_t glideCode(float, float) {
    return rows<p.count ? p.codes[rows++] : 20000001;
  }
};
static glide::Ask ask(const Fixture& p) {
  glide::Ask a{};
  a.altitudeFt=p.altitude; a.trackDeg=p.track; a.indicatedKt=p.indicated;
  a.windNorthKt=p.northWind; a.windEastKt=p.eastWind; a.glideKt=p.speed;
  a.ratio=p.ratio; a.arriveFt=p.reserve;
  return a;
}
extern "C" __attribute__((used,noinline)) void bench_flight(Fixture* p) {
  auto a=ask(*p);
#if VGC
  auto q=a.path(p->bearing);
  p->rate=q.rate()?float(q.rate()):INFINITY;
  p->start=float(int32_t(q.start())-6553600)/100;
  p->groundSpeed=q.speed()/10.f;
#else
  p->rate=a.lossPerNm(p->bearing);
  p->start=a.startFt(p->bearing);
  p->groundSpeed=a.groundKt(p->bearing);
#endif
}
extern "C" __attribute__((used,noinline)) void bench_arrival(Fixture* p) {
  auto a=ask(*p);
  auto q=glide::spareTo<Ground>(a,nullptr,p->north,p->east,p->field,p->step);
  p->margin=q.ft;p->at=q.atNm;p->judged=q.ft!=-99999;p->limit=q.ground;
}
extern "C" __attribute__((used,noinline)) void bench_field(Fixture* p) {
#if VGC
  glideKernel::samples=p->scratch; // allocator/scratch setup not measured
#endif
  auto a=ask(*p);Ground g{*p};
  auto q=glide::spareTo(a,&g,p->north,p->east,p->field,p->step);
  p->margin=q.ft;p->at=q.atNm;p->judged=q.ft!=-99999;p->limit=q.ground;p->reads=g.rows;
}
extern "C" __attribute__((used,noinline)) void bench_ray(Fixture* p) {
#if VGC
  glideKernel::samples=p->scratch;
#endif
  auto a=ask(*p);Ground g{*p};
  p->margin=glide::reachAlong(a,g,p->bearing,p->step);p->reads=g.rows;
}
// Startup is deliberately excluded, as are unrelated globals and allocator.
// libm may reference errno. This ordinary word supplies that process-local state.
#ifdef __riscv
static int errorWord;
extern "C" int* __errno(){return &errorWord;}
#endif

// Compare actual Chooser::update, not a reimplementation of its comparator.
// Synthetic airport data and published Result/Chooser storage are caller-owned.
// Target-specific layouts are read from the ELF before the measurement.
extern "C" __attribute__((used)) const uint32_t bench_layout[] = {
  sizeof(glide::Result), offsetof(glide::Result,fieldCount),offsetof(glide::Result,field),
  sizeof(glide::Field),offsetof(glide::Field,airport),offsetof(glide::Field,spare)+offsetof(glide::Spare,ft),
  sizeof(glide::Chooser),offsetof(glide::Chooser,airport),offsetof(glide::Chooser,rival),offsetof(glide::Chooser,rivalSince),
  sizeof(navdata::Airport),offsetof(navdata::Airport,flags),offsetof(navdata::Airport,runwayHundredsFt),
#if VGC
  offsetof(glide::Field,spare)+offsetof(glide::Spare,code),offsetof(glide::Field,surface),offsetof(glide::Field,length),
#else
  0,0,0,
#endif
};
extern "C" __attribute__((used,noinline)) int bench_choose(glide::Chooser* c,const glide::Result* r,
                                         uint32_t now,const navdata::Airport* airports) {
#if !VGC
  navdata::airports=airports;
#endif
  return c->update(*r,now);
}
