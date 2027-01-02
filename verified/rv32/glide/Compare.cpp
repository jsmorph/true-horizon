// The unmodified and staged Glide.h share the same host dependencies.
// Every call to a staged leaf is recorded for independent RV32 replay.
#include "Backend.h"
#include "Glide.h"
#define glide staged
#include "StagedGlide.h"
namespace dwell {
inline uint32_t clock;
inline uint16_t choice;
inline staged::Event event;
inline staged::Panel* receiver;
void dispatch(staged::Panel& p, uint32_t now, uint16_t airport, staged::Event fallback) {
  receiver = &p;
  clock = now;
  choice = airport;
  event = fallback;
}
}
#include "Notify.h"
#undef glide
#include <cassert>
#include <cstdio>
#include <initializer_list>
#include "GeoCases.h"
#include <algorithm>
#include <thread>
#include <chrono>

namespace glideKernel {
using namespace chooserShadow;
Wasm wasm;

static Pair record(const char* name, std::initializer_list<U> args, U a, U b = 0) {
  std::printf("%s %u %u", name, a, b);
  for (U x : args) std::printf(" %u", x);
  std::puts("");
  return (Pair(b) << 32) | a;
}

Pair glide_project(U n, U e, U c, U s) {
  int64_t north = int32_t(n), east = int32_t(e);
  return record("project", {n,e,c,s}, north*int32_t(c)+east*int32_t(s), east*int32_t(c)-north*int32_t(s));
}
Pair glide_wind(U v, U c, U f, U h, U t, U r) {
  uint64_t forward[1], y[2];
  assert(wasm.call<Op::radial_windForward>({v,c}, forward));
  assert(wasm.call<Op::horizon_windRate>({v,c,f,h,t,r}, y));
  // windRate checks the lower bound alone. Compose with the reference root.
  bool ok = f == forward[0] && y[0];
  return record("wind", {v,c,f,h,t,r}, ok ? y[1] : 0, ok ? f+t-h : 0);
}
Pair glide_costs(U v, U w, U t, U r) {
  uint64_t y[3];
  assert(wasm.call<Op::horizon_costs>({v,w,t,r,0,0}, y));
  return record("costs", {v,w,t,r}, y[0], y[1]);
}
U glide_start(U a, U turn, U speed) {
  uint64_t y[2];
  assert(wasm.call<Op::horizon_glideBudget>({a,100*turn,100*speed,0,0,0}, y));
  return record("start", {a,turn,speed}, y[0] ? y[1] : 0-y[1]);
}
Pair glide_point(U a, U v, U d, U g, U r, U f, U k) {
  uint64_t y[2];
  assert(wasm.call<Op::range_glidePoint>({a,100*v,d,g,100*r,f,k}, y));
  assert(y[0] >= 800000000000ULL && y[0] % 100 == 0);
  return record("point", {a,v,d,g,r,f,k}, (y[0]-800000000000ULL)/100, y[1]);
}
Pair glide_limit(U m, U at, U n, U d) {
  return (Pair(n < m ? d : at) << 32) | std::min(m,n);
}
Pair glide_advance(U tag, U d, U prev) {
  uint64_t y[1];
  assert(wasm.call<Op::range_rayReach>({tag,d,prev}, y));
  // The Wasm primitive folds backwards. A forward walk keeps the prefix on stop.
  bool cont = tag == 1 || tag == 2;
  return (Pair(cont) << 32) | (cont ? y[0] : prev);
}
U glide_smooth(U l, U c, U r) {
  uint64_t y[1];
  assert(wasm.call<Op::range_smoothRay>({l,c,r}, y));
  return record("smooth", {l,c,r}, y[0]);
}
U glide_eligible(U id, U other, U current, U tight) {
  bool yes = current <= 2200000000 && tight && other >= zero && int64_t(other)-current >= 1000000;
  return record("eligible", {id,other,current,tight}, yes ? id : 65535);
}

#include "StageTests.h"
#include "TileTests.h"
U glide_nearest(U bits,U scale) {
  float x;
  memcpy(&x,&bits,4);
  assert(isfinite(x) && fabsf(x)<131072 && scale>0 && scale<=10000);
  return record("nearest",{bits,scale},U(int64_t(std::round(double(x)*scale))));
}
U glide_forward(U v,U c) {
  uint64_t y[1];
  assert(wasm.call<Op::radial_windForward>({v,c},y));
  assert(y[0] == (v<=c ? 0u : U(std::sqrt(double(v*v-c*c)))));
  return record("forward",{v,c},U(y[0]));
}
U glide_permit(U a,U rate) {
  return record("permit",{a,rate},a<=20000000 && rate>0 && rate<=50000);
}

void flightCases() {
  for (U sign : {0u,0x80000000u}) {
    for (U e=0;e<=143;++e)
      glide_nearest(sign|(e<<23)|0x7fffff,10000);
    for (float x : {0.f,0.5f,1.5f,150.f,300.f}) {
      for (float y : {std::nextafter(x,-INFINITY),x,std::nextafter(x,INFINITY)})
        glide_nearest(sign|binary32(y),1);
    }
  }
  for (U speed : {0u,1u,2u,50u,880u,2048u,3000u})
    for (U cross : {0u,speed/2,speed ? speed-1 : 0,speed,speed+1,10000u})
      glide_forward(speed,cross);
  for (U h : {0u,20000000u,20000001u,UINT32_MAX})
    for (U v : {0u,1u,50000u,50001u,UINT32_MAX}) glide_permit(h,v);
  for (float north : {-500.f,-100.f,0.f,25.f})
    for (float east : {0.f,12.5f,500.f})
      for (float altitude : {-65536.f,4123.375f,134464.f})
        for (float v : {1.f,88.5f,300.f}) {
          U words[15] = {binary32(north),binary32(east),binary32(1),binary32(0),
            binary32(v),binary32(9.7f),binary32(altitude),binary32(500.5f),binary32(90.5f),
            binary32(fminf(v,70.75f)),U(v<=70.75f)};
          horizon_flight(words);
          std::printf("flight");
          for (U x : words) std::printf(" %u",x);
          std::puts("");
          if (v<=fabsf(east) || v+north<=0 || altitude==-65536)
            assert(!words[11] && !words[12] && !words[13] && !words[14]);
          if (words[13]) assert(words[12]<=20000000 && words[13]<=50000 && words[14]==501);
        }
}
#include "DecisionTests.h"
#include "TripCases.h"
#include "TransferTests.h"

struct Terrain {
  float at = 0, top = 0;
  int closed = 0;
  bool known() const { return true; }
  float start(double, double, float d) { return d; }
  float operator()(float north, float) const {
    return fabsf(north/1852-at) < .015f ? top : 0;
  }
  bool partial() { ++closed; return false; }
};

template<class Sweep, class Ask>
int closeCount() {
  Sweep s{};
  staged::Result out;
  s.running = true;
  if constexpr (std::is_same_v<Sweep,staged::Sweep>) out.partial = true;
  else s.out.partial = true;
  s.stepNm = .1f;
  s.job.altitudeFt = 2000;
  Terrain t;
  if constexpr (std::is_same_v<Sweep,staged::Sweep>) {
    s.step(Ask{},t,1,out);
    assert(out.partial);
  } else {
    s.step(Ask{},t,1);
    assert(s.out.partial);
  }
  return t.closed;
}

template<class Ask>
Ask example() {
  Ask a;
  a.altitudeFt = 4000;
  a.ratio = glide::feetPerNm / 600;
  a.arriveFt = 1000;
  return a;
}

// One binary32 elevation tick above 256 ft. Even with every other term
// held exact the stock subtraction rounds a negative spare to zero.
void elevationBoundary() {
  auto stock = example<glide::Ask>();
  auto test = example<staged::Ask>();
  stock.altitudeFt = test.altitudeFt = 4256;
  Terrain flat;
  const float elevation = std::nextafter(256.f,257.f);
  const double exact = 4256.-5.*600.-double(elevation)-1000.;
  assert(exact == -1./32768. && stock.startFt(0) == 4256 && stock.lossPerNm(0) == 600);
  const auto old = glide::spareTo(stock,&flat,5*1852,0,elevation,1);
  const auto revised = staged::spareTo(test,&flat,5*1852,0,elevation,1);
  assert(old.ft == 0 && revised.ft == -.01f && revised.code == zero-20);
  auto route = test.path(0);
  std::printf("flight");
  for (U j=0;j<15;++j) std::printf(" %u",route.words[j]);
  std::puts("");
  U* f = route.prepare(1000,4750);
  f[5] = 5000;
  f[6] = grid(elevation,true);
  U terrain[4] = {6553600,6553600,6553600,6553600};
  horizon_field(f,terrain);
  assert(f[6] == 6579201 && f[7] == revised.code && f[8] == 0);
  std::printf("field");
  for (U j=0;j<9;++j) std::printf(" %u",f[j]);
  for (U x : terrain) std::printf(" %u",x);
  std::puts("");
  std::fprintf(stderr,"Elevation tie: exact %.12f ft, stock %.6f ft, staged %.6f ft\n",
               exact,old.ft,revised.ft);
}

void scenarios() {
  auto old = example<glide::Ask>();
  auto a = example<staged::Ask>();
  auto path = a.path(0);
  assert(path.rate() == 600 && path.start() == grid(4000,false));
  Terrain flat, gap{2,NAN}, ridge{2,2600};
  float stock = glide::reachAlong(old,flat,0,.05f), now = staged::reachAlong(a,flat,0,.05f);
  assert(old.lossPerNm(0) == 600 && old.spareFt(0,5,0) == 0);
  assert(now == 5.f && stock < 5.f && stock > 4.94f);
  assert(staged::spareTo(a,&flat,5*1852,0,0,.05f).ft == 0);
  assert(staged::spareTo(a,&flat,5*1852,0,1,.05f).ft == -1);
  auto hill = staged::spareTo(a,&ridge,4*1852,0,0,.05f);
  assert(hill.ground && hill.atNm == 2 && hill.ft == -100);
  assert(staged::reachAlong(a,ridge,0,.05f) == 1.95f);
  float oldGap = glide::reachAlong(old,gap,0,.05f);
  float newGap = staged::reachAlong(a,gap,0,.05f);
  auto oldField = glide::spareTo(old,&gap,4*1852,0,0,.05f);
  auto newField = staged::spareTo(a,&gap,4*1852,0,0,.05f);
  assert(oldGap > 4 && newGap == 1.95f && oldField.ft >= 599 && newField.ft == -99999);
  assert((closeCount<glide::Sweep,glide::Ask>() == 0));
  assert((closeCount<staged::Sweep,staged::Ask>() == 1));
  staged::Result r;
  r.fieldCount = 1;
  r.field[0].airport = 0;
  r.field[0].spare = newField;
  assert(staged::Chooser{}.update(r, 0) == -1);
  // Pass the original route margins all the way through an alternate election.
  auto current = staged::spareTo(a,&flat,5*1852,0,0,.05f);
  auto other = staged::spareTo(a,&flat,4*1852,0,0,.05f);
  assert(current.code == zero && other.code == zero+1200000 && newField.code == 0);
  r.fieldCount = 3;
  r.field[1].airport = 1;
  r.field[1].spare = current;
  r.field[2].airport = 2;
  r.field[2].spare = other;
  staged::Chooser alternate;
  TestWatch judged;
  uint16_t selected = staged::noAirport;
  assert(alternate.update(r,100,1) == 2);
  assert(judged.update(current.ft,60,2,other.ft,100,selected,current.code,other.code) == staged::Quiet);
  assert(selected == 2);
  r.field[2].spare = newField;
  assert(alternate.update(r,200,1) == -1);
  std::fprintf(stderr, "Stock/staged at equality %.7f/%.7f NM, gap %.7f/%.7f NM, "
      "field %.2f/unknown ft, cleanup 0/1\n", stock,now,oldGap,newGap,oldField.ft);
  a.windNorthKt = -20;
  assert(a.path(0).rate() > path.rate());
  a.windNorthKt = 20;
  assert(a.path(0).rate() < path.rate());
  a.windEastKt = 200;
  assert(!a.path(0).rate() && !staged::reachAlong(a,flat,0,.05f));
  a.windEastKt = a.windNorthKt = 0;
  a.trackDeg = 180;
  a.indicatedKt = 50;
  assert(a.path(0).start() < path.start());
  a.ratio = NAN;
  assert(!a.path(0).rate());
  TestWatch watch;
  uint16_t candidate = 0;
  watch.update(100,60,7,600,1000,candidate);
  assert(candidate == 7);
  watch.update(100,60,7,599.99f,2000,candidate);
  assert(candidate == staged::noAirport);
  assert(hi(path.sample(80001,0,true)) == 3);
}

void boundaries() {
  U rows[] = {6553600,6553600,20000001,6553600};
  for (U n : {0,1,2,3,4}) {
    glide_fieldScan(grid(1000,false),0,0,50,zero+3000000,0,n,rows);
    glide_rayScan(grid(1000,false),0,0,50,0,0,n,rows);
  }
  for (U end : {1,50,51,80000}) glide_plan(end,50,50000);
  uint64_t weak[2];
  assert(wasm.call<Op::horizon_windRate>({880,0,879,0,0,970},weak));
  assert(weak[0] && !glide_wind(880,0,879,0,0,970));
  // The cap on en-route reserve allows transit but cannot award full reach.
  assert(hi(glide_point(grid(300,false),0,2000,grid(0,true),1000,0,1)) == 1);
  assert(hi(glide_point(grid(300,false),0,2000,grid(0,true),1000,1,1)) == 0);
  glide_project(-5000,5000,-10000,10000);
  glide_project(5000,5000,10000,-10000);
  for (U v : {1,88,299,300}) for (U w : {0u,v-1,v})
    for (U r : {400,970,6000}) for (U t : {0,1,179,180}) {
      auto cost = glide_costs(v,w,t,r);
      glide_start(0,lo(cost),hi(cost));
      glide_start(20000000,lo(cost),hi(cost));
    }
  for (U v : {10,50,880,3000}) for (U c : {0u,v-1,v,v+1,10000u}) {
    U f = c < v ? U(sqrt(double(v*v-c*c))) : 0;
    for (U h : {0u,f/2,f,10000u}) for (U t : {0,10000})
      for (U r : {400,6000}) glide_wind(v,c,f,h,t,r);
    glide_wind(v,c,f+1,0,0,970);
    if (f) glide_wind(v,c,f-1,0,0,970);
  }
  for (U h : {48,49,50}) glide_wind(50,0,50,h,0,970);
  for (U d : {0,1,1999,2000,2001,80000}) for (U f : {0,1}) for (U k : {0,1}) {
    glide_point(0,9375,d,20000000,5000,f,k);
    glide_point(20000000,0,d,0,0,f,k);
    for (int diff : {-1,0,1}) {
      glide_point(6513600+diff,0,d,0,0,f,k);
      glide_point(6553600+30000+diff,0,d,6553600,1000,f,k);
      glide_point(6553600+100000+diff,0,d,6553600,1000,f,k);
    }
  }
  for (int delta : {-1,0,1}) {
    for (U tight : {0,1}) for (U id : {0,65534,65535}) {
      glide_eligible(id,zero+delta,zero-1000000,tight);
      glide_eligible(id,zero+1000000+delta,zero,tight);
    }
  }
  for (U a : {0,1,79999,80000}) for (U b : {0,1,79999,80000})
    for (U c : {0,1,79999,80000}) glide_smooth(a,b,c);
}
}  // namespace glideKernel

int main() {
  checkCoordinates();
  using namespace glideKernel;
  assert(wasm.begin());
  scenarios();
  sampleCases();
  packetCases();
  flightCases();
  decisionCases();
  electionCases();
  boundaries();
  elevationBoundary();
  portCases();
  threadedPublication();
  joinedCases();
  wasm.end();
}
