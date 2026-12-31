#include "Glide.h"
#include <cstdio>

namespace synthetic {
namespace navdata {
struct Airport { double latitude, longitude; unsigned runwayHundredsFt, flags; };
constexpr int airportCount = 32;
Airport airports[airportCount];
}
// Unmodified nearestAirports, with an artificial latitude-sorted table.
#include "../build/NearestFixture.h"
void nearest() {
  for (int j = 0; j < 32; ++j) {
    for (int i = 0; i < 32; ++i) {
      auto& p = navdata::airports[i];
      p = {40+(i-16)*.01, -75+(i*17+j)%7*.04, unsigned(13+(i+j)%9),unsigned((i+j)%16)};
      printf("site %d %u %u %.9g\n",i,p.flags,p.runwayHundredsFt,
             roughNm(40,-75,p.latitude,p.longitude));
    }
    NearAirport out[12];
    unsigned size = nearestAirports(40,-75,out,12,15,true);
    printf("nearest");
    for (unsigned i = 0; i < size; ++i) printf(" %u",out[i].index);
    puts("");
  }
  // Eleven closer fields. The last place depends on the distance model.
  for (int i = 0; i < 32; ++i) {
    auto& p = navdata::airports[i];
    p = {i == 0 ? 89.65 : 89.9, i == 1 ? 180. : 0., unsigned(i<13 ? 20 : 0),0};
  }
  NearAirport out[12];
  unsigned size = nearestAirports(89.9,0,out,12,15,true);
  printf("polar %u %u %.9g %.9g\n",size,out[11].index,
         directLeg(89.9,0,89.65,0).nauticalMiles,directLeg(89.9,0,89.9,180).nauticalMiles);
}
}

struct Ground {
  int mode;
  float start(double,double,float x) { return x; }
  bool known() { return true; }
  bool partial() { return mode == 2; }
  float operator()(float north,float) {
    float d = north / glide::metresPerNm;
    if (mode == 1 && fabsf(d-2) < .01f) return 3500;
    if (mode == 2 && fabsf(d-2) < .01f) return NAN;
    if (mode == 3 && fabsf(d-2) < .01f) return 1800;
    return 0;
  }
};

int main() {
  using namespace glide;
  Ask a;
  a.ratio = feetPerNm/600;
  for (int step : {50,100,125,250}) for (int h : {2500,2800,4000,4600,6400})
    for (int mode = 0; mode < 4; ++mode) {
      Ground g{mode};
      a.altitudeFt = h;
      float reach = reachAlong(a,g,0,step/1000.f);
      auto spare = spareTo(a,&g,5*metresPerNm,0,0,step/1000.f);
      printf("ray %d %d %d %.9g %.9g %.9g %.9g\n",step,h,mode,a.lossPerNm(0),reach,spare.ft,spare.atNm);
    }
  // Complete a radial sweep with preset raw reaches to isolate its final smoothing.
  Ground g{0};
  Sweep sweep{};
  sweep.running = true;
  sweep.next = radials;
  for (int i = 0; i < radials; ++i) sweep.raw[i] = ((i*23)%80)*.25f;
  sweep.step(a,g,0);
  for (int i = 0; i < radials; ++i)
    printf("edge %d %g %g\n",i,sweep.raw[i],sweep.out.reachNm[i]);
  synthetic::nearest();
}
