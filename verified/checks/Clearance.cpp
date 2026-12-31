#include "TerrainClearance.h"
#include <cstdio>
#include <initializer_list>
using namespace clearance;

int main() {
  for (int i = 0; i <= 1521; ++i) {
    const float nm = i/100.f, floor = prematureFloorFt(nm);
    std::printf("floor %d %.9g %.9g\n", i, isfinite(floor) ? floor : -1, arrivalCeilingFt(nm));
    for (int was : {0,1}) {
      const int base = int(arrivalCeilingFt(nm)) + 100*was;
      for (int ft : {base-1,base,base+1}) {
        const Place p{nm,float(ft),0};
        std::printf("arrival %d %d %d %d\n", i,ft,was,arriving(p,was));
      }
    }
  }
  for (auto p : {Cruise,Landing,Takeoff})
    for (bool down : {false,true}) {
      auto m = margins(p,down);
      for (int sink : {0,200,201,300,301,500,1000,1750,2500,4500,6000,10000}) {
        std::printf("height %d %d %d %.9g %.9g %.9g %.9g %.9g %.9g\n",
          p,down,sink,m.cautionM,m.warningM,m.imminentM+heldM,
          cautionHeightFt(m,-sink),warningHeightFt(m,-sink),prematureLossFt(sink));
      }
    }
  for (int climb : {-50,-10,0,10,50})
    for (int speed : {0,20,50,90,150})
      for (int t = 0; t <= 80; ++t)
        for (int lead : {2,4,6})
          std::printf("gain %d %d %d %d %.9g\n",climb,speed,t,lead,climbOutGain(climb,speed,t,lead));
}
