// Only synthetic relative positions and velocities, no geographic inputs.
#include "Traffic.h"
#include <cstdio>
#include <initializer_list>

static void test(int x, int y, int u, int v, int h, int z, bool low, bool known) {
  const traffic::Encounter e{x/100.f, y/100.f, float(u), float(v), known ? float(h) : NAN, float(z)};
  const float tau = traffic::threatSeconds(e, low ? traffic::lowLimits : traffic::highLimits);
  float miss = -1, time = -1;
  traffic::closest(e, miss, time);
  std::printf("%d %d %d %d %d %d %d %d %.9g %.9g %.9g\n",
              x,y,u,v,h,z,low,known, isfinite(tau) ? tau : -1, miss, time);
}

int main() {
  test(125,0,-120,0,0,0,false,true);
  test(100,0,-120,0,0,0,false,true);
  test(100,275,-264,-315,0,0,false,true);
  test(50,125,-700,-735,0,0,true,true);
  for (int x : {-150, -75, 0, 25, 50, 100, 150})
    for (int y : {-100, 0, 50, 125})
      for (int u : {-240, -120, 0, 3, 180})
        for (int v : {-150, 0, 4, 210})
          for (int h : {-801, -600, 0, 800, 1000})
            for (bool low : {false, true})
              for (bool known : {false, true})
                test(x,y,u,v,h,h < 0 ? 1900 : -3000,low,known);
}
