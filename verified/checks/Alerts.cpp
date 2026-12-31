#include "PanelAlerts.h"
#include <cstdio>
#include <initializer_list>

static int key(const PanelAlerts& a) {
  return a.text ? (PanelAlerts::rankOf(a.text)/2+1)*10 : 0;
}

int main() {
  AlertInputs x{};
  x.airGround = AirGround::Airborne;
  // Fresh classification of both axes, including the inverted and
  // near-vertical regimes. All signed attitude inputs are whole degrees.
  for (int roll : {-180,-179,-160,-61,-60,-50,-46,-30,0,21,31,45,46,50,60,61,150,178,179,180})
    for (int pitch : {-90,-81,-80,-21,-20,-15,-11,-10,0,25,26,30,31,75,80,81,90}) {
      PanelAlerts a{};
      x.roll = roll;
      x.pitch = pitch;
      a.update(x,1000);
      std::printf("pose %d %d %d\n",roll,pitch,key(a));
    }
  for (int k : {0,1,2}) {
    PanelAlerts a{};
    for (unsigned dt : {0u,500u,1000u,1999u,2000u,2100u}) {
      x.roll = k == 0 ? 46 : 0;
      x.pitch = k == 1 ? 26 : k == 2 ? -11 : 0;
      if (dt == 500) x.pitch = NAN;
      a.update(x,1000+dt);
      std::printf("gap %d %u %d\n",k,dt,k == 0 ? a.bank : k == 1 ? a.high : a.low);
    }
  }
  x.pitch = 0;
  for (int start : {-1,1500,2000,2100}) {
    PanelAlerts a{};
    for (int t = 0; t <= 5000; t += 10) {
      x.roll = start >= 0 && t >= start && t < 2600 ? 50 : 0;
      x.stepFix = t < 3000 ? "TEST" : "";
      x.stepFloorFt = t < 3000 ? 1220.f : NAN;
      x.belowStepFt = t < 3000 ? 170.f : NAN;
      a.update(x,1000+t);
      std::printf("priority %d %d %d %d %d\n",start,t,a.belowStep,a.bank,key(a));
    }
  }
}
