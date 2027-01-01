#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
int main() {
  for (int rule : {int(PT),int(HF),int(HM),int(HA)}) for (int missed : {0,1})
    for (int right : {0,1}) for (int kt : {90,120}) {
      Flyer f;
      auto& p=f.procedure;
      p.count=2; p.missedFirst=missed?0:-1;
      Step& a=p.steps[0]; Step& b=p.steps[1];
      a.kind=Hold; a.pathTerm=rule; a.right=right; a.missed=missed;
      a.x=a.y=a.course=0; a.holdLegNm=2; a.altitude1=1500;
      b.kind=CourseOnly; b.course=45; b.altitude1=800; b.missed=missed;
      f.start(0,0);
      int j=0;
      for (int m : {0,1000,2000,1000,0,1000,2000,1000,0}) {
        int h=j<5 ? 1300 : 1400;
        auto g=f.update(-m/60000.,0,h,kt);
        printf("hold %d %d %d %d %d %d %d %d %d %d %.9g %.9g\n",rule,missed,right,kt,j++,m,h,
          g.step,f.holdPhase,g.holding,g.desiredTrack,g.targetAltitudeFt);
      }
    }
  for (int n=1;n<=64;n++) for (int start=0;start<n;start++) {
    Flyer f;
    auto& p=f.procedure;
    p.count=n; p.missedFirst=0;
    for (int i=0;i<n;i++) {
      auto& s=p.steps[i];
      s.kind=CourseOnly; s.course=60; s.missed=true;
      if (i%4!=1) s.altitude1=500+(i*127)%1301;
    }
    f.start(0,0,start);
    auto g=f.update(0,0,1000,120);
    printf("floor %d %d %.9g\n",n,start,g.targetAltitudeFt);
  }
}
