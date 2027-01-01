#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
static Flyer setup() {
  Flyer f;
  auto& p=f.procedure;
  p.count=4;
  p.finalFix=1; p.missedPoint=2; p.missedFirst=3;
  p.steps[0].x=-5; p.steps[0].y=-7;
  p.steps[1].x=p.steps[1].y=p.steps[1].course=0;
  p.steps[1].roles=FinalFix;
  p.steps[2].x=0; p.steps[2].y=5; p.steps[2].roles=MissedPoint;
  p.steps[3].kind=CourseOnly; p.steps[3].course=180; p.steps[3].missed=true;
  f.start(-7./60,-5./60);
  return f;
}
int main() {
  for (int circuit : {0,1}) for (int x : {-6,-1,0,1,6})
    for (int y : {-5,-2,0,2,5,7}) for (int hdg : {0,60,180,300}) {
      auto f=setup();
      auto& p=f.procedure;
      p.circuitJoin=circuit;
      f.vectorsToFinal(y/60.,x/60.,hdg);
      auto& s=p.steps[f.step];
      printf("join %d %d %d %d %d %d %d %d %d %.9g %.9g\n",
        circuit,x,y,hdg,f.step,p.count,p.finalFix,p.missedPoint,p.missedFirst,s.x,s.y);
    }
  auto f=setup();
  for (int n=1;n<=65;n++) {
    f.vectorsToFinal(0,1./60,180);
    printf("again %d %d %d %d\n",n,f.procedure.count,f.procedure.finalFix,f.step);
  }
  auto g=setup();
  g.goAround(0,0);
  g.vectorsToFinal(-4./60,0,0);
  printf("return %d %d\n",g.step,g.missed);
}
