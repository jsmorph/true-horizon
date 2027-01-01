#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
int main() {
  for (int n=1;n<=64;++n) for (int missed : {0,1}) {
    Flyer f;
    auto& p=f.procedure;
    p.count=n; p.missedFirst=missed ? 0 : -1;
    for (int j=0;j<n;++j) {
      auto& a=p.steps[j];
      a.kind=j+1==n ? CourseOnly : (j%2 ? Intercept : CourseToAltitude);
      a.course=10+j;
      a.altitude1=500+j; a.missed=missed;
    }
    f.start(0,0);
    auto g=f.update(0,0,2000,90);
    printf("chain %d %d %d %d %.9g %.9g\n",n,missed,g.step,f.step,g.desiredTrack,g.targetAltitudeFt);
  }
  for (int coded : {0,1}) for (int manual : {0,1}) for (int high : {0,1}) {
    Flyer f;
    auto& p=f.procedure;
    p.count=coded ? 4 : 2;
    p.finalFix=0; p.missedPoint=1;
    p.steps[0].x=0; p.steps[0].y=-5;
    auto& a=p.steps[1];
    a.x=a.y=a.course=0; a.roles=MissedPoint; a.lineFromPrevious=true;
    f.minimums.altitudeFt=500;
    if (coded) {
      p.missedFirst=2;
      for (int j=2;j<4;j++) {
        auto& b=p.steps[j];
        b.kind=CourseToAltitude;
        b.course=j*30;
        b.altitude1=j==2?800:1200; b.missed=true;
      }
    }
    f.start(-1./60,0,1);
    int i=0;
    for (int alt : {450,high?601:500,599,600,750,1150,400}) {
      if (i==1 && manual) f.goAround(0,0);
      auto g=f.update(i/600.,0,alt,90);
      printf("map %d %d %d %d %d %d %d %d %d %d\n",coded,manual,high,i,alt,g.step,g.missed,
             g.pastMissedPoint,g.ended,f.missed);
      ++i;
    }
  }
  // A missed boundary without a usable MAP must not act as a go-around command.
  Flyer f;
  auto& p=f.procedure;
  p.count=2; p.missedFirst=1;
  p.steps[0].kind=CourseToAltitude; p.steps[0].altitude1=500; p.steps[0].course=0;
  p.steps[1].kind=CourseOnly; p.steps[1].missed=true; p.steps[1].course=180;
  f.start(0,0);
  auto g=f.update(0,0,1000,90);
  printf("boundary %d %d\n",g.step,g.missed);
}
