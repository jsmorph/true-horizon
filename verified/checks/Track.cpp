#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
int main() {
  for (int angle = 0; angle < 360; angle+=5)
    for (int x : {-25,-5,-1,0,1,5,25}) for (int y : {-25,-5,-1,0,1,5,25}) {
      Guidance g{};
      Flyer::line(g,x,y,0,0,angle,0,0);
      printf("line %d %d %d %.10g %.10g\n",angle,x,y,g.crossTrackNm,g.toGoNm);
    }
  for (int i = -8; i <= 8; ++i) for (int j = -8; j <= 8; ++j) {
    if (!i && !j) continue;
    Procedure p;
    p.count=2;
    p.missedPoint=1;
    p.steps[0].x = p.steps[0].y = 0;
    p.steps[1].x = i;
    p.steps[1].y = j;
    float angle = bearingOf(i,j);
    for (int k : {0,1,2,3}) {
      double lat = j*k/120., lon = i*k/120.;
      float x,y;
      p.toPlane(lat,lon,x,y);
      printf("join %d %d %d %.10g %.10g %u\n",i,j,k,x,y,joinStep(p,0,lat,lon,angle));
    }
  }
  // Due south to a fly-over fix. Exact northing is zero here.
  for (int x : {-1,1}) {
    Flyer f;
    f.procedure.count=2;
    auto& a=f.procedure.steps[0];
    a.x = a.y = 0;
    a.course=180;
    a.roles=FlyOver;
    f.procedure.steps[1].kind = CourseOnly;
    f.procedure.steps[1].course = 90;
    f.start(.1,0);
    auto g=f.update(0,x/60.,1000,90);
    printf("south %d %d\n",x,g.step);
  }
}
