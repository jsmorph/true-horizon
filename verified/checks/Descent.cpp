#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;

int main() {
  // A straight final to the threshold with and without an explicit
  // course. Both have the same line anchored to the previous fix.
  for (int coded : {0,1}) for (int x : {-3,-2,-1,0,1,2,3})
    for (int distance : {1,2,4,6}) {
      Flyer f;
      auto& p=f.procedure;
      p.count=2;
      p.finalFix=0;
      p.missedPoint=1;
      p.tx=p.ty=p.finalCourse=0;
      p.thresholdCrossFt=50;
      p.pathAngle=3;
      p.steps[0].x=0;
      p.steps[0].y=-7;
      auto& a=p.steps[1];
      a.x=a.y=0;
      a.roles=MissedPoint;
      a.lineFromPrevious=true;
      a.pathTerm=TF;
      if (coded) a.course=0;
      f.start(-7./60,0,1);
      auto g=f.update(-distance/60.,x/60.,1000,90);
      printf("wide %d %d %d %.9g %.9g %.9g\n",coded,x,distance,g.toGoNm,g.thresholdNm,g.pathAltitudeFt);
    }
  // First straight, 90 degree turn about (2,-4), straight to the
  // missed point. The threshold can be offset from that point.
  for (int lead : {-1,0,2,8}) for (int east : {0,1})
    for (int mm : {-1000,-1,0,1,1000}) for (int slope : {2,3,5}) for (int kt : {0,40,90,140}) {
      Flyer f;
      Procedure& p=f.procedure;
      p.count=4;
      p.finalFix=0;
      p.missedPoint=3;
      p.tx=2+east;
      p.ty=mm/1000.f;
      p.finalCourse=0;
      p.thresholdCrossFt=50;
      p.pathAngle=slope;
      p.steps[1].x=p.steps[1].course=0;
      p.steps[1].y=-4;
      auto& arc=p.steps[2];
      arc.kind=Arc;
      arc.right=true;
      arc.cx=2;
      arc.cy=-4;
      arc.x=2;
      arc.y=-2;
      arc.radius=2;
      p.steps[3].x=2;
      p.steps[3].y=0;
      f.step=1;
      Guidance g;
      f.vertical(g,3,-4-lead,1000,kt);
      printf("bend %d %d %d %d %d %.9g %.9g %.9g\n",lead,east,mm,slope,kt,
             g.thresholdNm,g.pathAltitudeFt,g.pathFpm);
    }
  for (int decision : {0,1}) for (int dh : {-100,-1,0,1,19,20,21,100}) {
    Flyer f;
    f.procedure.count=2;
    f.procedure.finalFix=0;
    f.procedure.missedPoint=1;
    f.step=1;
    f.minimums.altitudeFt=500;
    f.minimums.decision=decision;
    Guidance g;
    f.vertical(g,0,0,500+dh,90);
    printf("limit %d %d %d\n",decision,dh,g.belowMinimums);
  }
}
