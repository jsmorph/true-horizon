#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
int main() {
  // A right arc terminating at a role-marked fix, and a 90 degree exit.
  for (int role : {0,1,2}) for (int span : {90,315}) for (int offset : {-5,-1,0,1,5,20,80,90})
    for (int altitude : {500,601}) {
      Flyer f;
      Procedure& p=f.procedure;
      p.count=3;
      p.finalFix=0; p.missedPoint=1;
      p.steps[0].x=-2*sin(span*M_PI/180); p.steps[0].y=2*cos(span*M_PI/180);
      Step& a=p.steps[1];
      a.kind=Arc; a.pathTerm=RF; a.right=true; a.x=0; a.y=2;
      a.cx=a.cy=0; a.radius=2;
      a.roles=role==1 ? FlyOver : role==2 ? MissedPoint : 0;
      Step& b=p.steps[2];
      b.kind=CourseOnly; b.course=180;
      if (role==2) {b.missed=true; p.missedFirst=2;}
      f.minimums.altitudeFt=500;
      f.start(p.steps[0].y/60.,p.steps[0].x/60.,1);
      auto g=f.update(2*cos(offset*M_PI/180)/60.,-2*sin(offset*M_PI/180)/60.,altitude,120);
      printf("arc %d %d %d %d %u %d %d\n",role,span,offset,altitude,
             unsigned(g.step),g.missed,g.pastMissedPoint);
    }
  for (int kt : {90,120,180}) for (int angle : {10,15,30,45,60,90,110,120})
    for (int m : {100,190,210,250,300,350,400,450,500,650,800}) {
      Flyer f;
      auto& p=f.procedure;
      p.count=2;
      p.steps[0].kind=Intercept;
      p.steps[0].course=angle;
      auto& b=p.steps[1];
      b.course=0; b.x=0; b.y=5;
      f.start(0,-1./60);
      auto g=f.update(0,-m/60000.,1000,kt);
      printf("intercept %d %d %d %d\n",kt,angle,m,g.step);
    }
  for (int x : {2499,2500,2501}) for (int y : {-1,0,1}) {
    Flyer f;
    auto& p=f.procedure;
    p.count=2;
    p.steps[0].x=p.steps[0].y=p.steps[0].course=0;
    p.steps[1].kind=CourseOnly;
    p.steps[1].course=0;
    f.start(-1./60,0);
    auto g=f.update(y/60000.,x/60000.,1000,90);
    printf("abeam %d %d %d %.9g\n",x,y,g.step,g.desiredTrack);
  }
}
