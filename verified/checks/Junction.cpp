#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
int main() {
  // A northbound straight into an arc tangent at its entry.
  for (int sign : {-1,1}) for (int span : {30,60,90,120,150,180})
    for (int kt : {60,90,120,180}) for (int m : {10,50,100,150,250,500,1000}) {
      Flyer f;
      auto& p=f.procedure;
      p.count=2;
      Step& first=p.steps[0];
      first.x=first.y=first.course=0;
      Step& arc=p.steps[1];
      arc.kind=Arc;
      arc.pathTerm=RF;
      arc.cx=sign*2;
      arc.cy=0;
      arc.right=sign>0;
      arc.radius=2;
      arc.x=sign*2*(1-cos(span*M_PI/180));
      arc.y=2*sin(span*M_PI/180);
      f.start(-5./60,0);
      auto g=f.update(-m/60000.,0,1000,kt);
      printf("tangent %d %d %d %d %.9g %d %.9g\n",sign,span,kt,m,f.nextCourse(0),g.step,g.desiredTrack);
    }
  // A short leg between two right-angle turns.
  for (int kt : {60,90,120,180}) for (int length : {100,300,600,1200,2400})
    for (int m : {0,50,100,150,250,500,1000}) {
      Flyer f;
      auto& p=f.procedure;
      p.count=3;
      Step& a=p.steps[0];
      a.x=a.y=a.course=0;
      Step& b=p.steps[1];
      b.x=length/1000.f; b.y=0; b.course=90;
      b.lineFromPrevious=true;
      p.steps[2].kind=CourseOnly;
      p.steps[2].course=180;
      f.start(-5./60,0);
      auto g=f.update(-m/60000.,0,1000,kt);
      printf("short %d %d %d %d %.9g\n",kt,length,m,g.step,g.desiredTrack);
    }
}
