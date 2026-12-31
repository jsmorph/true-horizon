#include "Approach.h"
#include <cstdio>
#include <initializer_list>
using namespace approach;
int main() {
  for (int kt : {0,30,59,60,61,90,120,160,250}) {
    for (int delta=-180;delta<=180;++delta)
      printf("lead %d %d %.10g\n",kt,delta,Flyer::lead(kt,delta));
    // Enter a hold at the fix, without moving between observations.
    Flyer f;
    f.procedure.count=1;
    Step& s=f.procedure.steps[0];
    s.kind=Hold;
    s.pathTerm=HM;
    s.x=s.y=s.course=0;
    s.holdMinutes=1;
    f.start(0,0);
    for (int frame : {0,1}) {
      auto g=f.update(0,0,2000,kt);
      printf("start %d %d %d %d %.9g\n",kt,frame,f.holdPhase,g.holding,g.desiredTrack);
    }
    for (int right : {0,1}) for (int course=0;course<360;course+=15)
      for (int t : {500,1000,1500}) for (int fixed : {0,1})
        for (int i : {-1,0,1}) {
          Flyer f;
          auto& p=f.procedure;
          p.count=1;
          Step& s=p.steps[0];
          s.kind=Hold;
          s.pathTerm=HM;
          s.course=course;
          s.right=right;
          s.x=s.y=0;
          s.holdMinutes=t/1000.f;
          if (fixed) s.holdLegNm=3;
          f.start(0,0);
          auto g=f.update(1./60,i/60.,2000,kt);
          printf("out %d %d %d %d %d %d %.9g %.9g %.9g %d %d\n",
                 kt,right,course,t,fixed,i,g.desiredTrack,g.crossTrackNm,g.toGoNm,
                 f.holdPhase,g.holding);
        }
  }
}
