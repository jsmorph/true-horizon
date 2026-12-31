#include "Approach.h"
#include <initializer_list>
#include <cstdio>

using namespace approach;

int main() {
  for (unsigned n = 1; n < maxSteps; ++n) {
    Flyer f;
    f.procedure.count = n+1;
    for (unsigned i=0; i<n; ++i) {
      Step& s = f.procedure.steps[i];
      s.kind = CourseToAltitude;
      s.altitude1 = 1000+i;
      s.course = i*3;
    }
    Step& last = f.procedure.steps[n];
    last.kind = CourseOnly;
    last.altitude1 = 2500;
    last.course = 270;
    f.start(0,0);
    Guidance g = f.update(0,0,2000,90);
    std::printf("chain %u %u %u %.0f %.0f\n",n,f.step,g.step,g.desiredTrack,g.targetAltitudeFt);
  }
  for (bool coded : {false,true}) for (int low : {400,500,600}) {
    Flyer f;
    f.procedure.count = coded ? 2 : 1;
    f.procedure.missedFirst = coded ? 1 : -1;
    f.procedure.missedPoint = 0;
    Step& s = f.procedure.steps[0];
    s.x = s.y = s.course = 0;
    s.roles = MissedPoint;
    f.procedure.steps[1].kind = CourseOnly;
    f.procedure.steps[1].course = 180;
    f.procedure.steps[1].missed = true;
    f.minimums.altitudeFt = 500;
    f.start(-.1,0);
    for (int dh : {0,1,100,149,150,151}) {
      Guidance g = f.update(.01,0,low+dh,90);
      std::printf("miss %d %d %d %d %d %d\n",coded,low,dh,f.missed,g.missed,g.pastMissedPoint);
    }
  }
  // All coordinates are synthetic in the procedure's local plane.
  for (int type : {0,1,2,3,4}) for (int delta : {-3000,-2500,-1000,-201,-200,-1,0,1,199,200,201,2500,3000})
    for (bool option : {false,true}) {
      Flyer f;
      f.procedure.count = 2;
      auto& s = f.procedure.steps[0];
      auto& t = f.procedure.steps[1];
      s.kind = StepKind(type);
      s.course = 0;
      s.x = s.y = 0;
      t.kind = CourseOnly;
      t.course = 0;
      t.x = t.y = 0;
      double east = 0, north = -delta/1000.;
      if (type == ToFix) s.roles = option ? FlyOver : 0;
      if (type == CourseToAltitude && option) s.altitude1 = 1000;
      if (type == Intercept) {
        s.course = option ? 10 : 20;
        east = delta/1000.;
      }
      if (type == Arc) {
        s.cx = s.cy = 0;
        s.radius = 1;
        s.right = option;
        s.y = 1;
        t.course = option ? 90 : 270;
        // A quarter turn to go, at the end, or just beyond.
        north = delta > 0 ? 0 : 1;
        east = (option ? -1 : 1) * (delta > 0 ? 1 : delta == 0 ? 0 : -.1);
      }
      f.start(type == CourseToAltitude ? 0 : -.1,0);
      Guidance g = f.update(north/60,east/60,950+delta,60);
      std::printf("leg %d %d %d %d\n",type,option,delta,g.step);
    }

  for (int term : {int(HA),int(HF),int(HM),int(PT)})
    for (int phase : {0,1,2}) for (int h : {899,900,901}) for (bool missed : {false,true}) {
      Flyer f;
      f.procedure.count = 2;
      Step& s = f.procedure.steps[0];
      s.kind = Hold;
      s.pathTerm = term;
      s.altitude1 = 1000;
      s.x = s.y = s.course = 0;
      s.holdLegNm = 1;
      s.missed = missed;
      f.procedure.steps[1].kind = CourseOnly;
      f.start(-.1,0);
      f.holdPhase = phase;
      auto g = f.update(phase == 1 ? -.03 : .001,0,h,60);
      int rule = term == HA ? 2 : (term == HM && missed) ? 0 : 1;
      std::printf("hold %d %d %d %d %d %d\n",phase,rule,h,g.step,f.holdPhase,f.holdLaps);
    }

  // Supply the same active floor, minimum and remaining constraints to
  // vertical guidance on the initial, final and missed segments.
  for (int mode : {0,1,2}) for (int a : {0,350,950}) for (int m : {0,500,1200})
    for (int b : {0,700,2000}) {
      Flyer f;
      f.procedure.count = 3;
      f.step = 1;
      f.lastTarget = 1800;
      f.missed = mode == 2;
      if (mode == 1) {
        f.procedure.finalFix = 0;
        f.procedure.missedPoint = 2;
      }
      if (a) f.procedure.steps[1].altitude1 = a;
      if (b) f.procedure.steps[2].altitude1 = b;
      if (m) f.minimums.altitudeFt = m;
      Guidance g{};
      f.vertical(g,0,0,1300,90);
      printf("goal %d %d %d %d %g\n",mode,a,m,b,isfinite(g.targetAltitudeFt) ? g.targetAltitudeFt : 0);
    }
}
