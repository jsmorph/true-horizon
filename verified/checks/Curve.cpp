#include "Approach.h"
#include <cmath>
#include <cstdio>
#include <initializer_list>

using namespace approach;

// An isolated final arc ending at the threshold, with the terminal
// tangent as the runway course. Test on the circle and 0.1 NM to either side.
int main() {
  for (int dir : {-1,1}) for (int end : {0,1,90,270,359})
    for (int span : {90,180,315}) for (int radius : {1,2,5})
      for (int progress = -2; progress <= span+15; ++progress) {
        double start = (end-dir*span)*M_PI/180;
        double finish = end*M_PI/180;
        Flyer f;
        Procedure& p = f.procedure;
        p.count = 2;
        p.finalFix = 0;
        p.missedPoint = 1;
        p.pathAngle = 3;
        p.thresholdCrossFt = 50;
        p.finalCourse = wrap360(end+dir*90);
        p.steps[0].x = radius*sin(start);
        p.steps[0].y = radius*cos(start);
        Step& s = p.steps[1];
        s.cx = s.cy = 0;
        s.kind = Arc;
        s.radius = radius;
        s.x = p.tx = radius*sin(finish);
        s.y = p.ty = radius*cos(finish);
        s.right = dir == 1;
        f.start(p.steps[0].y/60,p.steps[0].x/60,1);
        const double angle = start+dir*progress*M_PI/180;
        for (int delta : {-1,0,1}) {
          const double r = radius+delta*.1;
          auto g = f.update(r*cos(angle)/60,r*sin(angle)/60,500,90);
          printf("%d %d %d %d %d %d %.9g %.9g %.9g %.9g %.9g\n",
            dir,end,span,progress,radius,delta,g.desiredTrack,g.crossTrackNm,
            g.toGoNm,g.thresholdNm,g.pathAltitudeFt);
        }
      }
}
