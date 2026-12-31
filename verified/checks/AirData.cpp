#include "Arduino.h"
#include "HeadingFusion.h"
#include <cstdio>
#include <initializer_list>

uint32_t hostMillis = 0;
int main() {
  for (int kt : {19,20,29,30,40,100,120,200})
    for (int tas : {0,39,40,80,120,160})
      for (int track : {0,30,90,180,210,270,359}) {
        compass::HeadingFusion f;
        compass::HeadingInputs in;
        in.onGround=false;
        in.airborne=in.fix=true;
        in.gyroYaw=in.variation=0;
        in.knots=kt;
        in.tasKt=tas ? tas : NAN;
        in.trackSigma=1;
        in.track=track;
        for (int j : {1,2,3}) {
          in.now=in.fixAt=1000+200*j;
          in.epoch=j;
          f.update(in);
          printf("wind %d %d %d %d %d %.9g %.9g %.9g\n",kt,tas,track,j,
                 f.windActive,f.windN,f.windE,f.airKt);
        }
      }
  for (unsigned start : {0u,1u,1234u,0xfffffff0u}) {
    compass::HeadingFusion f;
    compass::HeadingInputs in;
    in.gyroYaw=0;
    in.compass=75;
    in.compassSigma=2;
    in.now=start;
    f.update(in);
    printf("show %u %d %g %.9g\n",start,f.source,f.degrees,f.compassRef.P);
  }

  for (int c : {-1,1,4,196,225,256}) for (int g : {-1,1,4,196,225,256})
    for (unsigned ca : {0u,59999u,60000u,75000u})
      for (unsigned ga : {0u,59999u,60000u,75000u}) {
        compass::HeadingFusion f;
        compass::HeadingInputs in;
        in.now=100000;
        in.gyroYaw=0;
        if (c>=0) {
          f.compassRef.place(359,c);
          f.compassRef.updatedAt=in.now-ca;
        }
        if (g>=0) {
          f.gpsRef.place(1,g);
          f.gpsRef.updatedAt=in.now-ga;
        }
        f.update(in);
        printf("sources %d %d %u %u %d %.10g\n",c,g,ca,ga,f.source,f.degrees);
      }
}
