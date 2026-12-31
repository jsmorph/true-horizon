#include "Arduino.h"
#include "HeadingFusion.h"
#include "ImuProcessing.h"
#include <cstdio>

uint32_t hostMillis = 0;

int main() {
  for (unsigned origin : {0u,1u,123456u}) {
    compass::HeadingFusion f{};
    compass::HeadingInputs x{};
    x.gyroYaw = 0;
    x.compass = 0;
    x.compassSigma = 2;
    // Twenty stable observations. Change the compass at the nominated
    // raw tick, then hold that same reading through the 8 s boundary.
    for (int i = -20; i <= 42; ++i) {
      x.now = origin + i*200u;
      if (i == 0) x.compass = 120;
      f.update(x);
      if (i >= -1) std::printf("compass %u %d %.9g %.9g\n",origin,i,f.compassRef.theta,f.degrees);
    }
    for (int knots : {4,5,39,40}) for (int sigma : {15,16}) {
      compass::HeadingFusion g{};
      compass::HeadingInputs in{};
      in.gyroYaw = 0;
      in.knots = knots;
      in.track = 30;
      in.trackSigma = sigma;
      in.variation = 0;
      in.fix = true;
      for (unsigned t : {0u,200u,2800u,2999u,3000u,3001u,4000u}) {
        in.now = in.fixAt = origin+t;
        ++in.epoch;
        g.update(in);
        std::printf("taxi %u %d %d %u %d\n",origin,knots,sigma,t,int(isfinite(g.gpsHeading)));
      }
    }
    for (unsigned t : {0u,1u,1199u,1200u,1201u}) {
      CabinImu sample{};
      sample.gyroAt = origin;
      std::printf("gyro %u %u %d\n",origin,t,imuStreamLost(sample,origin+t,origin-4000u));
    }
  }

  ImuProcessor p{};
  float gyro[] = {1,2,3}, accel[] = {4,5,6};
  for (int i = 0; i <= 320; ++i) {
    if (i == 110) gyro[1] += 1;
    if (i == 215) accel[0] += 1;
    p.reported(gyro,accel);
    std::printf("repeat %d %d\n",i,p.repeating());
  }
}
