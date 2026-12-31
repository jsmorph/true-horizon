#include "FlightDirector.h"
#include <cstdio>
#include <initializer_list>

// One frame at a time, on the unchanged panel update path.
int main() {
  FdInputs x{};
  x.pitch = x.bank = 0;
  x.leg = true;
  for (int heading : {0,1,90,135,179,180,181,240,359})
    for (int track : {0,1,90,179,180,181,270,359})
      for (int cross : {-100,-75,-50,-1,0,1,50,75,100})
        for (int old : {-19,-3,-2,0,2,3,19}) {
          FlightDirector a{};
          a.lateral = FlightDirector::Nav;
          a.bankTarget = old;
          x.track = track;
          x.desiredTrack = heading;
          x.crossTrackNm = cross/100.f;
          a.update(x,.5f,1000);
          std::printf("nav %d %d %d %d %.8g\n",heading,track,cross,old,a.bankTarget);
        }
  x.leg = false;
  x.iasKt = 95;
  for (auto mode : {FlightDirector::VerticalSpeed,FlightDirector::LevelChange})
    for (int distance : {-600,-101,-100,-41,-40,-20,0,20,40,41,100,101,600})
      for (int rate : {100,500,1000,2000})
        for (int height : {-201,-100,0,100,201})
          for (int flown : {-1200,0,1200}) {
            FlightDirector a{};
            a.vertical = mode;
            a.aimedAltitude = a.selectedAltitude = 3000;
            a.selectedRate = rate;
            a.holdRate = rate > 500 ? rate : 500;
            x.altitudeFt = 3000-distance;
            x.vsFpm = flown;
            x.holdAboveFt = height;
            a.update(x,.2f,1000);
            std::printf("vs %d %d %d %d %d %d %.8g\n",mode,distance,rate,height,flown,a.vertical,a.rateTarget);
          }
  x.altitudeFt = 3000;
  for (int below : {-500,-151,-150,-1,0,1,150,151,500})
    for (int rate : {-3000,-2000,-500,0,500,1000}) {
      FlightDirector a{};
      a.vertical = FlightDirector::Glidepath;
      x.pathFt = 3000 + below;
      x.pathFpm = rate;
      a.update(x,.2f,1000);
      std::printf("path %d %d %.8g\n",below,rate,a.rateTarget);
    }
}
