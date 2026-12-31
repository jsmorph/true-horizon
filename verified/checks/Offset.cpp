#include "Arduino.h"
#include "HeadingFusion.h"
#include <cstdio>
#include <initializer_list>
uint32_t hostMillis = 0;

int main() {
  for (int p : {4,16,64}) for (int r : {1,4,16,64})
    for (int c : {0,50000,250000}) for (int learn : {0,1})
      for (int angle : {-91,-30,-12,-2,0,2,12,30,91}) {
        compass::Offset o{};
        o.place(0,p);
        o.Pcross = c/1e6f;
        o.Prate = .0225f;
        bool ok = o.update(angle,r,100,.1f,learn != 0);
        printf("obs %d %d %d %d %d %d %.10g %.10g %.10g %.10g %.10g\n",
               p,r,c,learn,angle,ok,o.theta,o.rate,o.P,o.Pcross,o.Prate);
      }
  compass::Offset a{};
  a.place(0,8100);
  a.update(0,.0001f,200,.1f);
  printf("limit %.10g\n",a.P);
  // Repeated predict/update sequences, crossing 360 degrees.
  for (int ms : {20,100,250}) {
    compass::Offset f{};
    f.place(359,16);
    for (int i=0; i<120; ++i) {
      f.predict(.001f,ms/1000.f);
      int z = (i/20)%2 ? 1 : 359;
      f.update(z,4,100+i*ms,ms/1000.f,i%3 != 0);
      printf("track %d %d %d %.10g %.10g %.10g %.10g %.10g\n",
             ms,i,z,f.theta,f.rate,f.P,f.Pcross,f.Prate);
    }
  }
}
