#include "Approach.h"
#include <cstdio>
#include <initializer_list>

using namespace approach;
int main() {
  for (int angle : {2,3,4,5,6}) for (int h=0; h<=2000; h+=5) for (int raise : {0,1}) {
    const float m = PathCaution::marginFt(h,angle,raise ? 1.3f : 1.f,raise ? 50.f : 40.f);
    printf("margin %d %d %d %.9g\n",angle,h,raise,m);
  }
  for (unsigned origin : {0u,1u,123456u,0xfffffff0u})
    for (int mode=0; mode<=6; ++mode) {
      PathCaution watch;
      Procedure p;
      p.fieldFt=0;
      p.pathAngle=3;
      Guidance g;
      g.valid=g.onFinal=true;
      g.pathAltitudeFt=600;
      g.pathFpm=-500;
      for (int ms : {0,500,1000,1500,1999,2000,2001,2100,2500,3000,3100,3500,4000,5000,5500}) {
        g.thresholdNm=ms<1000 ? 2.f : mode==1 ? 1.5f : mode==2 ? 1.499f : 2.f;
        g.missed=mode==3 && ms>=1500 && ms<2500;
        int alt=ms==3100 ? 525 : ms==3500 ? 570 : 480;
        if (mode==4 && ms==0) alt=600;
        if (mode==5 && ms==1500) alt=149;
        int vs=mode==4 || mode==6 ? 0 : -500;
        bool on=watch.update(g,p,true,alt,vs,origin+ms);
        printf("frame %u %d %d %d %d %d %.3f %d %d\n",
               origin,mode,ms,alt,vs,g.missed,g.thresholdNm,on,watch.captured);
      }
    }
}
