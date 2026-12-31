#include "Glide.h"
#include "Approach.h"
#include <cstdio>
#include <initializer_list>

int main() {
  for (int x=-45000; x<=45000; x+=1250) for (int y=-45000; y<=45000; y+=1250) {
    approach::Flyer f;
    f.procedure.count=1;
    auto& a=f.procedure.steps[0];
    a.x = a.y = 0;
    f.start(-.1,0);
    auto g=f.update(y/60000.,x/60000.,1000,90);
    printf("point %d %d %.10g\n",x,y,g.distanceToFix);
  }
  for (int tas : {60,80,100,120}) for (int cross=0;cross<=tas+1;cross++)
    for (int tail : {-25,0,25}) {
      glide::Ask a;
      a.glideKt = tas;
      a.ratio = 10;
      a.windNorthKt = tail;
      a.windEastKt = cross;
      printf("wind %d %d %d %.10g %.10g\n",tas,cross,tail,
             a.groundFactor(0)*tas,a.lossPerNm(0));
    }
}
