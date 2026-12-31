#include "Airspace.h"
#include "Approach.h"
#include "DirectTo.h"
#include <cstdio>
#include <initializer_list>

int main() {
  using namespace airspace;
  Record r{};
  r.south = r.west = -1000000;
  r.north = r.east = 1000000;
  r.rings = 1;
  Store s{};
  s.records = &r;
  s.count = 1;
  for (int n : {100, 2000, 2565, 4000, 50000}) {
    int32_t t[] = {3, -n-1,-n, n+2,n+1, 0,-2*n};
    s.geometry = t;
    printf("triangle %d %d\n", n, contains(s,r,0,0));
  }
  // One connected comb. The route follows longitude zero northward.
  for (int n = 1; n <= 10; ++n) {
    int32_t ring[81] = {};
    int i = 1;
    auto add = [&](int lat,int lon) { ring[i++] = lat; ring[i++] = lon; };
    add(10000,-10000);
    for (int j = 0; j < n; ++j) {
      int a = (2*j+1)*10000;
      if (j) add(a,-5000);
      add(a,10000);
      add(a+10000,10000);
      if (j+1 < n) add(a+10000,-5000);
    }
    add(2*n*10000,-10000);
    ring[0] = (i-1)/2;
    s.geometry = ring;
    Passage p{};
    passage(s,0,Path(0,0,0,15),p);
    printf("shape %d %d", n,p.count);
    for (int k = 1; k < i; ++k) printf(" %d", ring[k]);
    puts("");
    for (int lat = 5000; lat <= 20000*n+5000; lat += 10000)
      printf("query %d %d %d\n",lat,contains(s,r,lat,0),p.over(lat*0.00006f));
  }
  const double lat[] = {-90,-75,-12.34,0,12.34,75,90};
  const double lon[] = {-180,-179.9,-62,0,62,179.9,180};
  for (double a : lat) for (double b : lon)
    for (double c : lat) for (double d : lon)
      printf("leg %g %g %g %g %.17g\n",a,b,c,d,directLeg(a,b,c,d).nauticalMiles);
  for (double b : {-179.9,179.9}) {
    approach::Procedure p;
    p.longitude = b;
    float x,y;
    double a,d;
    p.toPlane(0,-b,x,y);
    p.toEarth(x,y,a,d);
    printf("seam %g %.12g\n",b,d);
  }
}
