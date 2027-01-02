// Independent host execution of the same source paths. The VGC branch
// calls the existing independent, bounded VGC-only RV32 test interpreter.
#include "Paths.cpp"
#if VGC
#include "VgcImage.h"
#endif
#include <iostream>
#include <string>
#include <vector>

int main() {
  std::string op;
  uint32_t u[13],g,ridgeAt,ridge;
  while(std::cin>>op){
    for(auto& v:u) if(!(std::cin>>v))return 1;
    if(!(std::cin>>g>>ridgeAt>>ridge))return 1;
    Fixture p{};
    static_assert(offsetof(Fixture,count)==13*sizeof(uint32_t));
    memcpy(&p,u,sizeof u);
    float h,changed;memcpy(&h,&g,4);memcpy(&changed,&ridge,4);
    std::vector<float> heights(4000,h);
    if(ridgeAt<heights.size())heights[ridgeAt]=changed;
    std::vector<uint32_t> codes(heights.size()),scratch(80000);
    for(unsigned i=0;i<heights.size();i++)codes[i]=isfinite(heights[i])?
      6553600+int32_t(ceil(double(heights[i])*100)):20000001;
    p.count=heights.size();p.heights=heights.data();p.codes=codes.data();p.scratch=scratch.data();
    if(op=="flight")bench_flight(&p);else if(op=="arrival")bench_arrival(&p);
    else if(op=="field")bench_field(&p);else if(op=="ray")bench_ray(&p);else return 2;
    uint32_t bits[5];memcpy(bits,&p.margin,sizeof bits);
    for(auto b:bits)std::cout<<b<<" ";
    std::cout<<p.reads<<" "<<p.judged<<" "<<p.limit<<"\n";
  }
}
