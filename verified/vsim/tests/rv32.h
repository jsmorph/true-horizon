#pragma once
// Desktop test interpreter for the exact linked instruction words.
#include "vsim.h"
#include <cstdlib>
#include <cstddef>
namespace vsimTest {
template<size_t N> uint32_t execute(const uint32_t (&code)[N],Vsim* ctx) {
  uint32_t x[32]={};
  constexpr unsigned base=4096;
  x[10]=base;
  for (size_t i=0;i<N;i++) {
    uint32_t u=code[i], op=u&127, rd=(u>>7)&31, f=(u>>12)&7;
    uint32_t a=x[(u>>15)&31], b=x[(u>>20)&31], top=u>>25;
    if (u==0x8067 && i+1==N) return x[10];
    if ((op==3 || op==35) && f==2) {
      uint32_t offset=a+(op==3?u>>20:(top<<5)+rd)-base;
      if (offset%4 || offset>=sizeof(Vsim)) abort();
      if (op==3) x[rd]=ctx->w[offset/4];
      else ctx->w[offset/4]=b;
    } else if (op==19 && f==0 && !(u>>31)) x[rd]=a+(u>>20);
    else if (op==51) {
      switch ((top<<3)+f) {
        case 0: x[rd]=a+b;break;
        case 256: x[rd]=a-b;break;
        case 8: x[rd]=a*b;break;
        case 3: x[rd]=a<b;break;
        case 4: x[rd]=a^b;break;
        case 6: x[rd]=a|b;break;
        case 7: x[rd]=a&b;break;
        default: abort();
      }
    } else abort();
    x[0]=0;
  }
  abort();
}
}
extern "C" uint32_t vsim_init(Vsim* c) { return vsimTest::execute(vsim_init_code,c); }
extern "C" uint32_t vsim_step(Vsim* c) { return vsimTest::execute(vsim_step_code,c); }
