#include <cmath>
#include <cstring>
#include <cassert>
#include "Linked.h"
#include "rv32.h"
using namespace std;
#include "Height.h"
int main() {
  vsimHeight::Monitor monitor{};
  auto sample=[&](unsigned n, unsigned ms, float ft=4000) {
    monitor.observe(true,n,ms,ms,ft,VSIM_PASS,uint64_t(ms)*1000);
    return monitor.submit;
  };
  assert(!sample(1,100));
  assert(sample(2,300));
  auto a=monitor.latest;
  assert(monitor.use(a,4000,300000,VSIM_PASS));
  assert(!monitor.use(a,4001,300000,VSIM_PASS));
  assert(!monitor.use(a,4000,301000,VSIM_FAIL));
  assert(!sample(3,310));
  assert(sample(4,510));
  auto b=monitor.latest;
  assert(!monitor.use(a,4000,510000,VSIM_PASS));
  assert(monitor.use(b,4000,510000,VSIM_PASS));
  assert(sample(5,950));
  assert(sample(6,1400));
  assert(sample(7,1850));
  assert(monitor.use(b,4000,2009999,VSIM_PASS));
  assert(!monitor.use(b,4000,2010000,VSIM_PASS));
  assert(!sample(7,1850,4001));
  assert(!sample(8,2100));
  assert(monitor.state.w[VSIM_LOCKED]);
}
