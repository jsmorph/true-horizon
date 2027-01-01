// Only the panel task may call these functions. LeanExe uses shared result
// registers. Read all three before the next call and latch a nonzero status.
#include <stdbool.h>
#include <stdint.h>
#include "ChooserC.inc"

bool shadow_init(void) {
  lx_init();
  return lx_status == 0;
}

bool shadow_offer(const uint64_t* a, uint64_t* out) {
  if (lx_status) return false;
  uint64_t flag = lxf_offer(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
  if (lx_status) return false;
  *out = flag;
  return true;
}

bool shadow_settle(const uint64_t* a, uint64_t* out) {
  if (lx_status) return false;
  lxf_settle(a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
  if (lx_status) return false;
  out[0] = lx_r0_l;
  out[1] = lx_r1_l;
  out[2] = lx_r2_l;
  return true;
}
