#ifndef VERIFIED_VSIM_H
#define VERIFIED_VSIM_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
/* ABI 1. Exclusive caller-owned, zero-initialized, aligned ordinary RAM.
 * Only event[18..40] is supplied on each step. Preserve words 0..17.
 * Times are unsigned microseconds, low word first. */
enum {
  VSIM_ABI=1, VSIM_WORDS=358, VSIM_ALLOW=0, VSIM_REASONS=1, VSIM_SESSION=2,
  VSIM_SERIAL=3, VSIM_LAST_NOW=4, VSIM_HIGH_SEQ=6, VSIM_LAST_LO=7,
  VSIM_LAST_HI=9, VSIM_DEADLINE=11, VSIM_GENERATION=13, VSIM_MODE=14,
  VSIM_LOCKED=15, VSIM_FIRST_HI=16, VSIM_BINDING=18, VSIM_KIND=19,
  VSIM_EVENT=20, VSIM_NOW=21, VSIM_CLOCK_OK=23, VSIM_EVIDENCE=24,
  VSIM_SEQ=25, VSIM_LO=26, VSIM_HI=28, VSIM_ARRIVAL=30, VSIM_UNTIL=32,
  VSIM_RECEIPT=34, VSIM_WORK=41
};
enum { VSIM_SAMPLE=1, VSIM_TICK=2, VSIM_USE=3 };
enum { VSIM_UNKNOWN=0, VSIM_PASS=1, VSIM_FAIL=2 };
enum { VSIM_EMPTY=0, VSIM_QUALIFYING=1, VSIM_ELIGIBLE=2, VSIM_BLOCKED=3 };
enum { VSIM_LOCK=1, VSIM_UNPROVEN=2, VSIM_ORDER=4, VSIM_DATES=8,
       VSIM_DISCONTINUITY=16, VSIM_RECOVERING=32, VSIM_BAD_RECEIPT=64 };
typedef struct { uint32_t w[VSIM_WORDS]; } Vsim;
typedef struct {
  uint32_t binding, generation, seq, issue[2], expiry[2];
} VsimReceipt;
/* Set binding before init. Only step returning exactly 1 grants the requested
 * action. VSIM_USE runs through the same verified transition as samples. */
uint32_t vsim_init(Vsim *ctx);
uint32_t vsim_step(Vsim *ctx);
#ifdef __cplusplus
}
#endif
#endif
