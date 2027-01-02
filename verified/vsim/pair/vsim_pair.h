#ifndef VERIFIED_VSIM_PAIR_H
#define VERIFIED_VSIM_PAIR_H
#include <stdint.h>

/* ABI 1. One receiver/boot and immutable GPS-to-local clock mapping.
 * Supply words 37..45 only. Time is uint64 microseconds, low word first.
 * Reset consumes receiver and boot. A mark asserts completeness through
 * its timestamp inclusive. Dispatch tied arrivals before the mark.
 * Read closed/permit pulses before the next call. Record ID 0 is valid. */
enum {
  VP_ABI=1, VP_WORDS=436, VP_MASK=0, VP_REASON=1, VP_RECEIVER=2, VP_BOOT=3,
  VP_HAVE_HIGH=4, VP_HIGH_WEEK=5, VP_HIGH_TOW=6, VP_HIGH_TIME=7,
  VP_HAVE_MARK=9, VP_WATERMARK=10, VP_A=12, VP_B=24, VP_LOCKED=36,
  VP_RX_IN=37, VP_BOOT_IN=38, VP_KIND=39, VP_WEEK_IN=40, VP_TOW_IN=41,
  VP_TIME_IN=42, VP_VALID=44, VP_ID=45, VP_SCRATCH=46
};
/* Offsets relative to VP_A or VP_B. Use the two IDs only on delivery. */
enum {
  VP_LIVE=0, VP_WEEK=1, VP_TOW=2, VP_MEASURED=3,
  VP_HAS_PVT=5, VP_PVT_ID=6, VP_HAS_COV=7, VP_COV_ID=8,
  VP_BAD=9, VP_CLOSED=10, VP_DELIVER=11
};
enum { VP_OPEN=1, VP_PVT=2, VP_COV=3, VP_THROUGH=4 };
enum { VP_ALLOW_A=1, VP_ALLOW_B=2 };
enum {
  VP_LOCK=1, VP_FULL=2, VP_ORDER=4, VP_REGRESSION=8, VP_BREACH=16,
  VP_UNSCHEDULED=32, VP_IGNORED=64, VP_FOREIGN=128, VP_METADATA=256
};
typedef struct { uint32_t w[VP_WORDS]; } VsimPair;
#ifdef __cplusplus
extern "C" {
#endif
uint32_t vsim_pair_init(VsimPair *state);
uint32_t vsim_pair_step(VsimPair *state);
#ifdef __cplusplus
}
#endif
#endif
