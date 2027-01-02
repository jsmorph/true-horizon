#ifndef VERIFIED_VSIM_INTEGRITY_H
#define VERIFIED_VSIM_INTEGRITY_H
#include <stdint.h>

/* ABI 1. Separate exclusive context for each binding and simultaneous raw
 * triad. Supply only words 21..33. All paired times are low word first, in
 * extended microseconds. The return is 1 only for passing evidence. */
enum {
  VI_ABI = 1, VI_WORDS = 409, VI_PASS = 0, VI_REASONS = 1, VI_SESSION = 2,
  VI_LOCKED = 3, VI_HAVE_TIME = 4, VI_LAST_A = 5, VI_LAST_B = 7, VI_LAST_R = 9,
  VI_HIGH_SEQ = 11, VI_LAST_SAMPLE = 12, VI_LAST_RAW = 14, VI_COUNTS = 17,
  VI_SEEDED = 20, VI_BINDING = 21, VI_KIND = 22, VI_CLOCK_VALID = 23,
  VI_A = 24, VI_B = 26, VI_R = 28, VI_SEQ = 30, VI_RAW = 31, VI_SCRATCH = 34
};
enum { VI_SAMPLE = 1, VI_TICK = 2 };
enum {
  VI_LOCK = 1, VI_HEADER = 2, VI_UNCERTAIN = 4, VI_INTERVAL = 8,
  VI_AB = 16, VI_AR = 32, VI_BR = 64,
  VI_REPLAY = 128, VI_GAP = 256, VI_SILENCE = 512, VI_FORMAT = 1024,
  VI_CLIP_X = 2048, VI_CLIP_Y = 4096, VI_CLIP_Z = 8192,
  VI_REPEAT_X = 16384, VI_REPEAT_Y = 32768, VI_REPEAT_Z = 65536,
  VI_WAIT = 131072
};
typedef struct { uint32_t w[VI_WORDS]; } VsimIntegrity;
#ifdef __cplusplus
extern "C" {
#endif
/* Init takes the new nonzero binding in VI_BINDING and always returns 0.
 * On a lock, discard work using this binding before reinitialization. */
uint32_t vsim_integrity_init(VsimIntegrity *state);
uint32_t vsim_integrity_step(VsimIntegrity *state);
#ifdef __cplusplus
}
#endif
#endif
