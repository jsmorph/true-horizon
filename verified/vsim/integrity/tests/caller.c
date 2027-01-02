#include "vsim_integrity.h"
_Static_assert(sizeof(VsimIntegrity) == 1636 && _Alignof(VsimIntegrity) == 4, "ABI 1");

_Static_assert(VI_ABI == 1 && VI_WORDS == 409 && VI_PASS == 0 && VI_REASONS == 1 &&
               VI_SESSION == 2 && VI_LOCKED == 3 && VI_HAVE_TIME == 4 &&
               VI_LAST_A == 5 && VI_LAST_B == 7 && VI_LAST_R == 9 && VI_HIGH_SEQ == 11 &&
               VI_LAST_SAMPLE == 12 && VI_LAST_RAW == 14 && VI_COUNTS == 17 && VI_SEEDED == 20,
               "state");
_Static_assert(VI_BINDING == 21 && VI_KIND == 22 && VI_CLOCK_VALID == 23 &&
               VI_A == 24 && VI_B == 26 && VI_R == 28 && VI_SEQ == 30 &&
               VI_RAW == 31 && VI_SCRATCH == 34 && VI_SAMPLE == 1 && VI_TICK == 2, "event");
_Static_assert(VI_LOCK == 1 && VI_HEADER == 2 && VI_UNCERTAIN == 4 && VI_INTERVAL == 8 &&
               VI_AB == 16 && VI_AR == 32 && VI_BR == 64 && VI_REPLAY == 128 &&
               VI_GAP == 256 && VI_SILENCE == 512 && VI_FORMAT == 1024 && VI_CLIP_X == 2048 &&
               VI_CLIP_Y == 4096 && VI_CLIP_Z == 8192 && VI_REPEAT_X == 16384 &&
               VI_REPEAT_Y == 32768 && VI_REPEAT_Z == 65536 && VI_WAIT == 131072, "reasons");

/* Only the test executable includes this caller. */
uint32_t integrity_caller(VsimIntegrity *s) {
    uint32_t *w = s->w;
    w[VI_BINDING] = 9;
    if (vsim_integrity_init(s) != 0) return 1;
    w[VI_KIND] = VI_SAMPLE;
    w[VI_CLOCK_VALID] = 1;
    w[VI_A+1] = 7;
    w[VI_B+1] = 5;
    w[VI_R+1] = 2;
    for (uint32_t i = 0; i < 105; ++i) {
        w[VI_A] = w[VI_B] = w[VI_R] = i*10000;
        if (i >= 103) w[VI_R] += 201;
        w[VI_SEQ] = i+1;
        w[VI_RAW] = i < 101 ? 10 : i;
        w[VI_RAW+1] = 300+i;
        w[VI_RAW+2] = 900-i;
        uint32_t expected = (i > 0 && i < 100) || i == 102;
        if (vsim_integrity_step(s) != expected || w[VI_PASS] != expected) return 2;
        if (i == 100 && (w[VI_REASONS] != (VI_WAIT | VI_REPEAT_X) ||
                         w[VI_COUNTS] != 100)) return 3;
        if (i == 103 && w[VI_REASONS] != (VI_LOCK | VI_AR | VI_BR)) return 4;
        if (i == 104 && !w[VI_LOCKED]) return 5;
    }
    return 0;
}
