#include "vsim_selection.h"
_Static_assert(sizeof(VsimSelection) == 476 && _Alignof(VsimSelection) == 4, "layout");
_Static_assert(VS_ABI == 1 && VS_WORDS == 119 && VS_SOURCE == 0 && VS_REASONS == 1 &&
    VS_BUNDLE == 2 && VS_EPOCH == 3 && VS_MODE == 4 && VS_COMPARISON == 5 &&
    VS_LOCKED == 6 && VS_SESSION == 7 && VS_SERIAL == 8 && VS_LAST == 9 &&
    VS_SESSIONS == 11 && VS_HIGH == 16 && VS_ALIVE == 18 && VS_UNRESOLVED == 20 &&
    VS_ON_BACKUP == 21 && VS_WAITING == 22 && VS_SINCE == 23 && VS_SCRATCH == 79, "state");
_Static_assert(VS_BINDING == 25 && VS_INIT_SESSIONS == 26 && VS_NEXT == 26 &&
    VS_NOW == 27 && VS_CLOCK_VALID == 29 && VS_BASIS == 30 && VS_A == 31 && VS_B == 40 &&
    VS_PORTS == 49 && VS_PORT_WORDS == 5 && VS_VERDICT == 0 && VS_GATE_SESSION == 1 &&
    VS_KIND == 2 && VS_TIME == 3, "event");
_Static_assert(VS_GENERATION == 0 && VS_REALIGN == 1 && VS_PREDICTION == 2 &&
    VS_OBSERVATION == 3 && VS_CORRECTION == 4 && VS_BANK == 5 && VS_PITCH == 7, "lane");
_Static_assert(VS_LOCK == 1 && VS_GAP == 2 && VS_BROKEN_A == 4 && VS_BROKEN_B == 8 &&
    VS_BOUNDS_A == 16 && VS_BOUNDS_B == 32 && VS_FAR == 64 && VS_UNCERTAIN == 128 &&
    VS_BLOCKED == 256 && VS_WAIT == 512 && VS_ISOLATED_A == 1024 && VS_ISOLATED_B == 2048 &&
    VS_GYRO_A == 4096 && VS_ACCEL_A == 8192 && VS_GYRO_B == 16384 && VS_ACCEL_B == 32768 &&
    VS_AID_A == 65536 && VS_AID_B == 131072, "reasons");
_Static_assert(VS_NONE == 0 && VS_PREFERRED == 1 && VS_BACKUP == 2 &&
    VS_ABSENT == 0 && VS_REJECTED == 1 && VS_ACCEPTED == 2 && VS_UNKNOWN == 0 &&
    VS_COMPARABLE == 1 && VS_EXCLUDE_A == 2 && VS_EXCLUDE_B == 3 &&
    VS_SINGLE_OR_NONE == 0 && VS_AGREE == 1 && VS_DISAGREE == 2 &&
    VS_INCONCLUSIVE == 4, "codes");

/* A rejected observation retains the prediction. A failed inertial receipt
 * breaks A. Requalification needs a higher generation, then a full dwell. */
uint32_t selection_caller(VsimSelection *s) {
    uint32_t *w = s->w;
    w[VS_BINDING] = 9;
    for (unsigned j = 0; j < 5; ++j) w[VS_INIT_SESSIONS+j] = 11+j;
    if (vsim_selection_init(s) || w[VS_LOCKED]) return 1;
    for (unsigned j = VS_NEXT; j < VS_SCRATCH; ++j) w[j] = 0;
    w[VS_CLOCK_VALID] = 1;
    w[VS_BASIS] = VS_COMPARABLE;
    for (unsigned j = 0; j < 11; ++j) {
        w[VS_NEXT] = j+1;
        w[VS_NOW] = j*500000;
        for (unsigned k = 0; k < 6; ++k) {
            uint32_t *port = w + VS_PORTS + VS_PORT_WORDS*k;
            port[VS_VERDICT] = k != 2 && !(k == 0 && j == 1);
            port[VS_GATE_SESSION] = k == 2 || k == 5 ? 15 : (k < 2 ? 11+k : 10+k);
            port[VS_KIND] = 3;
            port[VS_TIME] = w[VS_NOW];
        }
        for (unsigned i = 0; i < 2; ++i) {
            uint32_t *a = w + (i ? VS_B : VS_A);
            a[VS_GENERATION] = !i && j >= 3 ? 2 : 1;
            a[VS_REALIGN] = !j || (!i && j == 3);
            a[VS_OBSERVATION] = i ? VS_ACCEPTED : VS_REJECTED;
            a[VS_PREDICTION] = 100+j;
            a[VS_CORRECTION] = 200+j;
            a[VS_BANK] = a[VS_BANK+1] = 18000;
            a[VS_PITCH] = a[VS_PITCH+1] = 9000;
        }
        uint32_t expected = j && j < 9 ? VS_BACKUP : VS_PREFERRED;
        if (vsim_selection_step(s) != expected || w[VS_SOURCE] != expected) return 2;
        if (w[VS_BUNDLE] != (expected == VS_BACKUP ? 200+j : 100+j)) return 3;
        if (w[VS_WAITING] != (j >= 3 && j < 9)) return 4;
        if (j == 1 && w[VS_REASONS] != (VS_BROKEN_A | VS_GYRO_A)) return 5;
    }
    return 0;
}
