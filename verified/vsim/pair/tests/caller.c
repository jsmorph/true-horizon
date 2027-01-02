/* Test caller only. Exercise the public header, calling convention and
 * dispatch of simultaneous closures, including a repeated record ID. */
#include "vsim_pair.h"

static uint32_t event(VsimPair *s, uint32_t kind, int later, uint64_t us, uint32_t id) {
    s->w[VP_KIND] = kind;
    s->w[VP_WEEK_IN] = later ? 2451 : 2450;
    s->w[VP_TOW_IN] = later ? 0 : 604799800;
    s->w[VP_TIME_IN] = (uint32_t)us;
    s->w[VP_TIME_IN + 1] = (uint32_t)(us >> 32);
    s->w[VP_VALID] = 1;
    s->w[VP_ID] = id;
    return vsim_pair_step(s);
}

uint32_t pair_caller(VsimPair *s, uint32_t copy_at) {
    const uint64_t t = (UINT64_C(1) << 32) - 120000;
    s->w[VP_RX_IN] = 5;
    s->w[VP_BOOT_IN] = 1;
    if (vsim_pair_init(s) != 0) return 11;
    if (event(s, VP_OPEN, 0, t, 0) ||
        event(s, VP_OPEN, 1, t + 200000, 0) ||
        event(s, VP_COV, 0, t + 20000, 0) ||
        event(s, VP_COV, 1, t + 210000, 2) ||
        event(s, VP_PVT, 0, t + 220000, 1) ||
        event(s, VP_PVT, 0, t + copy_at, 1) ||
        event(s, VP_PVT, 1, t + 420000, 3)) return 12;
    uint32_t mask = event(s, VP_THROUGH, 0, t + 450000, 0);
    int allow_a = copy_at > 250000;
    if (mask != (uint32_t)(VP_ALLOW_B | (allow_a ? VP_ALLOW_A : 0)) ||
        mask != s->w[VP_MASK] || s->w[VP_LOCKED]) return 13;
    const uint32_t *a = s->w + VP_A, *b = s->w + VP_B;
    if (!a[VP_CLOSED] || !b[VP_CLOSED] || a[VP_WEEK] != 2450 || b[VP_WEEK] != 2451)
        return 14;
    if (!b[VP_DELIVER] || b[VP_PVT_ID] != 3 || b[VP_COV_ID] != 2) return 15;
    if (allow_a) {
        if (!a[VP_DELIVER] || a[VP_PVT_ID] != 1 || a[VP_COV_ID] != 0) return 16;
    } else if (!a[VP_BAD] || a[VP_DELIVER]) return 17;
    if (event(s, VP_THROUGH, 0, t + 450000, 0) || a[VP_CLOSED] || b[VP_CLOSED])
        return 18;
    return 0;
}
