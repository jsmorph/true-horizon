#ifndef VGC_H_INCLUDED
#define VGC_H_INCLUDED
#include <stdint.h>

/* Verified Glide Core 0.1.0 — raw integer RV32 ILP32F ABI.
 * Inputs must satisfy the contracts in ../CONTRACTS.md.
 * uint64_t returns contain low=a0, high=a1; words are little endian.
 * No allocation, global state, floating-point operations or peripheral I/O.
 * The three array functions read count aligned words, even after a blocker.
 */
#define VGC_ABI_VERSION 1
#define VGC_HEIGHT_BIAS UINT32_C(6553600)
#define VGC_MARGIN_ZERO UINT32_C(2000000000)
#define VGC_HEIGHT_GAP UINT32_C(20000001)
#define VGC_LEVEL_ZERO UINT32_C(1600000)
#define VGC_TREND_ZERO UINT32_C(65536)
#define VGC_NO_CANDIDATE UINT32_C(65535)

#ifdef __cplusplus
extern "C" {
#endif
uint64_t glide_project(uint32_t north, uint32_t east, uint32_t cosine, uint32_t sine);
uint64_t glide_resolve(uint32_t along, uint32_t cross);
uint32_t glide_forward(uint32_t tas, uint32_t cross);
uint64_t glide_wind(uint32_t tas, uint32_t cross, uint32_t forward, uint32_t head, uint32_t tail, uint32_t ratio);
uint64_t glide_costs(uint32_t tas, uint32_t initial, uint32_t turn, uint32_t ratio);
uint32_t glide_start(uint32_t altitude, uint32_t turn_loss, uint32_t speed_loss);
uint32_t glide_permit(uint32_t start, uint32_t rate);
uint64_t glide_point(uint32_t start, uint32_t rate, uint32_t distance, uint32_t ground,
                     uint32_t reserve, uint32_t field, uint32_t known);
uint32_t glide_plan(uint32_t exclusive_end, uint32_t stride, uint32_t rate);
uint32_t glide_horizonEnd(uint32_t start, uint32_t rate);
uint64_t glide_rayScan(uint32_t start, uint32_t rate, uint32_t reserve, uint32_t stride,
                       uint32_t unused0, uint32_t unused1, uint32_t count, const uint32_t *samples);
uint64_t glide_fieldScan(uint32_t start, uint32_t rate, uint32_t reserve, uint32_t stride,
                         uint32_t arrival, uint32_t unused, uint32_t count, const uint32_t *samples);
uint32_t glide_smooth(uint32_t left, uint32_t center, uint32_t right);
uint64_t glide_quant(uint32_t bits, uint32_t scale, uint32_t bias);
uint32_t glide_nearest(uint32_t bits, uint32_t scale);
uint64_t glide_cell(uint32_t row, uint32_t col, uint32_t row_delta, uint32_t col_delta, uint32_t width);
uint64_t glide_vertex(uint32_t row, uint32_t col, uint32_t width, uint32_t corner);
uint64_t glide_peak(uint32_t nw, uint32_t ne, uint32_t sw, uint32_t se);
uint64_t glide_levels(uint32_t code, uint32_t level);
uint32_t glide_priority(uint32_t level, uint32_t surface, uint32_t length, uint32_t incumbent, uint32_t admitted);
uint64_t glide_bestScan(uint32_t unused0, uint32_t unused1, uint32_t unused2, uint32_t unused3,
                        uint32_t unused4, uint32_t unused5, uint32_t count, const uint32_t *keys);
uint64_t glide_settleChoice(uint32_t winner, uint32_t incumbent, uint32_t winner_level, uint32_t incumbent_level,
                            uint32_t rival, uint32_t since, uint32_t now);
uint32_t glide_eligible(uint32_t candidate, uint32_t alternate, uint32_t current, uint32_t tight);
uint64_t glide_thresholds(uint32_t level, uint32_t reached);
uint64_t glide_pace(uint32_t now, uint32_t previous, uint32_t last_level, uint32_t current_level);
uint64_t glide_filterStep(uint32_t filtered, uint32_t last, uint32_t trend, uint32_t current, uint32_t elapsed);
uint64_t glide_hold(uint32_t state, uint32_t set, uint32_t clear, uint32_t set_delay,
                    uint32_t clear_delay, uint32_t since, uint32_t now);
uint64_t glide_projection(uint32_t level, uint32_t trend, uint32_t seconds, uint32_t short_active);
uint64_t glide_alert(uint32_t level, uint32_t short_state, uint32_t shrink_state);
#ifdef __cplusplus
}
#endif
#endif
