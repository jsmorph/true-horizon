#pragma once
#include <stddef.h>

// One state per glide declaration. Only the panel task touches this block.
namespace dwell {
struct Words {
  uint32_t airport, now, event;
  uint32_t previous, pending, age;
  uint32_t reported[2048];
};
static_assert(sizeof(Words) == 8216 && alignof(Words) == 4 &&
              offsetof(Words, airport) == 0 && offsetof(Words, now) == 4 &&
              offsetof(Words, event) == 8 && offsetof(Words, previous) == 12 &&
              offsetof(Words, pending) == 16 && offsetof(Words, age) == 20 &&
              offsetof(Words, reported) == 24);
static_assert(glide::noAirport == 65535 && glide::Quiet == 0 && glide::Shrinking == 1 &&
              glide::OutOfReach == 2 && glide::Better == 3);
inline Words words;
inline chooserShadow::Comparison reference;

void observe(uint32_t now, uint16_t airport, glide::Event fallback, glide::Event selected) {
  auto& core = chooserShadow::core;
  if (!core.running) return;
  const uint16_t id = chooserShadow::key(airport);
  auto& byte = core.history->reported[id >> 3];
  const uint8_t before = byte;
  core.alternative(now, id, fallback == glide::OutOfReach, selected == glide::Better);
  if (!core.running) return;
  const auto expected = byte != before && fallback != glide::OutOfReach ? glide::Better : fallback;
  reference.observe(selected == expected && words.event == expected &&
                    words.previous == core.offers.clock.previous && words.pending == core.offers.pending &&
                    words.age == core.offers.age &&
                    memcmp(words.reported, core.history->reported, sizeof words.reported) == 0);
}

// The RISC-V block branches straight into the panel's four continuations.
// Observe the selected path with WAMR. The reference has its own state.
__attribute__((noipa, aligned(4), optimize("O2", "align-labels=4"), target("arch=rv32imaf_zicsr_zifencei")))
void dispatch(glide::Panel& p, uint32_t now, uint16_t airport, glide::Event fallback) {
  using namespace glide;
  words.airport = airport;
  words.now = now;
  words.event = fallback;
  register Words* base asm("t0") = &words;
  asm goto volatile(R"(
    .balign 4
    .option push
    .option norvc
    .option norelax
    .global dwell_begin, dwell_end
    .global dwell_quiet, dwell_shrinking, dwell_short, dwell_better
    .set dwell_quiet, %l[quiet]
    .set dwell_shrinking, %l[shrinking]
    .set dwell_short, %l[tooShort]
    .set dwell_better, %l[betterField]
  dwell_begin:
    lw t1, 0(t0)
    addi t1, t1, 1
    slli t1, t1, 16
    srli t1, t1, 16
    beqz t1, 4f

    srli ra, t1, 5
    slli ra, ra, 2
    add ra, t0, ra
    lw t2, 24(ra)
    li ra, 1
    sll ra, ra, t1
    and t2, t2, ra
    bnez t2, 4f
    lw t2, 8(t0)
    li ra, 2
    beq t2, ra, 3f

    lw t2, 16(t0)
    bne t2, t1, 1f
    lw t2, 4(t0)
    lw ra, 12(t0)
    sub t2, t2, ra
    lw ra, 20(t0)
    add t2, t2, ra
    bltu t2, ra, 2f
    li ra, 5000
    bgeu t2, ra, 2f
    sw t2, 20(t0)
    j 5f
  1:
    sw t1, 16(t0)
    sw zero, 20(t0)
    j 5f
  2:
    li t2, 3
    sw t2, 8(t0)
  3:
    srli ra, t1, 5
    slli ra, ra, 2
    add ra, t0, ra
    li t2, 1
    sll t1, t2, t1
    lw t2, 24(ra)
    or t2, t2, t1
    sw t2, 24(ra)
  4:
    sw zero, 16(t0)
    sw zero, 20(t0)
  5:
    lw t2, 4(t0)
    sw t2, 12(t0)
    lw t1, 8(t0)
    beqz t1, %l[quiet]
    li ra, 1
    beq t1, ra, %l[shrinking]
    li ra, 2
    beq t1, ra, %l[tooShort]
    j %l[betterField]
  dwell_end:
    .option pop
  )" : : "r"(base) : "ra", "t1", "t2", "memory" : quiet, shrinking, tooShort, betterField);
  __builtin_unreachable();

quiet:
  observe(now, airport, fallback, Quiet);
  return;
shrinking:
  observe(now, airport, fallback, Shrinking);
  glideSay("Margin shrinking", true);
  return;
tooShort:
  observe(now, airport, fallback, OutOfReach);
  glideSay(p.another ? fmt("%s out of reach " DOT " %s is in reach", p.to.ident, airportIdent(p.other.airport))
                     : fmt("%s out of reach", p.to.ident), true);
  return;
betterField:
  observe(now, airport, fallback, Better);
  glideSay(fmt("%s is the better field " DOT " %s", airportIdent(p.other.airport), spareWords(p.other.spare.ft)), false);
}
}  // namespace dwell
