# Native VGC versus stock Horizon: isolated RV32 comparison

## Verification statement and interpretation

The input to this benchmark is the released VGC 0.1.0 archive, **not WAMR**.
The target is an isolated ESP32-P4-compatible ELF with its actual native
instructions; no device was flashed or measured. Stock inputs enter the
unmodified `firmware/panel/Glide.h` functions. VGC inputs enter the
generated native Horizon adapter (the same `Glide.h`, `Kernel.h` and
`Transfer.S` as the integrated build). Both use the same target compiler,
ISA, ABI, `-Os` optimization and section-garbage-collection policy, with
the VGC controller's existing function-specific optimization attributes
unchanged. The VGC library itself is linked, not recompiled as C++.

The archive SHA-256 must match the VGC release. Every VGC routine retained
in every measured target ELF must match the release's exact verified
instruction bytes. The combined ELF retains 19 of the 29 VGC entries.
`prove.sh` constructs and rechecks the same entry-to-return Lean proof
predicates at their actual addresses in that ELF, with exact expected
symbol inventory and fresh kernel checking. The underlying 29-routine
verification statement is [ASSURANCE.md](../ASSURANCE.md). The 19
benchmarked roots do not extend that claim to the C++ adapter, runtime
math library, test interpreter, synthetic data, or physical aircraft.

**Not a WCET or silicon timing result.** The test runner counts actual
RV32 instructions along each observed path using an independently written
bounded disassembly interpreter. It validates all decoded words against
file-backed executable bytes, fails on unsupported instructions and
out-of-bounds accesses, checks stack and callee-save restoration, and
observes load/store byte traffic. The runner models ordinary memory and
the RNE FP operations exercised here; it is not a complete ISA model
(notably, it does not model all floating exception flags), and neither
it nor the stock machine code is proved. It uses the target libm and
libgcc instructions, including software double operations. Numerical
results at the path boundary are independently compared to the same C++
source built for the host (and the separate existing VGC-only instruction
interpreter for the VGC host build). All 44 path results per backend
matched by the defined numeric tolerance of 0.01; statuses and sample
counts matched exactly. The VGC raw scan tests additionally check results
against integer rules and instruction counts against the proved exact
formulas, including empty inputs and 500-element arrays.

The synthetic terrain reader returns the next element of a finite
pre-sampled array regardless of coordinates. The two input arrays encode
identical integer-foot heights, or a missing sample. The real adapter's
`glideCode` path is exercised; actual coordinate lookup, terrain I/O,
cache behavior, sensor input, WAMR reference and RTOS scheduling are not
included. The stock path reads on demand while the staged path copies
all planned samples to caller-provided scratch, then calls its scan. The
fixture has 4,000 samples and the scratch has the same 80,000-word
capacity as the real adapter. The chooser is measured after construction
of the synthetic published Result and its initial state; ranking data
is equivalent, but the staged Result already contains encoded margin,
surface and length. The cost of building those fields is omitted.
Results intentionally differ on the missing-sample and ranking boundary
fixtures. They are differences in discrete policy, not apples-to-apples
equivalence to stock's old semantics or validation of real flights.

## Recorded findings

[Complete measurement ledger](results.json) · [Linked proof evidence](proof-evidence.json).

Compiler: ESP GCC 14.2.0, `rv32imafc_zicsr_zifencei_xesppie`, ILP32F.
The benchmark intentionally excludes startup, ESP ROM symbol redirections,
LTO and the stack protector. It is an isolated compile, not extraction
of every corresponding routine as it happens to be inlined in the final
Arduino application. The VGC archive and native controller do not need
WAMR. No hardware cycles, cache timing or worst-case latency are claimed.

| Path | Stock text + private const (B) | Native VGC path (B) | Median VGC/stock instructions | Max observed stack stock/VGC (B) |
| --- | ---: | ---: | ---: | ---: |
| Wind, ground speed, flight budget | 8,264 | 10,070 | 1.04× | 336 / 400 |
| Arrival margin (no terrain) | 9,688 | 17,710 | 2.08× | 384 / 512 |
| Field terrain + margin | 9,696 | 17,730 | 2.02× | 384 / 512 |
| Radial area reach | 8,438 | 11,714 | 2.28× | 336 / 448 |
| Selection including ranking + dwell | 734 | 1,364 | 3.55× | 112 / 112 |
| All five linked together | 10,774 | 19,914 | — | — |

The combined ELF has stock/VGC .text 9,206/18,074 B, private code plus
constant increment 9,140 B, and benchmark-only writable static storage
8/8 B. The shared airport table (511,896 B, already present in Horizon)
and the 64-byte fixture layout description are excluded. Standalone
link sizes include required transitive math-library code; shared library
functions are counted only once in the combined link. The arrival
function is the shared field template called with null terrain, so its
linked code can still contain the terrain branch. These costs are not
incremental changes to the production firmware, whose math and airport
data are already linked.

The 19 released leaves total 2,312 of the 18,074 VGC .text bytes. A full
released VGC component has 3,380 bytes of code, no internal stack, heap
or data storage. Caller memory is separate: in this build the native
terrain adapter reserves 320,000 bytes for the sample buffer. In the
chooser, persistent state grows from 8 to 304 bytes; the published Result
grows from 808 to 960 bytes. The latter is not solely chooser overhead.

Representative observed instructions:

| Fixture / path | Stock | VGC | Meaning |
| --- | ---: | ---: | --- |
| Moderate wind / arrival | 1,297 | 2,697 | Stock 4,683.33 ft; VGC 4,675 ft |
| Moderate wind / field | 4,135 | 8,182 | Both read 94 samples; 4,192 VGC instructions in verified leaves |
| First-sample ridge / ray | 1,211 | 22,304 | Both return zero reach; stock reads 1, VGC reads 315 |
| Missing sample / field | 4,126 | 7,846 | Stock +5,067.98 ft; VGC unjudged |
| 12 reachable candidates / selection | 970 | 1,725 | Same index |
| 12 candidates / short incumbent | 486 | 1,725 | Stock picks −100 ft incumbent; VGC picks +60 ft reachable candidate |

No target latency estimate is inferred from these ratios. In particular,
hardware FPU instructions, integer division, branches, compressed
instructions, PSRAM/cache misses and library software operations have
different timing.

## Reproduce

From the repository root, with the same pinned target compiler, Lean
and prepared native Horizon staging and VGC fixture from the existing
`horizon-vgc` verification workflow:

```sh
make -C verified/vgc bench
make -C verified/vgc bench-proof
```

The first target creates separate stock/native RV32 ELFs and one combined
ELF per backend in `verified/build/vgc/bench/`, runs 49 fixture/path
pairs and 15 exact raw-scan checks, and writes `measurements.json`.
It also independently builds host cross-checks. The second target
replays the actual combined ELF VGC proofs; it does not prove the benchmark
interpreter or the C++ paths. When building from a fresh checkout, first
run the [standard VGC verification and Horizon integration](../HORIZON.md)
to generate the staged header, standalone fixture ELF, and proof
dependencies.

## Next native optimization priorities

1. Bound the terrain acquisition to a modest chunk and fuse clearance
   evaluation with the acquisition path; stop immediately on a proven
   blocker. Preserve exact-prefix semantics and prove the newly emitted
   loop and cross-chunk invariant. Stock's early exit is a substantial
   advantage and the 320 kB buffer is unnecessary for a streaming design.
2. Eliminate software double conversion/library calls from the adapters
   where appropriate, with target-specific proof and cross-checks.
3. Reduce ranking packet preparation overhead without changing the
   reachability-first contract; verify the emitted entry and bounded scan.
4. Run identical fixtures on an actual P4 at the intended memory placement,
   recording counter/calibration, stack high-water marks, warm/cold cache
   runs, and interrupts. Derive a WCET bound separately; neither average
   cycles nor the largest synthetic observation is such a bound.

The other component functions (terrain addressing/peak, smoothing,
hysteresis, filtering and alert dispatch) are not matched stock-path
benchmarks here; this first comparison covers the main worker calculation
and selection workload only. Their existing component proofs are unchanged.
