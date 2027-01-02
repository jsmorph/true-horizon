# Horizon with native VSIM and VGC

This is an experimental, shadow-only ESP32-P4 panel build. The VGC worker calculates the usual results. VSIM records whether the GPS height would be admitted and whether each result would still be usable. All visible decisions continue to follow the existing Horizon + VGC path. No altitude fallback, alerts, phone messages or display caches are changed.

## The handoff

1. [stage.py](horizon/stage.py) stages a separate copy of the VGC panel. It adds a ticket at the end of both the request and the result. No VGC symbol, arithmetic or public ABI changes.
2. In `stepGlide`, the adapter previews Horizon's altitude check on a copy. The original comparison runs later in the frame. A new GPS packet submits a sample. An unchanged packet submits a tick. The adapter checks the receipt against the height being submitted and attaches a ticket only for a permitted request. Other jobs still run for comparison.
3. The worker snapshots the ticket in its job and copies it to the corresponding result. After acquisition the consumer checks the returned ticket against the original result height, the live stream and Horizon's existing `known` predicate. After `noticeTerrain`, the consumer checks again using the actual comparison. The final shadow decision requires both checks. The display never waits for VSIM approval in this experiment.
4. Inspect `vsimHeight::monitor.submit` and `.usable` in the staged panel. The actual firmware has one direct call to `vsim_init` and four sites for `vsim_step` in `stepGlide`, plus one use site in `stepPanel`. A normal frame takes four step calls, or 5,368 VSIM instructions excluding host work. Initialization adds 82 once.

### Experimental evidence inputs

The simulation uses the panel's GPS packet counter, epoch and receive timestamp. A receive timestamp is only a proxy for acquisition. Milliseconds are widened before conversion to microseconds. A backward jump, including wrap, disables the current session. The adapter assumes one simulation epoch per launch, with no work surviving reboot. It locks on a mode change, counter rollback or conflicting duplicate. It cannot detect an unreported receiver restart or prove that an unchanged epoch represents an unchanged measurement.

A passing comparison requires a simulated, present finite geometric height, a receive stamp, a valid positive vertical accuracy, no active doubt, a performed, non-rough comparison and the panel's instantaneous agreement condition from [GpsAltitudeCheck](../../firmware/panel/PanelAlerts.h). The absolute GPS–altimeter difference must be less than the larger of 50 feet and twice the reported vertical accuracy. A missing comparison, a jump still settling, or non-simulated operation withholds. Reported accuracy is an input to an experimental policy, not a physical error bound.

The fixed profile monitors one input. It says nothing about horizontal position, wind, terrain currency, glide ratio, aircraft configuration, computation age beyond the receipt, target identity or a frozen display. Before controlling a real indication, supply a justified acquisition interval and clock mapping, source and restart identity, independent evidence, policy limits, and a tested withdrawal path for every consumer and cache.

## Synthetic fault flight

The test flies Horizon's `flt-gps-high` with a southbound start at 47.642°, −122.300°, 4,000 ft and a +400 ft injected GPS bias. A paired sweep changes only the request height by removing the injected offset. This is a software sensitivity test. It cannot establish whether the aircraft could actually reach KBFI.

| Measurement | Result |
|---|---:|
| Frames sampled with a known VGC result | 3,316 |
| Frames with absolute GPS error over 200 ft relative to simulator truth | 2,220 |
| Permitted results in those frames | 0 |
| Frames with active Horizon altitude doubt | 1,008 |
| Permitted results during active doubt | 0 |
| Total frames permitted by the shadow gate | 576 |
| Time from injection flag to withdrawal | 60 ms |
| First permitted result after flag removal | 360 ms |
| Total known-result time withheld | 164.12 s |
| Time withheld with injection off | 31.18 s |

The first frame with the injection enabled still showed the preceding GPS value within 200 ft of truth. The first bad observation was withheld. After removal, the first recovery lasted 1.8 seconds before Horizon raised another doubt. That caused a second 30.82-second withdrawal. The table includes this cost. These are panel timestamps and left-endpoint durations from one deterministic run, not target latency measurements.

The initial adapter checked the failure flag and whether a comparison took place. The flag cleared under sustained bias. Requiring actual agreement prevented re-admission during the discrepancy. The regression asserts that neither a new submission nor a result is approved on the observed bad frames.

| KBFI paired sweeps during active doubt | Stock Horizon | Horizon + VGC |
|---|---:|---:|
| Nonnegative margins that became negative after removing 400 ft | 14 | 13 |
| Margin at panel time 672,020 ms | +195.15 ft | +182.00 ft |
| Same sweep with bias removed | −205.18 ft | −218.00 ft |

VSIM withheld the corresponding VGC claims in shadow. The counts differ because the implementations produce different margins near zero. VSIM does not correct those margins.

A [separate regression](horizon/Delayed.inc) suspends a real VGC sweep between its field and radial passes. A failure at 301 ms revokes job A. Two clean samples qualify B at 510 ms with the same numerical height. A finishes while the worker is being offered B, well before A’s original deadline. The test requires A’s own receipt to travel with it and be rejected, and a new B result to be accepted.

## Reproduce

Use the [Horizon + VGC prerequisites](../vgc/HORIZON.md), including the pinned WAMR and Arduino profile, and prepare the verified core catalogue as for that build. From the repository root run

```sh
make -C verified/vsim horizon
```

The target builds the component, restages the panel from tracked files, cross-links the complete sketch and checks both native libraries in the final ELF and ESP image. It also runs the stock and instrumented flights and fresh proof replays. It performs no hardware upload. Intermediate results are under `verified/build/vsim/`.

| File | Contents |
|---|---|
| `horizon/p4/panel.ino.elf` and `panel.ino.bin` | Linked sketch and application image |
| `calls.json` | Direct call addresses, target names, callers and instruction words |
| `stock.log`, `flight.log`, `flight.json` | Synthetic frame and paired-sweep evidence |
| `evidence.json` | Build-specific hashes, code inventory, proof roots and results |

The desktop flight executes both libraries' linked RV32 words with host interpreters inside Horizon's C++ simulator. WAMR remains the existing comparison runtime. The simulator substitutes host scheduling and platform support. The final-image proofs cover the two VSIM entries, all 29 VGC entries, their corresponding flash bytes and 80 identified direct transfers. The C++ evidence adapter, worker copying, intertask transport, display and platform have integration tests only. See the [verification statement](ASSURANCE.md).
