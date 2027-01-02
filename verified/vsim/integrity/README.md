# VSIM clock and stream integrity

**Experimental native RV32 library · 0.1.0 · ABI 1**

This component checks three elapsed times and one synchronous three-axis stream. It reports disagreement between clocks, skipped and replayed packets, silence, clipping and sustained exact repetition on any axis. Each call returns **1** for passing evidence or **0** for withheld evidence. The result describes the submitted history at this call. A consumer still needs its own use policy.

[Verification statement](ASSURANCE.md) · [C interface](vsim_integrity.h) · [Native archive](dist/libvsimintegrity.a) · [Linked image](dist/integrity.hex) · [Profile](profile.json) · [Evidence](evidence.json)

## What the detector can see

Suppose clocks A and B advance 500 µs and R advances 1,000 µs. The component reports A–R and B–R disagreement and locks. A slow pair and a fast R can produce the same inputs. An equal rate error on all three clocks passes this comparison.

If a single raw axis stays at 42 while the other two move, the 101st consecutive observation supplies the 100th equal comparison. The monitor withholds at that observation. The same history can come from a healthy, quantized stationary sensor. Even a one-code alternation can hide a frozen axis. The [test results](ASSURANCE.md#observed-limits) include both effects. Evaluate nuisance withdrawals and missed detections before selecting a use or threshold.

## Caller contract

1. Allocate one aligned, exclusive `VsimIntegrity` for a source, boot, clock epoch, calibration and sample format. Bind a nonzero, externally allocated session in `w[VI_BINDING]` and call `vsim_integrity_init(&state)`. It returns zero. Use separate instances for gyro and accelerometer when their sampling differs.
2. Preserve words 0–20. Write one event to words 21–33, call `vsim_integrity_step(&state)` and consume the return and reasons before the next event. Serialize calls. Provide a new clock capture on every invocation, including ticks. The first valid capture establishes a baseline.
3. A `VI_SAMPLE` carries a nonzero sequence and three simultaneous raw codes. Supply the codes before filtering or temperature correction. Encode signed 16-bit data by **adding 32,768** in a wider integer. If all three values are unavailable, report loss through the consumer policy. Never fill absent axes with prior values.
4. A `VI_TICK` reevaluates the current evidence without a new observation. Sequence and raw words are ignored. Ticks cannot qualify a stream. Schedule them during silence and ensure stale evidence cannot be used when calls stop.
5. On `VI_LOCK`, withdraw dependent work, preserve the fault history and establish a new trusted binding before reset. A task restart alone is insufficient. Log the first fault. Later reasons reflect the current event evaluated against frozen state.

| Context words | Meaning |
|---|---|
| 0–4 | Return value, reason mask, session, sticky lock, clock baseline present |
| 5–10 | Last accepted clocks A, B and R, two words each |
| 11–16 | Highest fresh sequence, last fresh A timestamp, three raw codes |
| 17–20 | Three saturated repeat counts and the clean-run seed |
| 21–23 | Session, kind, clock evidence flag |
| 24–29 | A, B and R, unsigned 64-bit microseconds, low word first |
| 30–33 | Sequence and three offset-binary codes |
| 34–408 | Scratch, no retained meaning |

A, B and R may have different origins. Capture them at comparable instants, in the same units. A also measures the sample gap. Set `VI_CLOCK_VALID` to 1 only with a justified time extension, capture uncertainty and rate budget. Supply zero for ambiguous wrap, a lost clock or unknown time quality. A natural carry between 32-bit halves is supported. A 64-bit wrap requires a new binding. The 200 µs tolerance is a fixture choice applied to **each interval**. Small persistent drift can accumulate undetected.

## Decisions and recovery

The [profile](profile.json) fixes all thresholds. The reason bits in [vsim_integrity.h](vsim_integrity.h) combine. A clock or format lock takes precedence over stream processing.

| Flags | Decision |
|---|---|
| `VI_HEADER`, `VI_FORMAT`, `VI_UNCERTAIN` | Lock on zero or mismatched session, unknown event, zero sample sequence, raw code above 65,535 or clock evidence other than 1. |
| `VI_INTERVAL` | Lock on a stopped or backward clock or a step over 1,000,000 µs. Suppress skew comparisons outside that range. |
| `VI_AB`, `VI_AR`, `VI_BR` | Lock if the two elapsed times differ by more than 200 µs. No clock is singled out as faulty. |
| `VI_REPLAY` | An older or equal sequence breaks qualification. Preserve the last fresh sample, time and repeat counts. Do not wrap sequences within a session. |
| `VI_GAP`, `VI_SILENCE` | A skipped sequence or more than 50,000 µs since the last fresh sample breaks continuity. An otherwise clean new sample can seed the next run. |
| `VI_CLIP_X/Y/Z` | An endpoint code of 0 or 65,535 disqualifies the sample. Each axis has a separate bit. |
| `VI_REPEAT_X/Y/Z` | One axis matches across at least 100 successive comparisons of fresh, consecutive, timely samples. The next changed code resets that axis. |
| `VI_WAIT`, `VI_LOCK` | Wait indicates withheld evidence with recovery possible. Lock requires a new session. |

A fresh sample advances the high-water mark and retained codes even if clipped or repeating. A gap starts new comparison counts. A repeated packet adds no comparisons. Two adjacent clean samples qualify, including after a transient failure. The second sample must follow the first by exactly one sequence number and at most 50,000 µs. A timely tick preserves the decision.

## Using the evidence

The [handoff test](tests/handoff.py) supplies this return as required evidence to the [VSIM use gate](../README.md) on each event, including use requests. The gate controls receipts. The monitor never issues one. A real consumer must combine **all** required evidence, handle every loss before use, cap the evidence lifetime and bind the correct payload. The Horizon height and VGC experiment remains unchanged.

## Reproduce

Use Lean 4.36.0 and the [VGC toolchain](../../vgc/README.md) with Espressif GCC 14.2.0_20250730, binutils 2.43.1, Python 3, Git and a C++17 host compiler. From the repository root run the following command with the pinned LeanExe checkout.

```sh
make -C verified/vsim/integrity verify LEANEXE_DIR="$PWD/verified/.lake/packages/leanexe"
```

This regenerates the machine model and instructions, checks the linked ELF, rejects two altered bodies, replays the proofs in a fresh kernel, runs the native and host tests and compares the archive, Intel HEX and evidence to the checked-in files. The ELF at `verified/build/integrity/integrity.elf` contains callable routines without startup code. Check any new application link at its own addresses.
