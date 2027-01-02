# Verified Sensor Integrity Monitor (VSIM)

**Single-stream gate 0.1.0 · experimental native RV32 component**

Pairing and integrity supply evidence to the use gate. Source selection combines current gate decisions for two estimates.

| Component | Role | Native executable proof |
|---|---|---|
| [Bounded observation pairing](pair/README.md) | Select a position and covariance pair at the arrival deadline | [Verification statement](pair/ASSURANCE.md) |
| [Clock and stream integrity](integrity/README.md) | Monitor clock disagreement, packet gaps, raw repetition and clipping | [Verification statement](integrity/ASSURANCE.md) |
| [Multiple dependencies and source selection](selection/README.md) | Choose one complete attitude estimate or withhold both | [Verification statement](selection/ASSURANCE.md) |

VSIM answers two questions for one stream and one use. May a consumer start work on this observation? May it still use the result now? A result carries the receipt issued for its original input. If the stream loses qualification, recovery creates a new generation. An old result cannot regain permission, even if the new measurement has exactly the same value.

[Verification statement](ASSURANCE.md) · [C interface](include/vsim.h) · [Archive](dist/libvsim.a) · [Linked code](dist/vsim.hex) · [Profile](profile.json) · [Build evidence](evidence.json) · [Horizon experiment](HORIZON.md)

## Why it sits beside VGC

The [Verified Glide Core](../vgc/README.md) computes glide quantities. VSIM checks whether the supplied height evidence still permits using them. A valid calculation can be based on a bad height. Keeping these decisions separate lets an application reuse either library. Neither library requires WAMR, Arduino, an allocator, or a Lean runtime. The experimental Horizon build uses WAMR independently for its existing comparisons.

The Horizon adapter runs in **shadow mode**. It attaches a receipt to a real VGC request, carries it through the asynchronous worker and records a second decision on the result. The screen, alerts and stock sketch retain their behavior. No operational thresholds have been approved.

## Calling the library

Allocate a zeroed, exclusive `Vsim` in aligned ordinary RAM. Use one per stream, quantity and intended use. Supply an externally allocated nonzero session in `VSIM_BINDING` and call `vsim_init`. The session identifies the profile, source, boot, clock epoch, datum and calibration. Never recycle one that could appear on pending work.

For each event, preserve words 0–17, fill the event words and call `vsim_step`. Only a return of exactly 1 grants permission. Sample, tick and use share the same transition so the same clock, expiry and revocation checks precede every decision. The caller serializes events and submits faults before use, including ties at the same time.

| Word offsets | Meaning |
|---|---|
| 0–1 | Permission for this event and reason mask |
| 2–6 | Session, event serial, current time (two words), largest sequence seen |
| 7–12 | Last accepted acquisition lower and upper bounds, deadline |
| 13–17 | Generation, mode, sticky lock, first upper bound of clean run |
| 18–24 | Session, kind, next event serial, evaluation time, clock valid, required evidence |
| 25–33 | Sample sequence, lower bound, upper bound, arrival, evidence expiry |
| 34–40 | Original session, generation, sequence, issue time and expiry for a use request |
| 41–357 | Temporary storage, contents unspecified between calls |

All timestamps are pairs of unsigned 32-bit words in microseconds, low word first. Event serials start at 1 and advance exactly once per invocation. Sequence zero is reserved. Evidence must be explicitly passing (1) on **every** event. Failed, unknown and malformed evidence all withhold. Missing samples require ticks. A missed call cannot cause the display to withdraw by itself.

On a permitted sample, copy words 2, 13, 6, 4–5 and 11–12 into a `VsimReceipt`, in that order. Keep the original payload, its acquisition interval and receipt together. On use, copy that receipt into words 34–40. A tick always returns zero. Inspect mode separately. See [Height.h](horizon/Height.h) for the simulator example.

| Reason bit | Meaning |
|---|---|
| 1 | Locked by session, event order, clock, invalid kind or earlier lock |
| 2 | Required evidence did not pass |
| 4 | Sample sequence or interval order failed |
| 8 | Invalid dates, width, overflow or expired sample |
| 16 | No continuing run on a tick or use |
| 32 | Qualifying, including after interrupted continuity |
| 64 | Receipt mismatch or outside its time interval |

Bits combine. Keep event records for specific diagnoses. A request with a bad receipt still advances time and processes faults. It alone does not revoke a healthy stream. A locked instance requires an explicit reset with a new binding.

## Reproduce

Use the [VGC toolchain](../vgc/README.md) with Lean 4.36.0, the pinned LeanExe checkout, Espressif RV32 binutils and GCC on PATH, Python 3 and a C++17 host compiler. Run from the repository root.

```sh
make -C verified/vsim verify
```

This rebuilds the model, circuits, native archive and linked fixture, compares the archive with the checked-in copy, checks the exact ELF, rejects two mutated instruction streams, runs the independent oracle and adapter harness and replays the proofs in a fresh kernel. Allow several minutes for the replay. The [Intel HEX image](dist/vsim.hex) contains exactly the two linked code regions with their load addresses and entry point. The linked fixture at `verified/build/vsim/vsim.elf` has no startup code. Call its routines through the ABI. Relinking requires checking the final addresses and bytes again.

For the integration use the [Horizon build and replay instructions](HORIZON.md). This experiment uses the single-stream gate. The integrity monitor and source selector each have synthetic handoff tests with the native gate. The panel experiment does not consume their decisions. Each companion has its own verification command and evidence package.
