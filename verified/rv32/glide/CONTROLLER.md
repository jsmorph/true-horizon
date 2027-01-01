# P4 glide alert controller

**Review claim.** For every admitted entry to the linked C++ function
`horizon_notify`, [through_image](Through.lean) proves termination at the
specified quiet, shrinking, short or better-field branch. One execution of
the extracted instructions computes the filtered margin, updates both
timers, chooses the alternate identifier and fallback, then updates dwell
and announcement history. Its inputs are the packet, the prior history and
the machine state at entry. The proof derives the intermediate calls, their
arguments, the dispatcher registers and the memory passed to the decision.

This is a staged experimental image. The claim ends at branch selection,
before speech, rendering, the controller epilogue and return to the caller.
This controller theorem starts at notification entry.
[The caller proof](ASSEMBLY.md) separately checks the selected packet
and watched-field gate through this entry. The proofs provide no evidence
that a field is safe to use.

[The joined proof](OBSERVATION.md) supplies the chooser result and links
successive entries under explicit memory preservation conditions. It
derives the next watch and dwell preconditions and rules out a second
Better branch for a recorded key within the same declaration.

## Admission

The [input predicates](Interpret.lean) describe the 13 little-endian
32-bit words addressed by a1. Register a0 is the panel pointer.

| Word | Meaning | Accepted value |
| --- | --- | --- |
| 0 | Observation time | Unsigned millisecond tick |
| 1 | Current spare height | 1,800,000,125 through 2,400,000,000 ticks. Zero feet is 2,000,000,000. Each foot is 2,000 ticks. |
| 2–3 | Alternate identifier and margin | 0–65,535 and an unsigned code in the same units. Identifier 65,535 means absent. |
| 4 | Time to go | 0–240 whole seconds |
| 5–6 | Prior time and raw level | Millisecond tick and 0–4,800,000. Level zero denotes startup. |
| 7–8 | Filtered level and trend | 0–4,800,000 and 0–131,072. Trend must be 65,536 at startup. |
| 9–10, 11–12 | Short and shrinking timers | Two-bit state and millisecond epoch for each |

The lower limit on word 1 keeps a valid update from reintroducing the
startup sentinel. The stage admits judged targets above −90,000 ft.
Physical timer interpretation needs valid sequential observations less than
one 32-bit clock period apart. The arithmetic handles wraparound.

[Layout](Bridge.lean), [Storage](Delivery.lean) and [Private](Through.lean)
require mapped, aligned ordinary memory for the packet, stack accesses and
8,216-byte dwell region, separation of live writes, and prior dwell age
below 5,000 ms. Code must be installed at the recorded addresses. The model
assumes no concurrent memory changes or interrupts.

## Obligations and evidence

| Obligation | Checked result |
| --- | --- |
| Recover C++ dataflow | [NotifySpec](NotifySpec.lean) fixes the ten argument lists and the full packet after update. [The generator](bridge.py) proposes a proof. Lean reads the ELF and app, decodes the instructions and checks each register use, store and call against that specification. Unspecified caller scratch values cannot be reused. |
| Initialize and advance | [Interpret](Interpret.lean) proves that startup takes the raw level and zero trend. Later elapsed time is clipped to 200–5,000 ms. The [filter and latch equations](CHAIN.md) determine the outputs. Words 0–4 remain intact and 5–12 satisfy the next observation's state invariant. |
| Pass the decision | [Delivery](Delivery.lean) proves the airport and event survive the 16-bit and 8-bit conversions. The clock, panel pointer and both results reach dispatch in the required registers. |
| Commit the decision | [Through](Through.lean) checks all 13 compiler setup instructions in the same P4 execution. [The dispatcher proofs](board.py) are rechecked with that instruction set. The branch, clock, pending candidate, age and announcement bitset satisfy the [dwell contract](../README.md) from the original history. All 13 packet words survive dispatch. No device access occurs. |

The [build record](evidence.json) gives the covered controller bytes and
excludes the nine instructions following the dispatch call. On this build
91 caller instructions and 252 instructions inside ten calls reach dispatch.
The 13 setup instructions precede the path-dependent dwell body.
The exact branch depends on the observed state.

[Replay](Replay.lean) compares 247 synthetic controller executions with
the staged C++ packet and WAMR dwell outputs. Checks cover rollover, a
one-tick deficit, the 500 ft boundary, first use, reused rivals, history
and identifier 65,534. An independent [negative test](reject.py) changes
the margin load to the clock load in both images and regenerates the
proof. Decoding succeeds. Lean rejects the first calculation's argument.

The trusted boundary includes the Lean kernel, foundations listed in
[Audit](Audit.lean), image ingestion, the [machine model](model.py), the
loader and correspondence to the hardware. There is no proof here of
boot reachability, sensor or terrain validity, real-time deadlines or the
upstream caller's choice of fields. Use the checks in the
[build instructions](README.md) for every new link.
