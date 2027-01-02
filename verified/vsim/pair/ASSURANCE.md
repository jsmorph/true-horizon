# VSIM pairing verification statement

**Claim.** For the two linked RV32 routines identified in [evidence.json](evidence.json), every call satisfying the machine entry conditions returns in the instruction count below and implements the specified state transition. After initialization, for every finite serialized history, **each set return bit identifies exactly the PVT and COV record IDs selected by the single-epoch [IMU deadline rule](https://github.com/jsmorph/imu/blob/f184377aaf8ab6288cc94a53ad41b8ed9545a82e/Imu/Deadline.lean)**. Conversely, every eligible live slot on an accepted completeness mark sets its bit. Pending, ineligible and faulted cases deliver nothing for that slot. Each accepted open remains tracked until closure, even if a lock prevents further closures. If the instance stays unlocked and the mark reaches its deadline, the key closes exactly once per initialization. The comparison uses the full history of submitted observations, even across slot reuse.

The primary theorem is [`VSIM.Pair.Linked.result`](proof/Audit.lean). It starts with the loaded instructions, current machine state and prior native calls. It proves execution, return to the caller, preservation and the result read using register `a0` and the two ID fields in memory. It covers both slots at once. The separate closure theorem also establishes the key, measured time and deadline. The specification compares the decision and IDs. The detailed IMU rejection categories are collapsed to a withheld decision.

| Routine | Entry | Code | Instructions through return | Maximum context span |
|---|---:|---:|---:|---:|
| `vsim_pair_init` | `0x10000` | 648 B | 162 | 49 words |
| `vsim_pair_step` | `0x10288` | 6,840 B | 1,710 | 436 words |

The 1,744-byte context holds 148 bytes of state and output, 36 bytes of read-only input and 1,560 bytes of scratch. Both entries are straight-line, use zero stack, perform no device operations and require no allocator or runtime. Instruction counts give no elapsed-time bound on hardware.

## Review map

| ID | Obligation | Evidence |
|---|---|---|
| P1 | All 37 output and state words match the transition for arbitrary input and scratch, including malformed inputs. Event words survive. | [Spec](proof/Spec.lean), [Correct](proof/Correct.lean), [Native](proof/Native.lean) |
| P2 | Each live slot summarizes all matching records since reset. The full key includes receiver, boot, week and time of week. Another key or a late arrival cannot alter its record summary. | [Reference](proof/Reference.lean) `extend`, `summary_exact`, [History](proof/History.lean) `key_eq`, [Invariant](proof/Invariant.lean) `invariant`, [Decisions](proof/Decisions.lean) `isolation` |
| P3 | A valid mark closes every due slot and only those slots. An early record, missing part, failed validity or duplicate through the inclusive deadline withholds. ID zero is distinct from absence. | [Decisions](proof/Decisions.lean) `Program.pending`, `Program.closure`, [Audit](proof/Audit.lean) `Linked.result` |
| P4 | Simultaneous closures have different keys. A retired key cannot close again. An unlocked continuation leaves the original decision unchanged even if records arrive for other keys. | [Decisions](proof/Decisions.lean) `Program.no_double`, `Program.late_append`, [Stream](proof/Stream.lean) `Program.separate`, `Program.promised`, `Program.stable` |
| P5 | A third open cannot evict a pending key. Overflow or a broken completeness promise locks the instance. All subsequent calls suppress closures and deliveries until reset. | [State](proof/State.lean) `full`, `broken_promise`, `quarantine`, [Stream](proof/Stream.lean) `Program.sticky` |
| P6 | Every accepted open creates a tracked slot. It persists until a specific native closing call. Reaching the deadline on an unlocked history guarantees that such a call occurred. | [Lifetime](proof/Lifetime.lean) `Program.lifetime`, `Program.progress` |
| P7 | The exact linked instructions implement P1. Execution reaches the return, preserves memory outside the context and all integer registers except x5, x6 and x10, and returns word 0. | [Machine](../proof/Machine.lean) `Checked`, [generated file checks](tools/artifact.py), [Audit](proof/Audit.lean) |

## Evidence and limits

The [build](README.md#reproduce) checks the five pinned IMU files by Git blob ID. It rechecks the complete deadline module with two [tactic portability edits](tools/reference.py). The definitions and theorem statements are unchanged. Lean proves a bounded summary equivalent to filtering the complete history. No event log is assumed in device memory.

The build links the distributed archive. Python proposes symbol ranges. Lean reads the executable segments of the ELF, decodes the bytes and checks them against the proved instruction sequences with `decide +kernel`. Replacing the output store by a no-op in either entry fails its image predicate. The [audit](proof/Audit.lean) checks 24 roots for axioms outside `propext`, `Classical.choice` and `Quot.sound`. A fresh kernel replays the module and dependencies. The release check also compares the archive and independently parses the [Intel HEX](dist/pair.hex) against both executable regions.

The [independent oracle](tests/oracle.py) runs 732 initializations and 5,134 steps from the ELF in a separate RV32 interpreter. It checks the return, state, reasons, event preservation, guard memory, stack and counts. Tests cover all 585 histories of length zero through three over eight selected records, all 120 arrival orders of a two-epoch batch, 240 overlapping epochs, exhaustion, lock persistence, reset during collection and arithmetic boundaries. The oracle compared 176 deliveries and 903 withheld closures.

A separate [cross-compiled C test](tests/caller.c) makes another 30 calls through the public interface. The harness checks identical routine bytes and addresses against the proved link. This is an interface test. The C caller itself has no formal proof.

The [IMU scheduler comparison](tests/reference.mjs) uses decoded synthetic frames. Duplicates at +249,999 and +250,000 µs withhold. At +250,001 µs the original pair survives. A mark one microsecond short remains pending. At the GPS week transition both slots deliver, with IDs (1, 0) and (3, 2).

**Assumptions.** The caller loads the identified code without modification, enters at the specified PC with an even return address, supplies aligned, mapped, non-wrapping ordinary RAM in `a0`, keeps code and data separate and retains words 0–36 without interference. The [protocol](README.md#protocol) requires distinct receiver names for distinct handles, stable ID-to-payload bindings, correct decoding and validity flags, a trustworthy fixed clock mapping, scheduled opens and truthful completeness marks. Marks cover all arrivals through their timestamp. A later violation locks the entire instance, including other pending keys. It cannot undo a previous use. A dropped or unreported packet may be undetectable.

The trust boundary includes the specification, Lean kernel, file readers, loader and the [LeanExe P4 model](../../rv32/glide/model.py) as a description of the processor. This evidence covers the identified component link. Sensor truth, scheduling, clock accuracy, application integration, hardware qualification and authorization for service remain outside the claim.
