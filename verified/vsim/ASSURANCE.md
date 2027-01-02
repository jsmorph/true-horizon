# VSIM 0.1.0 verification statement

**Claim.** For the two RV32 instruction regions identified in [evidence.json](evidence.json), every call meeting the entry contract returns to its caller in the stated number of instructions. It writes the specified permission, reasons and next state, preserves the event, and changes no memory outside the context. From reset, a serialized sequence of these calls permits a sample exactly when it passes and completes or maintains a qualifying run. A use request with the original receipt from a permitted sample succeeds exactly when qualification remained intact, the stream is current and passing, and the request lies in the original half-open validity interval. A broken generation cannot be restored by recovery. These statements hold in the pinned machine model for arbitrary input words.

**Scope.** The claim concerns evidence supplied to the library. Sensor accuracy, clock accuracy, the numerical policy choices, adapter classifications, receipt provenance, the VGC calculation, task scheduling and what a pilot sees require separate evidence. The integration is experimental and has no flight approval.

## What was proved

| Entry | Code | Instructions, including return | Ordinary RAM accessed | Stack |
|---|---:|---:|---:|---:|
| `vsim_init` | 328 B | 82 | First 43 words | 0 B |
| `vsim_step` including use | 5,368 B | 1,342 | First 358 words | 0 B |

Code is straight-line, with no internal calls, loops, device effects or dynamic allocation. Counts are independent of input. They do not establish elapsed time on a physical processor. The caller allocates 1,432 bytes, including 72 bytes of output and retained state, 92 bytes of event data and 1,268 bytes of scratch. A receipt is 28 bytes. Permission is returned in a0 and word 0. Only t0, t1 and a0 may change among integer registers.

### Entry and environment contract

- The linked region is installed at the proved address. Its instructions stay immutable, fetch succeeds and the PC begins at entry. The return address in ra is even. The model treats code separately from data.
- a0 points to the aligned mapped ordinary RAM context, with no address wrap, device mapping or overlap with code or other live objects. Give the routine exclusive access. The model omits interrupts, hardware faults, caches, speculation and unsynchronized mutation.
- Initialize once per binding. Between calls preserve words 0–17. The caller can replace every event and scratch word. Deliver all required observations and faults in event order, including failures at equal timestamps before use. Call on silence and at each actual use.
- Supply one monotone time base with valid acquisition bounds. Clock discontinuity or a changed source, boot, calibration, reference, use or policy requires a new session. Bindings are opaque handles, allocated without reuse while old work can return.
- A receipt must be genuine and intact. The caller binds it to the exact sample and result, and discards it on rebind. A fabricated receipt with matching fields could pass. The monitor neither authenticates data nor reconstructs lost evidence.

### Contract and proof map

| ID | Required behavior | Evidence and boundary |
|---|---|---|
| S1 | Start empty with zero permission. Invalid binding, skipped, repeated or exhausted serial, unknown event kind, invalid or regressing clock lock the session. | [Spec](proof/Spec.lean) `initial`, `lock`. [Frame](proof/Frame.lean) `no_unlock`. Serial wrap to zero rejects. |
| S2 | Require an explicit pass, increasing sample high-water mark, disjoint ordered intervals, bounded width, acquisition ≤ arrival ≤ now, and unexpired evidence. Advance high-water even for failed observations. | [Spec](proof/Spec.lean) `ordered`, `dates`, `transition`. [Release](proof/Release.lean) `fields`, `valid_age`. At 50,000 µs width can pass. At 50,001 it fails. |
| S3 | A clean run needs two or more successive observations spanning at least 200,000 µs from first upper bound to newest lower bound. Any break restarts qualification. | [History](proof/History.lean) `runStart`, `history`, `admitted_iff`. [Release](proof/Release.lean) `span_exact`. A tick cannot complete a run. |
| S4 | Through the current event the time since the previous lower bound may be at most 500,000 µs. Age must be below 1,500,000 µs and evidence current. | [Frame](proof/Frame.lean) `timely_bound`, `silence`. A new observation at 500,001 µs cannot bridge a silent gap. [Logic](proof/Logic.lean) proves ordering, carry and exact nonwrapping arithmetic. |
| S5 | Issue a generation on first admission. Preserve it only while qualified. A result must pass both the current stream check and its original lifetime. | [History](proof/History.lean) `continues_iff`, `unbroken_iff`. [Release](proof/Release.lean) `reachable`, `receipt_history`. Exact expiry rejects even if a newer sample has extended the stream. |
| S6 | Every output word and permission bit implements the formal transition, including rejecting inputs. Preserve event words, memory bounds, return and register effects. | [Machine](proof/Machine.lean) `execute`, `Checked`, [Correct](proof/Correct.lean), [Frame](proof/Frame.lean) `protectedInit`, `protectedStep`. |
| S7 | Lift the call results to arbitrary finite histories of native executions. | [Trace](proof/Trace.lean) `Module.admission`, `Module.use`. [Audit](proof/Audit.lean) and [Combined](proof/Combined.lean) instantiate the two actual links. |

The history proof scans the logged input snapshots for the start of a clean run. It uses the specified single-event checks and retained timestamp and sequence fields. It does not assume that the stored mode, generation or dwell start are correct. A separate induction proves that ownership of a particular issued generation is equivalent to uninterrupted eligibility. Generation is the event serial at first qualification. Serial growth prevents reuse until a sticky lock. The proof covers both admission and denial. The independently implemented [test oracle](tests/oracle.py) keeps an unbounded log and full sample run.

### How the bytes enter the proof

1. The [policy](proof/Spec.lean) specifies all 18 observable output words. A separate Python circuit generator proposes rows of operations. Lean symbolically executes their reads and writes for arbitrary inputs and proves equality with the policy. The instruction emitter uses the same rows.
2. The linker builds a test ELF from the distributed archive. Python proposes symbol ranges. Lean independently reads the file-backed executable bytes, unpacks and decodes them and checks the instructions, operands, accesses, alignment, size and return against the proved sequence. The kernel uses `decide +kernel` for concrete checks. No compiler or assembler correctness assumption substitutes for this comparison.
3. [Machine](proof/Machine.lean) proves the fetch-to-return execution law for those decoded instructions using the repository's [P4 specialization](../rv32/glide/model.py) of LeanExe. That model, its relation to the processor, the specification, file readers, loader, tool environment and Lean kernel are trust boundaries. Independent ELF and app digest checks supplement the file readers.
4. The combined build repeats the entry proofs at the Horizon addresses, checks equality with the ESP application bytes and checks the identified direct transfers. The proofs do not establish that every possible caller was found or that C++ supplied the intended arguments.
5. Mutation controls replace the store to the permission slot with a NOP in both functions. Lean proves that each altered region fails its image predicate. Fresh kernel replays cover the component, trace, memory and linked-image proofs. The proof-root checks allow only `propext`, `Classical.choice` and `Quot.sound`.

### Independent checks

The RV32 oracle harness executed 1,870 calls from the linked ELF, comparing return values and every state and decision word, protecting surrounding memory, checking event preservation, stack use and instruction counts. Coverage includes all 125 length-three traces over five event choices, deterministic random walks, boundary timing, bad bindings and receipts, conflicting evidence, sequence gaps, counter exhaustion and clock reversal. The [adapter harness](tests/adapter.cpp) also checks a delayed return before the old receipt expires, a same-height replacement after recovery, wrong-height association and exclusive expiry. [Horizon results](HORIZON.md) cover the application experiment.

These checks are reproducible development evidence. No independent reviewer sign-off, target timing measurements, hardware qualification or authorization for service is claimed.
