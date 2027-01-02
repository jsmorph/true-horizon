# VSIM clock and stream integrity verification statement

**Claim.** For the linked RV32 instructions identified in [evidence.json](evidence.json), every call satisfying the machine entry conditions returns in the specified number of instructions. After initialization, for every finite serialized history, the actual return register equals 1 **if and only if** the [reference history](proof/History.lean) has at least two adjacent qualifying samples in its current run. Every other outcome returns zero. The stored repeat counts equal the lengths of the corresponding uninterrupted equal-code suffixes, counted in comparisons and capped at 100. The proof covers all input words, including malformed packets, ticks, failures and recovery.

**Boundary.** Passing means that the submitted values satisfy this [experimental profile](profile.json). A sensor can be wrong while passing. Exact repetition can also occur in healthy data. This component cannot establish sensor truth, clock independence, an absolute rate, a physical cause or the safety of a downstream use.

## What to inspect

Start at [`VSIM.Integrity.Linked.result`](proof/Audit.lean). Given the actual loaded step image, a machine entry state and preceding executions from the linked initializer, the theorem proves completion, return to the caller, preservation, the full transition and equality of register `a0` to the history decision. The prior calls retain only words 0–20. Input and scratch may change arbitrarily between calls. The unbounded reference retains the captures, increasing-sequence frames and clean run. Its time and sequence comparisons use natural numbers. It needs no device storage.

| ID | Requirement and failure response | Proof |
|---|---|---|
| I1 | Reject an invalid session or event, malformed raw code, missing clock evidence or invalid elapsed time. Lock until explicit reset. | [Spec](proof/Spec.lean) `lock`, [Clock](proof/Clock.lean) `usable`, [Laws](proof/Laws.lean) `Program.sticky` |
| I2 | After the baseline, each clock advances by 1–1,000,000 µs. Each pair differs by at most 200 µs. A full-width check justifies low-word subtraction even through carry. | [Clock](proof/Clock.lean) `elapsed`, `skew_exact`, `clock_exact`, `difference` |
| I3 | Detect a skipped sequence, replay or silence over 50,000 µs. An older or duplicate packet cannot refresh the last sample or change its comparison counts. | [Laws](proof/Laws.lean) `gap_iff`, `replay_iff`, `silence_iff`, [Audit](proof/Audit.lean) `high_water` |
| I4 | Withhold on a rail code or 100 consecutive equal comparisons of any axis. A gap breaks the comparison chain. | [Compare](proof/Compare.lean) `count_exact`, [Audit](proof/Audit.lean) `Program.repetition`, [Laws](proof/Laws.lean) `clip_iff`, `clean_iff`, `withholding` |
| I5 | A clean first sample seeds recovery. The next adjacent clean sample qualifies. A tick alone never qualifies or revives the stream. | [Laws](proof/Laws.lean) `sample_law`, `tick_law`, `Program.recovery`, [Trace](proof/Trace.lean) `Program.history` |
| I6 | Implement all 21 result and state words and all 18 diagnostic bits. Preserve the event, surrounding memory, device trace and registers except x5, x6 and x10. | [Reasons](proof/Reasons.lean) `diagnosis`, [Correct](proof/Correct.lean), [Native](proof/Native.lean), [Machine](../proof/Machine.lean) `Checked` |

## Native executable

| Routine | Entry | Code | Instructions through return | Context span |
|---|---:|---:|---:|---:|
| `vsim_integrity_init` | `0x10000` | 424 B | 106 | 39 words |
| `vsim_integrity_step` | `0x101a8` | 6,344 B | 1,586 | 409 words |

The caller allocates 84 bytes for state and results, 52 for the event and 1,500 for scratch. Both routines are straight-line, with zero stack, no device accesses, no runtime and no allocation. The counts are independent of input. Hardware latency has not been measured.

The [build](README.md#reproduce) links the native archive. Python proposes symbol ranges. Lean reads the ELF segments, decodes the actual bytes and checks each instruction against the proved operations with `decide +kernel`. The [negative controls](tools/artifact.py) replace the result store by a no-op in both bodies. Lean proves each changed region fails its image predicate. A fresh kernel replays the audit and dependencies. All 27 roots use only the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The distribution check independently parses the [Intel HEX file](dist/integrity.hex) and compares it with the executable bytes.

## Observed limits

The [oracle](tests/oracle.py) compared 467 initializations and 2,715 steps against an independent full-log reconstruction. All matched, including every state word, register result, event, guard memory, stack and instruction count. Cases include 400 short histories, 27 combinations at the skew boundary, 32-bit carry, rollback, ambiguous extension, 64-bit wrap, sequence exhaustion, competing faults, reset and silence. A [compiled C caller](tests/caller.c) ran 106 further calls using the same addresses and routine bytes.

| Synthetic input | Observed result |
|---|---|
| A and B advance 500 µs, R advances 1,000 µs | [Horizon](tests/horizon.cpp) reported `RefJumped`. VSIM locked with A–R and B–R disagreement. Either side could explain the readings. |
| All three advance by 500 µs together | VSIM passed after qualification. Shared rate errors are invisible to this comparison. |
| One fixed raw axis, moving other axes and varying simulated temperature correction | Horizon's full-vector test stayed clear. VSIM withheld at comparison 100, after 0.5, 1 or 1.5 seconds at the tested cadences. |
| Healthy stationary input quantized to one code per axis | All 21 observations from the threshold onward were withheld. |
| Frozen axis masked by alternating one-code noise | All 21 corresponding observations passed. |

The [handoff test](tests/handoff.py) executed 128 calls each on the separate native integrity and use-gate links. It rejected a receipt before expiry at the simulated freeze. Evidence recovered at 1.020 s and the gate requalified at 1.220 s. Both attempts to use the revoked receipt failed. These are test times on a synthetic timeline. The host handoff is outside the machine proof.

## Assumptions and exclusions

The caller supplies unchanged loaded code, the specified entry PC, an even return address, a separate aligned, mapped, non-wrapping ordinary RAM context in `a0` and exclusive access. Keep one session per stream and preserve the retained words. Physical interpretation requires comparable captures, a justified extension and uncertainty budget, correct raw encoding, honest sequence identities and timely event delivery. No code runs during an unreported outage. A recipient must independently enforce expiry and withdrawal.

The trust boundary includes the specification, Lean kernel, file readers, loader and [LeanExe P4 model](../../rv32/glide/model.py) as a description of the processor. Any new application link requires fresh byte checks. No claim is made for C++ control flow, deployed firmware, target timing, independent approval or authorization for service.
