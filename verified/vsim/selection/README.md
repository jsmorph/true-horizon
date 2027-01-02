# VSIM multiple dependencies and source selection

**Experimental native RV32 component · 0.1.0 · ABI 1**

Choose one complete attitude estimate for one use, or withhold both. A is preferred and B is the backup. The return value is the source. The accompanying bundle ID names the estimate **together with its covariance**. Never substitute a different covariance or reuse a previous answer.

[Verification statement](ASSURANCE.md) · [Profile](profile.json) · [C header](vsim_selection.h) · [Native library](dist/libvsimselection.a) · [Linked code](dist/selection.hex) · [Evidence](evidence.json)

## Decision rule

Each estimate needs two fresh [VSIM use decisions](../README.md), one for its gyro and one for its accelerometer. The two estimates have separate inertial streams. Both can depend on the same aiding stream. For example, an expired satellite observation blocks any correction using it. If the estimator rejected that observation and retained an admissible prediction, the prediction can still pass.

| Observation mode | Bundle offered | Required use decisions |
|---|---|---|
| 0 absent | Prediction | Gyro and acceleration |
| 1 rejected before incorporation | Prediction | Gyro and acceleration |
| 2 accepted | Correction | Gyro, acceleration and aiding |
| Other | None | Break continuity |

The host must establish the entire dependency set. Modes 0 and 1 require a prediction independent of any outstanding aiding receipt. A new rejection cannot erase earlier dependencies. If a bundle needs further inputs this profile cannot represent, withhold it by supplying a zero ID. Never relabel a contaminated correction as a prediction.

A source starts with a realignment. Each realignment must have a strictly greater, nonzero generation than **any** previously submitted for that source. A normal step requires the same generation, a healthy predecessor and at most 500,000 µs since the prior call. A required receipt failure, exclusion, malformed lane, missing bundle or broken continuity invalidates that generation. Fresh sensor data alone cannot restore it. Width violations block use without breaking propagation.

Use closed, non-wrapping intervals in centidegrees at the same time, location and physical frame. Include conversion, motion and timing uncertainty. Add the offset before encoding. An interval crossing the bank cut needs a different representation or withdrawal.

| Field | Offset | Encoded endpoints | Maximum width | Comparison tolerance |
|---|---:|---:|---:|---:|
| Bank | 18,000 | 0–36,000 | 400 | 800 |
| Pitch | 9,000 | 0–18,000 | 200 | 400 |

For two comparable, admissible estimates, agreement requires **every** pair of values to be within tolerance on both fields. Definite disagreement requires **no** pair within tolerance on at least one field. All other dual cases are inconclusive, including unknown comparability. A definite disagreement or inconclusive result blocks both. This block persists through loss of either source. It clears on agreement or independent evidence excluding one source. The selector never identifies the faulty sensor from disagreement alone.

| Situation after applying exclusions | Decision |
|---|---|
| Unresolved conflict or no admissible source | Withhold, clear all selected IDs |
| Exactly one admissible source, no conflict | Use it immediately |
| Agreement, previously using A or no prior selection | Use A |
| Agreement, previously using B | Keep B until 3,000,000 µs of uninterrupted agreement, then return to A |

A withdrawal retains the last preference. Loss of dual agreement or a new alignment restarts the return delay. Immediate failover takes precedence when B is lost and A is admissible with no unresolved conflict. A single source does not require a comparison. These rules and thresholds are fixtures for review.

## Calling the library

Allocate one exclusive, aligned `VsimSelection` (476 bytes). Call `vsim_selection_init` with a fresh nonzero session in word 25 and five distinct nonzero gate sessions in 26–30, ordered A gyro, A acceleration, B gyro, B acceleration, shared aiding. Initialization returns 0. Check word 6 for a lock. On a lock, withdraw and discard old work before starting a fresh session.

For each use, fill the event, call `vsim_selection_step` once and consume its current result. Preserve words 0–24 across calls. All words are unsigned 32-bit. Times are extended microseconds, low word first. Serial numbers start at 1, advance exactly once per step and never wrap. Session mismatch, invalid serial, decreasing time, a clock flag other than 1 or an unknown basis code locks the session.

| Event words | Contents |
|---|---|
| 25–30 | Binding, serial, time low and high, clock valid, comparison basis |
| 31–39 and 40–48 | A and B each supply generation, realignment flag (0 continue, 1 realign), prediction ID, observation mode, correction ID, bank low/high and pitch low/high |
| 49–78 | Six reports of five words each. For A then B supply gyro, acceleration and aiding, in that order |
| 79–118 | Scratch, arbitrary on entry |

Basis 0 means comparability unknown, 1 comparable, 2 independently exclude A, 3 independently exclude B. The host supplies this evidence. Use 0 when no comparison can be justified. An exclusion breaks the excluded source's continuity even if the alternative is unavailable.

Each report holds the native gate's return, query session, kind 3 and both words of the query time. Call the gate on the original receipt at exactly the selector's time. A required report passes only with return 1, the configured session, correct kind and matching time. Zero unused reports. Serialize all queries, selection and consumption against revocations. The reports contain no authentication and cannot establish their own provenance. See [the five-gate example](tests/handoff.py) and [the C caller](tests/caller.c).

| Retained words | Contents |
|---|---|
| 0–4 | Source (0 none, 1 A, 2 B), reason mask, bundle ID, generation, observation mode |
| 5–10 | Comparison (0 unavailable, 1 agree, 2 disagree, 4 inconclusive), lock, session, serial, last time |
| 11–15 | Configured gate sessions |
| 16–19 | Highest generations A and B, continuity flags A and B |
| 20–24 | Unresolved conflict, backup preference, waiting flag, agreement start time (meaningful while waiting) |

Reason bits combine and can describe an unused source. Bit numbers are zero-based. Use the return value for release.

| Bits | Meaning in ascending order |
|---|---|
| 0–5 | Locked, excessive gap, continuity failed A/B, interval invalid or too wide A/B |
| 6–11 | Definite disagreement, inconclusive, unresolved, waiting, external exclusion A/B |
| 12–17 | Failed A gyro, A acceleration, B gyro, B acceleration, required A aiding, required B aiding |

## Reproduce

Use the [pinned toolchain](../../vgc/README.md), Python 3 and a C++17 host compiler. From the repository root run

```sh
make -C verified/vsim/selection verify
```

The command rebuilds both native fixtures and proofs, checks the distribution against the linked instructions, runs mutation checks, replays the audit in a fresh Lean kernel, exercises the native code and compares the generated evidence. Allow several minutes. The output ELF at `verified/build/selection/selection.elf` has callable routines and no startup code. The selector and gate fixtures have separate address spaces. Recheck both routines in any new application link and firmware image. This package makes no change to Horizon's display or VGC.
