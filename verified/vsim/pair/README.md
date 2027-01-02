# VSIM bounded observation pairing

**Experimental native RV32 library · 0.1.0 · ABI 1**

A receiver can send position, velocity and time (PVT) separately from covariance (COV) for the same measurement. Passing a position to a consumer as soon as its covariance arrives can miss a duplicate that arrives a moment later. This collector waits until the caller confirms the entire arrival window is accounted for. It returns the **original two record IDs** or withholds the observation. It can track two overlapping measurements in fixed memory.

[Verification statement](ASSURANCE.md) · [C interface](vsim_pair.h) · [Native archive](dist/libvsimpair.a) · [Linked image](dist/pair.hex) · [Profile](profile.json) · [Build evidence](evidence.json)

This component stands upstream of the [VSIM use gate](../README.md). A delivered pair still needs the consumer's validity, timing and use checks. The pairing library issues no use receipt. The existing Horizon height experiment has no paired PVT/COV input and is unchanged.

## Protocol

Use one aligned, exclusively owned `VsimPair` for each receiver, boot and fixed mapping from satellite time to local time. Callers supply decoded data, the schedule and the completeness signal. All words are unsigned 32-bit integers. Local times are unsigned 64-bit microseconds, low word first. A key consists of receiver handle, boot, **expanded GPS week** and time of week in milliseconds, in the range 0 through 604,799,999.

1. Put the receiver and boot in `VP_RX_IN` and `VP_BOOT_IN`. Call `vsim_pair_init(&state)`. It returns zero and starts an empty history. Serialize all later calls. Preserve words 0–36 between them.
2. Write one event into words 37–45. Call `vsim_pair_step(&state)`. Read its return value and the output **before the next call**. Log the event, reason flags and both closing decisions. The library stores no audit log.
3. On `VP_LOCK`, withhold all outstanding observations. Discard pending work, investigate the contract failure and reinitialize only after establishing a trustworthy new session. Keep old packets and results out of the new session. Reset whenever the time mapping changes.

| Kind | Fields in addition to receiver, boot and kind | Effect |
|---|---|---|
| `VP_OPEN` | Week, time of week, mapped measurement time *t* | Reserve a slot before any record for this epoch. Keys and measurement times must strictly increase. Require *t* after the previous completeness mark and space for *t* + 250,000 µs without wrap. |
| `VP_PVT`, `VP_COV` | Week, time of week, arrival time, validity, record ID | Only validity 1 passes. Count every occurrence, including copies with identical IDs. Keep the original payload bound to its ID. Zero is a valid ID. |
| `VP_THROUGH` | Completeness time *w* | Assert that every arrival through *w* inclusive has been submitted. Process ties **before** this call. Close both live slots for which *w* ≥ *t* + 250,000 µs. Repeating a mark is allowed. |

Arrival order may differ from measurement order. A local timer alone cannot establish completeness if a queue still contains packets. Never advance a mark across a possible loss or an undrained queue. Without a suitable mark the slot remains pending. A missed schedule entry cannot be inferred from silence.

### Reading the result

The return equals `w[VP_MASK]`. Bit 0 selects slot A, bit 1 selects B. A set bit means one valid record of each kind arrived in the inclusive window, with no matching early record. A single invalid, duplicate or early record disqualifies that epoch. Later arrivals beyond the window cannot repair it or spoil an eligible pair.

For each base `i` in `{VP_A, VP_B}`, read `w[i + VP_CLOSED]`. Zero means no decision for that slot this call. One with a clear return bit means **withheld**. One with a set bit means **delivered**. Only then use `w[i + VP_PVT_ID]` and `w[i + VP_COV_ID]` with that slot's key and measured time. A return of 3 contains two deliveries. Process them by measurement time if order matters. A retired slot can be reused on the next open, so slot order can change.

| Context words | Contents |
|---|---|
| 0–3 | Delivery mask, reason mask, bound receiver and boot |
| 4–11 | Highest opened key and time with presence flag, completeness mark with presence flag |
| 12–23 and 24–35 | Live flag, week, time of week, measured time (2), PVT present and ID, COV present and ID, disqualified flag, closed pulse, delivered pulse |
| 36 | Sticky lock |
| 37–45 | Receiver, boot, kind, week, time of week, event time (2), validity, ID |
| 46–435 | Scratch. No contents need to survive between calls. |

`VP_REASON` describes the current event. Flags combine. For a closed epoch, inspect presence and `VP_BAD` separately. A missing record can withhold with reason zero. Use the event log for the underlying cause.

| Flag | Meaning |
|---|---|
| `VP_FOREIGN` | Receiver or boot differs. Ignore this event. |
| `VP_IGNORED` | An arrival is beyond the deadline or belongs to an older key without a live slot. Log it. |
| `VP_LOCK` | This instance is quarantined. No closures or deliveries until reset. |
| `VP_FULL` | Open with both slots live. Lock and preserve both pending entries. |
| `VP_ORDER` | Key or time order failed, opening behind or at a mark, or deadline overflow. Lock. |
| `VP_REGRESSION`, `VP_BREACH` | Completeness went backwards, or an arrival was at or before the prior inclusive mark. Lock even if the key has retired. |
| `VP_UNSCHEDULED`, `VP_METADATA` | A packet precedes the opening of a future key, or an event tag or time of week is invalid. Lock. |

## Why two slots

The [IMU example](https://github.com/jsmorph/imu/tree/f184377aaf8ab6288cc94a53ad41b8ed9545a82e) uses a 200 ms period and a 250 ms window. Two slots suffice if the maximum opening lead plus the delay in submitting the closing mark stays below 150 ms, with starts spaced by at least 200 ms. This keeps slot occupancy below two periods. Bursts of packets for an open key consume no additional slots. A burst of scheduled epochs can exhaust capacity. The period and drain bound must be justified for each deployment. This profile makes no universal timing claim.

## Reproduce

From the repository root use the [VGC toolchain](../../vgc/README.md), Git, Python 3 and Node.js with ES modules. The proof and target toolchain versions and reference blobs are in [evidence.json](evidence.json). The test host used Python 3.12.16 and Node.js 24.24.0. Use separate checkouts of LeanExe and IMU at the revisions shown there.

```sh
make -C verified/vsim/pair verify \
  IMU_DIR="$PWD/../imu" LEANEXE_DIR="$PWD/verified/.lake/packages/leanexe"
```

This builds and checks both routines, compares the distributed archive and Intel HEX bytes, rejects two modified routines, checks the C layout and executes a compiled C caller, runs the RV32 and scheduler tests and replays the proof dependencies in a fresh Lean kernel. It compares `verified/build/pair/evidence.json` with the checked-in copy. Allow time for symbolic execution and replay. The link at `verified/build/pair/pair.elf` is a callable fixture without startup code. Check a new final link at its actual addresses before applying the executable claim there.
