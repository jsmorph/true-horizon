# Glide decision chain on the ESP32-P4

**Review scope.** These requirements apply to the experimental staged
`core-p4-glide` application. The [build record](evidence.json) gives the ELF
and application digests, each symbol's PC, byte count, exact bytes and
corresponding theorem. A new link requires a fresh check. No board was
flashed. These computations have no demonstrated operational approval.

## Executable guarantees

Every entry assumes a matching code image, entry PC, even return address
and the argument order in its declaration. Straight-line procedures satisfy
[Verified](Files.lean). Array routines satisfy [Checked](LoopFile.lean).
All preserve memory, device state and registers outside the RV32 caller
scratch set. Array inputs must be readable aligned ordinary memory with
the number of 32-bit words specified by the caller. The result is returned
in a0 or a0 and a1. For each name below the generated `GlideRV.<name>_file`
theorem checks the complete instructions including return.

### Scan control

| Symbol | Preconditions | Result for every admissible input |
| --- | --- | --- |
| [plan](More.lean) | Positive exclusive end, stride in thousandths of a nautical mile and loss rate in ft/NM. | The count is the greatest integer n with n × stride below the end and n × stride × rate ≤750,000,000. |
| [horizonEnd](TileProof.lean) | Start code in 0–20,000,000 and positive rate. | A positive distance is below the returned cutoff exactly when it is below 80 NM and remaining altitude is at least −400 ft. |
| [rayScan](ScanProof.lean) | Scan domain below. | Start at zero reach. Advance only at full reserve. A missing sample, floor violation or insufficient route clearance permanently freezes reach for that scan. |
| [fieldScan](ScanProof.lean) | Scan domain and arrival margin code. | Keep the first minimum of arrival and route margins, including its distance. A missing sample produces zero, reserved for unjudged fields. |

The scan domain uses the [point units](README.md) and applies the point
bounds to the final distance and loss product. Every earlier sample then
satisfies the same bounds. Samples are biased centifeet from 0 to 20,000,000
or the gap code 20,000,001. Distance begins at zero and increases by the
positive stride before each row. The [machine induction](Termination.lean)
proves exact termination in prefix length + 1 + n × (body length + 4) +
suffix length + 1 instructions. The empty case skips all reads. The fixed
count includes reads beyond a blocker. Those rows cannot restore reach.

### Numeric and terrain boundaries

| Symbol | Preconditions | Result for every admissible input |
| --- | --- | --- |
| [quant](QuantProof.lean) | Binary32 bits with stored exponent ≤144, integer scale 1–10,000 and a zero point. | Exact floor and ceiling of the represented value times the scale, rebased modulo 2³². Each endpoint is within one tick, including subnormals and negative zero. Signed interpretation requires a suitable bias and bounded value. |
| [cell](TileProof.lean) | Width 1–1,296,000, origin row ≤ half width and column ≤ width. Offsets are floored grid coordinates from −65,536 to 65,535. | Reject a top row without a southern neighbour. The column is in range and congruent to origin plus offset modulo width. |
| [vertex](TileProof.lean) | Valid cell and corner 0–3 in NW, NE, SW, SE order. | Return the exact 256 × 256 chunk address and an offset below 65,536 for that vertex, with longitude wrap. |
| [peak](TileProof.lean) | Four signed metre samples biased by 32,768 with low water bit, or 65,536 for missing coverage. | Take the greatest code and clear its water bit. Reject a gap or a peak below −19,812 m. Otherwise round metres upward to centifeet at exactly 125,000/381 and add the height bias. |

[The tile adapter](Sample.h) uses the four vertices at the requested
resolution. A loading chunk yields a gap. A confirmed absent chunk uses
the store's open-water convention. Cache validity and the mapping from
a physical location to local fractional grid offsets are additional
assumptions. [The grid proof](Coverage.lean) checks exact flooring of signed offsets and the input range for cell selection. The peak covers four samples only. It gives no assurance
about intervening obstructions or the accuracy of the terrain survey.

### Margins and alerts

| Symbol | Preconditions | Result for every admissible input |
| --- | --- | --- |
| [resolve](Scaling.lean) | Signed projection products, magnitude ≤100,000,000. | Divide by 10,000. Round headwind and crosswind magnitude up, tailwind down. The first word packs headwind in the upper half and tailwind in the lower half. The second carries crosswind. |
| [levels](Scaling.lean) | Margin code 1,800,000,000–2,400,000,000 and level 0–4,800,000. | Floor the margin to units of 1/16 ft. Independently convert the given level back to an exact code. Zero feet is level 1,600,000. The conversion preserves the nonnegative test. |
| [priority](Choice.lean) | Level in range, surface 0–2, length 0–3, incumbent and admitted flags. | Zero for a skipped row. Rank reachable rows first, then their 500 ft band capped at 3, surface, length and adjusted margin. Short rows compete by adjusted margin alone. The 250 ft incumbent credit affects band and tie breaking only after the raw reach test. |
| [bestScan](Selection.lean) | ≤65,535 keys. Panel limit 12. | First maximum at its original one-based index. Zero for empty or all skipped. |
| [settleChoice](Latches.lean) | One-based winner, incumbent and previous rival, their raw levels and millisecond timestamps. | Take an uncontested winner immediately. Switch from short to reachable immediately. Otherwise hold the incumbent until the same rival has persisted for 3,000 ms. Return the selected index and the timer action. |
| [thresholds](Filters.lean) | A level and the previous reached flag. | Enter reach at 100 ft and retain down to zero inclusive. Also return the 200 ft short-clear threshold. |
| [pace](Scaling.lean) | New and previous millisecond ticks, previous and current levels. | For startup return 3,000 ms and current level. Otherwise return the unsigned difference clipped to 200–5,000 ms and the previous level. |
| [filterStep](Filters.lean) | Previous filtered and raw levels, current raw level, rate code 0–131,072 and elapsed time 200–5,000 ms. | Apply the exact filter equations below. Remain in range. The filtered margin moves strictly toward a distinct input, never past it. |
| [hold](Latches.lean) | Active and timing bits, set and clear flags, two delays, epoch and current tick. | Start timing on the first desired observation. Cancel on interruption. Toggle at the first continuing observation reaching the limit. Report a rising edge once. |
| [projection](Filters.lean) | Filtered level, trend, horizon 0–240 whole seconds and updated short flag. | Request shrinking when currently nonnegative, trend below −1 ft/s, projected margin below zero and short inactive. Release at projected margin ≥300 ft. |
| [alert](Filters.lean) | Filtered margin and both latch signals. | Tight if below 300 ft or either latch is on. A short edge precedes a shrinking edge. Otherwise quiet. |

For elapsed time d in milliseconds, the filtered level takes a fraction
min(d, 3000)/3000 of the difference from the old level to the new input.
Round toward the input. Nearest rounding can leave a one-level deficit
invisible forever. The [progress theorem](Filters.lean) excludes that failure.
For trend in units of 1/64 ft/s, zero at 65,536, first decay toward zero
by d/15000 and round to nearest with ties up. Add 4/15 of the change in
raw margin levels, round to nearest and clip to 0–131,072. The first
reading initializes the filtered margin and sets trend to zero. The compiled controller
bounds elapsed time. The host rounds seconds to go upward after clipping.

Short sets below zero after 3 seconds and clears at 200 ft after 10.
Shrinking sets after 8 seconds and clears after 20. Durations are unsigned
32-bit differences. Timer interpretation assumes fewer than 2³² ms between
the relevant timestamps and valid, continuous observations. The proof
does not infer what happened between readings.

### What the combined results mean

- [Route](Route.lean) connects the planner to the array length, stride and
  rate. A field scans strictly before its rounded distance minus 0.250 NM.
  [Coverage](Coverage.lean) proves that a nonnegative returned field margin
  is equivalent to a nonnegative arrival margin and clearance at every
  planned route sample. Any gap forces zero code, which means unjudged.
- [Selection](Selection.lean) proves that if any admitted row is reachable,
  the winning row after the rival delay is reachable, even with incumbent
  credit. Admission, runway data and the mapping of identifiers to slots
  are supplied by the panel.
- [Panel](Panel.lean) gives the composed claim for a judged update. For
  a watched and a selected alternate field with executed route scans,
  the wind and height equations, limiting samples, ranking and latch
  rules hold simultaneously. A candidate other than 65,535 identifies
  that selected airport, has no sampled coverage gap and beats the
  filtered margin by at least 500 ft. [Dispatch](Dispatch.lean) reaches
  the specified event branch and updates the notice history. A separate
  theorem covers a judged update with no alternate.
- The [ranking and chooser callers](SELECTION.md) derive the settled slot and both identifier loads from the scan, table and clock words.
- The [terrain callers](TERRAIN.md) derive the planner, arrival and scan calls from the entry packet and array. The panel still supplies the sampled heights.
- The [linked controller](CONTROLLER.md) derives the watch and handoff from memory.
  The [judged update proof](OBSERVATION.md) derives the upstream calls on the supplied packets and checks their composition under explicit transfer hypotheses.
  The [call-site proofs](Sites.lean) cover individual jump instructions
  and the core returns. The traces do not prove that arbitrary execution
  of the compiled panel constructs those arguments, invokes every required
  routine in order or displays or announces its result.

### Error budget for reviewers

The [binary32 theorem](Accuracy.lean) treats the received bits as a rational
number, including signed zero and subnormals. A scale in 1–10,000, stored
exponent at most 144 and a rebased value in 0–4,294,967,295 suffice for
both endpoints to be adjacent or equal and enclose the input. Each endpoint
is less than one tick away. The [native nearest routine](Nearest.lean) rounds ties
away from zero with at most half a tick of error for stored exponent ≤143.
[The flight controller](PERFORMANCE.md) connects these exact conversions
to the linked wind and energy operations.

The [flight bound](Flight.lean) compares the arrival margin to the exact
rational evaluation with the **same discrete airspeeds, ratio, wind triangle,
turn angle and coefficients**. Use a common denominator for altitude,
elevation, distance, reserve, turn and acceleration debits and loss rate.
Floor the altitude and round the other terms upward. The computed margin
cannot exceed the ideal one. For rounded milli-NM d, loss rate V and
reserve R in feet, the maximum shortfall in feet is

```text
(4040 + 2 × (d + V) + min(d, 2000) + R) / 2000
```

[The route theorem](RouteError.lean) derives the same bound for the
returned minimum over arrival and **all** sampled rows. It requires a
known height at every planned distance. Each supplied centifoot code
must bound its reference height from above by at most one tick. It
uses the same sample distances, a 300 ft cap on interior reserve,
and the exact turn, acceleration and rate fractions built from the
discrete air model. No bound on the output or stability of the minimizing
index is assumed. The theorem excludes sampling and model error.

The 4,040 ticks allow for a centifoot at each height endpoint and one
foot for each energy debit. The remaining terms cover distance, rate and
reserve products. This is a worst-case bound. It excludes any error from
choosing the discrete performance model or wind triangle. In particular,
it gives no universal lower bound relative to actual gliding performance.

[Envelope](Envelope.lean) proves three additional implications.

- The decoded maximum bounds any weighted average of the four corners with
  nonnegative weights, including bilinear interpolation. This does not bound
  unsurveyed terrain.
- A cleared sample also covers an earlier position if its ground code bounds
  the ground there, start is a lower bound, and loss rate and reserve are
  upper bounds over the interval. No such ground premise is inferred from
  endpoints alone.
- A common one-sided error budget for **every** row transfers to the minimum
  even if the limiting location changes. A bound on arrival alone cannot
  justify a bound on the entire route.

The precision choices and the 250 ft ranking policy are experimental
requirements. Changes to any of them require review against intended
operating scenarios, independent data and the recorded counterexamples.
