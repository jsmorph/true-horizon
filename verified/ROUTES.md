# Route and sensor comparisons

Run `make -C verified compare` to replay the checked-in binaries against
the panel code. Run `make -C verified parity` to rebuild and prove the
extension files first. All inputs below are synthetic. The C++ reference
is the [fork point](https://github.com/yegors/true-horizon/tree/c05705e7812374ef033936d2d0329f3da4ddb393).
[PARITY.md](PARITY.md) covers the other comparisons and remaining gaps.

## What went wrong in the panel

|Reproduction|Panel result|Proposed requirement and verified result|
|---|---|---|
|Four course-to-altitude legs already satisfied, then a manual heading|The flyer selects step 4 while guidance names step 3. It commands 9° with the new target of 2,500 ft.|Step, course and target belong together. Step 4 gives 270° and 2,500 ft.|
|No coded missed leg, minimum 500 ft, past the missed point at 400 ft then climbing to 550 ft|The flyer starts the missed approach while the returned guidance still says it has not begun.|Publish the transition in the same frame and clear the final-only past-point flag.|
|Fifth crossing of one connected airspace at 5.7 nautical miles (NM)|The position test says inside, the route test says outside.|Classify by all crossings. The fifth interval spans 5.4 to 6 NM.|
|Glide from 4,000 ft, flat ground, loss 600 ft/NM, reserve 1,000 ft, 0.05 NM samples|The field at 5 NM has zero spare, while radial reach ends at 4.95 NM.|Equality suffices. Both calculations give 5 NM with integer sample distances.|

The first three disagree with the panel's own state or documented rules.
The fourth depends on a numerical boundary. Other cases below test explicit
model choices or numerical limits. None measures incident frequency.

## Approaches

[Rules](Horizon/Approach.lean) · [file proof](checks/Approach.lean) ·
[approach.wasm](dist/approach.wasm) · [panel fixture](checks/Approach.cpp) ·
[replay](checks/approach.mjs)

In [Approach.h](../firmware/panel/Approach.h), `Flyer::update` permits
four passes. The fourth can advance the active index after computing
lateral guidance. Then `vertical` reads the new index. All 60 chains with
four or more satisfied legs among 63 chains reproduced mixed output.
The fixture uses step numbers starting at zero, while the executable uses
positive IDs. The file theorem covers a right fold over any nonempty list
of prepared leg frames. It selects the first unfinished row, or the final
row when all are done. A host must prepare each row at the same epoch with
the correct geometry, entry state, lead and constraints.

The missed-point code sets the returned flag before detecting a climb.
With no coded successor it leaves the loop before refreshing guidance.
Of 36 frames, three had stale missed state and ten had stale past-point
state. These counts overlap. Separate tests matched 130 leg decisions,
72 hold transitions and 81 target selections.

Use 0/1 for flags, milli-NM for distances and feet plus 65,536 for
altitudes. Zero means missing. Keep encoded altitudes at most 200,000.

* `fixAction` takes remaining distance clipped at zero, distance to fix,
  lead, fly-over flag and missed-point flag. Results 0, 1 and 2 mean
  continue, advance and steer to the fix. Evaluate a crossed missed point
  separately. `courseDone` handles climb, intercept, manual and arc as
  kinds 1–4. Use tenths of a degree for intercept angle and absolute
  cross-track distance for offset.
* `holdStep` takes phase (entry, outbound, inbound as 0–2), completed-lap
  flag, start, turn and crossing events, termination rule, altitude and
  target. Rules 0–2 mean indefinite, one lap and altitude. Clear hold
  state on exit. `missedPoint` takes active, past, previous low, current
  altitude and minimum. It returns active, past on final and updated low.
  A rise of 150 ft or more or exceeding the minimum by over 100 ft triggers
  the automatic transition.
* `approachTarget` takes missed and final flags, current floor, minimum,
  highest remaining floor, inferred crossing height and prior target.
  Supply the inferred height only for an applicable final fix.
  `resolveLeg` takes completion, ID, course, target and the next result
  triple. Use a zero triple at the end. [FINAL.md](FINAL.md) covers path geometry and outbound
  holds. [Procedure sequencing](SEQUENCING.md) adds explicit go-around
  and hold entry. Autopilot coupling remains outside the proof.

## Geometry

[Integer rules](Horizon/Spatial.lean) · [real error bound](Horizon/Geodesy.lean) ·
[file proof](checks/Spatial.lean) · [spatial.wasm](dist/spatial.wasm) ·
[panel fixture](checks/Spatial.cpp) · [replay](checks/spatial.mjs)

In [Airspace.h](../firmware/panel/Airspace.h), `passage` retains the first
eight cuts and stores four intervals. Its comment promises to combine the
remainder. On a northbound route through one comb-shaped ring with five
teeth, latitude 0.095° and longitude 0° lie halfway through the fifth
tooth. The point test agrees. The route result drops that tooth entirely.
Across rings of one through ten teeth, 21 of 120 interior or exterior
queries were false negatives in the route result.

A separate precision case uses a triangle with vertices in (longitude,
latitude) microdegrees of (−2565, −2566), (2566, 2567), (−5130, 0).
At the equator the first edge crosses 1/5133 microdegree east of the
origin. The panel's single-precision point test misses the origin.
This is a tiny boundary effect, unlike the lost interval above.

* `edgeParity` folds over any list of edges with initial parity zero.
  Pass both endpoints, query point and prior parity. Use one translated
  planar coordinate system with all components in [0, 360000000].
  The rule counts strictly rightward crossings with lower endpoint
  included and upper excluded. `rayCut` accepts endpoints in ascending
  vertical order and query height. It returns the exact crossing numerator
  and denominator, with zero denominator for no cut. Use full precision
  for comparison. Building the rings, projecting the path and sorting the
  crossings remain host responsibilities.
* `lonDelta` and `lonApply` use microdegrees with biases 180° for positions
  and 360° for differences. The shortest change is at most 180° in magnitude
  and the inverse yields the requested longitude modulo 360° in [−180°,180°).
  The panel's plane-to-earth round trip across the date line produces
  ±180.1° for the opposite ±179.9°. These represent the same positions
  modulo a turn but can fail range checks.
* `chord2` computes squared distance between two 3D vectors. Encode each
  unit-vector component as the nearest integer to 10⁷ times one plus the
  component, in [0, 20000000]. The real chord length differs by at most
  two grid units given half-unit input errors. This bound concerns the
  chord. On 2,401 endpoint pairs including poles and antipodes, host
  conversion to spherical arc length differed from `directLeg` by at most
  0.000457 NM. Near antipodes the replay uses the supplementary angle
  to the negated endpoint. The trigonometry, radius and bearing remain
  outside this theorem.

## Terrain

[Rules](Horizon/Sampling.lean) · [file proof](checks/Sampling.lean) ·
[sampling.wasm](dist/sampling.wasm) · [panel fixture](checks/Sampling.cpp) ·
[replay](checks/sampling.mjs)

At latitude 40.020000°, longitude 0°, the level-zero row is exactly
59,976 on the decimal grid. [Terrain.h](../firmware/panel/Terrain.h)
computes 59975.99999999999 before flooring. With a synthetic 1,000 m
peak at row 59,977, column 216,000 and zeros elsewhere, the panel's
four-corner maximum is 0 m. The integer grid selects rows 59,976 and
59,977, so its maximum is 1,000 m. Both sides agree one microdegree
north and south. The disagreement depends on adopting the exact
decimal grid and assigning a grid line to the cell south or east of it.
This fixture tests a cell maximum, not the interpolated height at the query point.

* At level k from 0 through 7 with base spacing 3 arcseconds, use
  `s = 2500 * 2^k`. Call `gridCell(d,s)` for microdegrees south of 90° N
  and east of 180° W. It returns quotient and remainder of `3*d` by s.
  Wrap columns and supply valid rows in the host.
* Bias the signed 16-bit stored words by 32,768. Supply northwest,
  northeast, southwest and southeast in order. The low bit is water.
  `sampleCell` also takes row and column remainders and s. Divide both
  outputs by s², then subtract 32,768 from height in metres.
  `peakCell` returns biased maximum even height and the all-water flag.
  Across 512 cells the peak and wet flags matched, height differed by
  less than 0.00054 m and water fraction by less than 0.000000071.
  [compare.sh](checks/compare.sh) extracts the panel's three unmodified
  functions and substitutes a synthetic sample provider. [Tile selection](FINAL.md#terrain)
  covers cache misses and coarser fallback. Tile validity and obstacle
  coverage remain outside.

## Glide

[Rules](Horizon/Range.lean) · [file proof](checks/Range.lean) ·
[range.wasm](dist/range.wasm) · [panel fixture](checks/Range.cpp) ·
[replay](checks/range.mjs)

[Glide.h](../firmware/panel/Glide.h) repeatedly adds a float step.
At exactly 600 ft/NM the 100th nominal 0.05 NM sample exceeds 5 NM
slightly. `reachAlong` omits the point even though `spareTo` gives the
field there zero spare. With integer distances, steps of 50, 100, 125
and 250 milli-NM all reach 5 NM. Seven of 60 fully known test profiles
lost one sample in the panel. Another 20 profiles have missing terrain
at 2 NM. The panel substitutes sea level for a radial and skips the point
for a field, with partial coverage tracked separately. Here a confirmed
radial stops at the gap. That last difference is a proposed policy.

* `landField(flags,runway)` excludes water types and lengths below 15
  hundreds of feet. `countNear` counts eligible sites with smaller distance
  key or equal key and smaller ID, saturating at 12. Start at zero for each
  eligible candidate. Retain ranks 0–11. Use unique IDs in table order for
  stable ties. The file proof covers an arbitrary comparison list. Testing
  all pairs is a reference implementation. The panel's indexed search
  remains separate. [compare.sh](checks/compare.sh) compiles the original
  nearest-airport routines against a synthetic table.
* All 32 tables matched using the panel metric. At 89.9° N, 0° with
  eleven colocated nearer sites, the panel fills the last slot with
  89.65° N, 0° instead of 89.9° N, 180°. Its own `directLeg` puts these
  at 15.0101 and 12.0081 NM respectively. Chord ranking selects the latter.
  This is a stress case for the flat-earth approximation.
* `glidePoint` takes start height, loss rate, distance, ground height,
  reserve, field flag and known flag. Heights use hundredths of a foot
  biased by 6,553,600, encoded maximum 20,000,000. Loss uses hundredths
  of a foot per NM up to 5,000,000. Reserve uses unbiased hundredths up
  to 500,000. Distances use milli-NM up to 80,000. Supply the post-turn
  start and wind-adjusted loss. Arrival reserve tapers over 2 NM.
  En-route need caps at 300 ft. Subtract 10¹² and divide by 200,000 to
  recover margin in feet. Ignore the margin on unknown ground.
* Status 0 blocks, 1 allows overflight, 2 meets arrival reserve and 3
  means unknown. `rayReach(status,distance,tail)` folds back from zero.
  For samples ordered near to far the proof gives the greatest qualifying
  distance before the first blocker or gap. The host chooses spacing,
  takes the minimum field margin over applicable samples, and handles
  field exclusions. `smoothRay` takes the previous, current and next
  raw reaches, weighting the center twice and clipping to the center.
  All 96 bearings matched after flooring to milli-NM.

## Heading

[Rules](Horizon/Offset.lean) · [file proof](checks/Offset.lean) ·
[offset.wasm](dist/offset.wasm) · [panel fixture](checks/Offset.cpp) ·
[replay](checks/offset.mjs)

For a prior variance of 8,100 degrees squared and measurement variance of
0.0001 degrees squared with no innovation, the scalar gain in
[HeadingFusion.h](../firmware/panel/HeadingFusion.h) rounds to 1.
The reported posterior variance becomes zero. Using the equivalent
product-over-sum formula preserves a positive numerator, and outward
rounding gives 0.0001 degrees squared. This tests the numerical limits of
`Offset::update`. It does not establish that routine sensor inputs reach
this combination.

Use squared millidegrees and seconds for covariance. Write p for offset
variance, c for cross covariance and u for drift variance. Require
0 ≤ c, c² ≤ pu, p ≤ 10¹⁰, c ≤ 2×10⁷, u ≤ 10⁶. Recheck bounds when
feeding back state.

* `predictCov(p,c,u,q,t)` takes process variance q up to 10⁹ and elapsed
  milliseconds t up to 10,000. Its three numerators have denominators
  1,000,000, 1,000 and 2,000 respectively. The drift noise rate follows
  the panel. The proof preserves positive semidefiniteness.
* For an accepted measurement with variance 0 < r ≤ 5×10⁸,
  `updateCov(p,c,u,r,learn)` gives numerators pr, cr and
  (p+r)u minus c² when learning drift, or (p+r)u otherwise.
  All three share denominator p+r. `roundCov` takes three numerators
  then their three denominators. It rounds diagonals up and cross covariance
  down. The file's two-call feedback theorem proves nonzero posterior
  offset variance for positive prior and observation variance and a
  nonnegative determinant after rounding. For the full domain preserve
  unsigned i64 values with BigInt. The convenience JS adapter rejects
  outputs above the safe integer limit.
* `driftRate` takes rate in millidegrees per second plus 500, residual
  magnitude up to 180,000 millidegrees, negative flag, c, p+r and learn
  flag. It applies the truncated gain correction and limits the result to
  ±500 millidegrees per second. The replay also calls `correctHeading`
  from [sensors.wasm](dist/sensors.wasm). All 648 gate decisions matched,
  420 accepted and 228 rejected. Across three 120-frame histories, maximum
  differences were 0.01155° in heading and 0.00680°/s in drift. These are
  measured differences. The host propagates the angle and supplies residuals,
  reference choices and noise estimates. See [AirData](FINAL.md#wind-and-heading)
  for startup and source labeling. The four-state wind filter updates,
  compass calibration and full sensor fusion equivalence remain open.
