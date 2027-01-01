# Final approach geometry and executable comparisons

[Approach.h](../firmware/panel/Approach.h) calculates distance twice. The
lateral calculation drives sequencing. The vertical calculation drives path
altitude. They can disagree **on the same frame**. This experiment feeds one
geometric result into both decisions. All coordinates and histories below
are synthetic. The examples use the fork's unmodified panel calculations.

## Reproduce

From the repository root, run `make -C verified compare` for the committed
Wasm files against the C++ fixtures. Run `make -C verified parity` to generate
fresh bytes, verify each file, compare it byte for byte with its committed
copy, prove the composition below and replay the fixtures. See the
[toolchain notes](README.md#reproduce-the-checks). For the two rows bracketing
the jump, run this after either comparison.

```sh
verified/build/curve | awk '$1 == 1 && $2 == 0 && $3 == 90 && ($4 == 99 || $4 == 100) && $5 == 2 && $6 == 0'
```

The columns are direction, exit bearing, span, progress, radius, radial
offset in tenths of a nautical mile (NM), desired track, cross-track,
along-track distance to go, threshold distance and target altitude.

| Synthetic position | Panel result | Proposed requirement and Wasm result |
|---|---|---|
| 2 NM right turn through 90°, 9° past exit | −0.314 NM along, 0 NM to threshold, 50 ft | 0 NM to threshold, 50 ft |
| Same turn, 10° past exit | −0.349 NM along, **12.217 NM** to threshold, **3,940.43 ft** | −10° left, 0 NM to threshold, **50 ft** |
| Start of a 315° arc at radius 2 NM | −1.571 NM along, 10.996 NM to threshold | +315° left, 10.996 NM to threshold |
| Northbound straight leg, 4 NM before the fix, 3 NM east | 4 NM along but 5 NM to threshold and 1,642.18 ft if the course is inferred | With either course encoding, 4 NM and 1,323.744 ft |
| Join at the destination of the leg from (0,0) to (−8,−3) NM, aligned | Retains step 0 | Accepts the join to step 1 |

* **Arc wrap.** `Flyer::update` interprets more than 300° remaining as past
  the exit. `toThreshold` discards a sweep only above 350°. A 350° sweep is
  counted in full vertically and as −10° laterally. A 315° turn can satisfy
  the lateral completion test at entry. In 57,510 frames on both turn
  directions, the fixtures found 1,620 post-exit extra laps and 1,530
  negative lateral distances before the exit. These are grid counts, not
  occurrence rates. The fixture holds the last leg active to isolate its
  outputs. A procedure with a following step can sequence away earlier.
* **Inferred course.** A track-to-fix leg with `lineFromPrevious` has a
  well-defined line. When `s.course` is missing, the panel uses direct range
  for the first leg's vertical distance. Merely encoding the same course
  explicitly removes the extra 318.44 ft. This contradicts the stated aim
  in `toThreshold` to exclude wide-intercept distance. All 24 off-axis
  inferred-course cases in 56 frames showed the excess.
* **Joining.** Comparing a normalized projection against a separately
  rounded length loses 32 of 288 exact destination joins in 1,152 checks.
  Testing the signs at both ends retains the destination. In a second
  fixture a due-south fly-over advances 1 NM west of the fix, but stays
  on the old step 1 NM east at exactly the same latitude. With an exact
  south vector both give zero remaining and [fixAction](ROUTES.md#approaches)
  advances on both sides.
* **Offset threshold.** In 480 bent finals, 240 have an off-axis last fix.
  The panel attaches the sign of a projection to the entire Euclidean gap.
  With 1 NM lateral separation, changing the forward component from
  −0.001 NM to zero changes the target from 1,368.83 to 2,005.71 ft in
  one pair of cases. We chose the signed forward projection alone. Whether
  such a procedure should instead require another leg is an open design
  question.

## Try a final leg

Run as a Node ES module from `verified/`. Positions use [east, north] in NM,
headings clockwise from north. This [adapter](final.mjs) supplies bearings,
trigonometry, quantization, validation and units. It is outside the proof.

```js
import {readFileSync} from "node:fs";
import {openFinal} from "./final.mjs";
const path = openFinal(Object.fromEntries(["track","curve","radial","descent"]
  .map(k => [k,readFileSync("dist/"+k+".wasm")])));
const setup = {angle:3, groundKt:90, crossingFt:50};
console.log(path.straight({...setup, aircraft:[3,-4], from:[0,-7], threshold:[0,0]}));
const t = Math.PI/18;
console.log(path.arc({...setup, center:[0,0], from:[-2,0], threshold:[0,2],
  right:true, aircraft:[2*Math.sin(t),2*Math.cos(t)]}));
console.log(path.route({...setup, from:[0,-12], aircraft:[3,-6], threshold:[2,0],
  legs:[{to:[0,-4]}, {to:[2,-2], center:[2,-4], right:true}, {to:[2,0]}]}));
```

[Descent replay](checks/descent.mjs) runs the adapter over both straight
encodings, 212 consecutive arc positions, the 480 bent routes and 36 exact
joins between straight and curved legs. An additional 136,332 adapter
frames vary speed and radial error on turns of 5° to 358°, including
bearings across north. The tests check descent through the exit and
reject invalid inputs.
Supply the active leg first. The adapter computes each later leg from
its entry fix with the same code it uses when the leg becomes active.
Supply `finalCourse` for a threshold offset from the last fix. A standalone
straight result preserves signed distance, while the route clips each
completed leg to zero before accumulating.

## What is proved across files

[FinalPath.lean](checks/FinalPath.lean) proves `Horizon.FinalPath.artifact`
by decoding the committed [track](dist/track.wasm), [curve](dist/curve.wasm)
and [descent](dist/descent.wasm) files. For a final leg ending at the
threshold it relates actual calls in LeanExe's Wasm semantics, for arbitrary
host stores and all in-domain inputs.

* On a straight leg, the signed along-track output supplies the profile
  offset. On a turn, the signed angle supplies the arc length and that
  length supplies the profile. Both return crossing altitude at or past
  the endpoint as determined by the signed remainder.
* `Progress` relates **any two forward samples** on the same straight course
  or directed arc at fixed slope and crossing height. Speed and lateral
  error may change. Threshold distance and path altitude cannot increase.
  Altitude falls by at most 2 milli-ft per micro-NM of decrease in the
  reported distance, including rounding. The straight hypothesis orders
  the input dot products. The turn hypothesis orders directed bearings
  from entry up to the midpoint of the unused sector, including exit.
* `Handoff` relates both incoming leg types at an exact common fix to
  the same remaining list of leg lengths and signed threshold offset.
  Each contributes zero. Removing it preserves the accumulated length
  and the entire profile, including the invalid-route result. This
  assumes the suffix stays the same. Early turn anticipation, changes
  to a procedure and host construction of the suffix are outside it.
* Beyond the midpoint of the unused sector, an isolated bearing is ambiguous
  between approach to the start and departure from the end. The model chooses the closer
  endpoint and breaks ties toward the exit. It needs history to handle an
  entire lap, re-entry or progress across that cut. No global continuity
  over a full circle or across a procedure change is claimed.

## Geometry and units

Arguments are unsigned 64-bit words. Add each stated bias on input and
subtract it on output. Use 1 for right and 0 for left. Bearings are integer
millidegrees in [0,360000). One micro-NM is one millionth of a nautical mile.
The linked checks prove the exported names, types and call behavior for
the actual bytes. The C++ and Node comparisons are separate tests.

| Source specification | Wasm | File proof | Synthetic reference | Comparison |
|---|---|---|---|---|
| [Track](Horizon/Track.lean) | [track.wasm](dist/track.wasm) | [Track.lean](checks/Track.lean) | [Track.cpp](checks/Track.cpp) | [track.mjs](checks/track.mjs) |
| [Radial](Horizon/Radial.lean) | [radial.wasm](dist/radial.wasm) | [Radial.lean](checks/Radial.lean) | [Radial.cpp](checks/Radial.cpp) | [radial.mjs](checks/radial.mjs) |
| [Curve](Horizon/Curve.lean) | [curve.wasm](dist/curve.wasm) | [Curve.lean](checks/Curve.lean) | [Curve.cpp](checks/Curve.cpp) | [curve.mjs](checks/curve.mjs) |
| [Descent](Horizon/Descent.lean) | [descent.wasm](dist/descent.wasm) | [Descent.lean](checks/Descent.lean) | [Descent.cpp](checks/Descent.cpp) | [descent.mjs](checks/descent.mjs) |
| [Turns](Horizon/Turns.lean) | [turns.wasm](dist/turns.wasm) | [Turns.lean](checks/Turns.lean) | [Turns.cpp](checks/Turns.cpp) | [turns.mjs](checks/turns.mjs) |
| [Glidepath](Horizon/Glidepath.lean) | [glidepath.wasm](dist/glidepath.wasm) | [Glidepath.lean](checks/Glidepath.lean) | [Glidepath.cpp](checks/Glidepath.cpp) | [glidepath.mjs](checks/glidepath.mjs) |
| [Tiles](Horizon/Tiles.lean) | [tiles.wasm](dist/tiles.wasm) | [Tiles.lean](checks/Tiles.lean) | [Tiles.cpp](checks/Tiles.cpp) | [tiles.mjs](checks/tiles.mjs) |
| [AirData](Horizon/AirData.lean) | [airdata.wasm](dist/airdata.wasm) | [AirData.lean](checks/AirData.lean) | [AirData.cpp](checks/AirData.cpp) | [airdata.mjs](checks/airdata.mjs) |

* `trackLine(x,y,u,v)` takes displacement from fix to aircraft in micro-NM
  (±200 NM, bias 200000000) and east and north course components in parts
  per million (ppm, bias 1000000). Right offset and distance to go use
  units of 10⁻¹² NM with bias 400000000000000. [LineBounds](Horizon/LineBounds.lean)
  bounds each projection error by (|x| + |y|) / 2000000 in displacement
  units if each direction component is within half a ppm. In 3,528 lines
  the largest difference from panel floats was below 0.0001 NM.
* `joinAhead(cross,remaining,origin,length,course,track)` uses both signed
  along-track outputs, destination first. Require length ≥ 50000 micro-NM,
  position after the start and at or before the destination, at most 2.5 NM
  to either side and less than 90° of track error.
* `root32` gives the floor square root for every unsigned 64-bit input.
  `planarRange(x,y)` takes absolute components up to 2000000000 and floors
  the norm. The 5,329 local ranges differed by at most 0.00000334 NM.
  `windForward(tas,cross)` floors the square root of TAS² minus crosswind²
  for absolute crosswind below TAS, otherwise returns zero. TAS is at most
  2000000000. With tenths of knots and [windRate](SPEC.md), all 1,104
  availability decisions matched [Glide.h](../firmware/panel/Glide.h)
  and ground speeds agreed within 0.1 kt.
* `arcFrame(start,finish,radial,right,radius,actual)` uses radii up to
  200000000 micro-NM. It returns tangent, right offset (bias 200000000)
  and signed millidegrees remaining (bias 360000). Repeated endpoints
  denote zero span. `arcDistance(radius,left)` clips negative remainder
  and rounds to the nearest micro-NM using π ≈ 104348/33215.
  [ArcBounds](Horizon/ArcBounds.lean) proves an additional error of at
  most 0.64 micro-NM relative to real π for the supplied radius and angle.
  This excludes bearing, coordinate and radius quantization.
* `legLength` clips a signed straight remainder at zero and floors it to
  micro-NM. Fold `appendLeg` over nonnegative lengths in micro-NM. A missing leg or
  total over 2,000 NM propagates as 2000000001. `pathProfile` takes this
  sum, the final signed projection in track units, slope in micro-ft/NM
  up to 2000000000, ground speed up to 1000000 milliknots (40 kt floor)
  and crossing height in milli-ft biased by 65536000 (word ≤ 200000000).
  It returns threshold distance in micro-NM (bias 400000000, projection
  rounded down), altitude in the input encoding and positive descent
  rate in milli-ft/min. Invalid sums give a zero triple. `atMinimum`
  compares whole feet biased by 65536, zero missing, minimum word ≤ 200000.
  It includes decision altitude and uses a 20 ft allowance at minimum
  descent altitude. All 16 checks matched.

## Turns and holds

`turnLead` uses speed in milliknots (≤ 1000000, floor 60 kt), absolute
sine of course change and one plus cosine, both in ppm. The half-angle
ratio is capped at 120° of course change. `holdSize` takes speed, coded
length in micro-NM (≤ 200000000, zero for timed legs) and thousandths
of a minute (≤ 12000). It returns outbound length and width. `holdOut`
takes inbound course, right flag, the two inbound track words, length
and width. It returns reciprocal course and the two outbound track
words with bias 800000000000000.

All 3,249 lead distances and 7,776 outbound comparisons agreed within
0.000012 NM. At a hold fix on all nine starts, the first frame had phase
1 and outbound course 180° but `g.holding` was false. The next stationary
frame reported true. The panel sets the flag before entering the hold.
Derive the flag from the returned phase of [holdStep](ROUTES.md#approaches).
[Procedure sequencing](SEQUENCING.md) adds entry gates, phase-based
steering and display flags.

## Glidepath

`dotMargin` takes height in milli-ft (≤ 200000000), a fractional loss
from 0 to 1000000 ppm and a raise flag. Its output in billionths of a
foot has a 50 ft floor for raising, 40 ft for clearing. The host supplies
one minus the ratio of tangents for the lowered and nominal angles.
The replay lowers by 1.3 or 1 dot of 0.35° and clamps at zero.
`pathJump` detects changes strictly above 0.5 NM in biased threshold
distance. `pathWatch` takes age, capture flag, elapsed milliseconds
(< 2³²), validity, jump, height and shortfall in milli-ft, both margin
words and a divergence flag. Invalid input clears both outputs. A jump
starts a fresh history. The 150–1000 ft window includes both boundaries.
The age word is zero when idle, one plus elapsed time when pending and
2001 when active. This separates a start at tick zero from an idle timer.

Across 4,010 margins the largest difference was below 0.001 ft. Of
420 observations, two started their timer at tick zero and were still
clear on the panel at 2,000 ms. The panel raised at 2,001 ms.

## Terrain

`tileAddress(row,col,width)` wraps a nonnegative column modulo positive
width, gives 256 × 256 block indices, then the row-major offset. Add a
row width to a negative column in range first. `parentCell` halves row
and wrapped column for an even width. Fold `tileSample` from coarsest
to finest, starting with quality zero. State 2 supplies the tile word,
state 3 denotes known water, and other states defer to a coarser level.
Use signed 16-bit samples biased by 32768. Quality 2 is exact, 1 partial
and 0 unavailable. Water and unavailable can both have word 32769.
The proof covers arbitrary lists. All 4,096 synthetic lookups matched,
including 2,045 exact, 2,036 coarser and 15 missing results.

`retryChunk(state,failed,stamp,now)` only requests an empty slot, waiting
at least 2,000 ms after failure. The proof uses raw 32-bit ticks and a
separate failure bit, assuming elapsed time below 2³² ms. At tick 1000
[TerrainCard.h](../firmware/panel/TerrainCard.h) stores 1001 via
`millis() | 1`. At the same tick the unsigned elapsed time in
[Terrain.h](../firmware/panel/Terrain.h) becomes **4294967295**, so another
request is possible immediately. At 2,000 ms elapsed the stored age is
only 1,999. Of 36 fresh histories, three retried immediately and three
missed the deadline. [compare.sh](checks/compare.sh) extracts the original
cache and sample code and the card's failed-read branch. The fixture
uses a synthetic synchronous reader and clock. Real I/O, eviction policy,
concurrent schedules and dataset validity are outside this result.

## Wind and heading

[HeadingFusion.h](../firmware/panel/HeadingFusion.h) can initialize a
state that fails the next update's plausibility test. At 40 kt over the
ground with 160 kt airspeed, heading and track north, three identical
reports give active, inactive, active with a −120 kt north component.
A 20 kt ground report with no usable pod also triggers the pattern.
The experiment applies the 30 kt airspeed minimum and 100 kt wind
maximum at startup too. Across 1,008 epochs the panel admitted 70
initial states outside these limits. Every one alternated in this test.
This is a consistency requirement proposed for review.

* `seedSpeed(ground,pod,sigma)` assumes screened and aligned airborne
  data. Reject ground below 20 kt or track sigma above 15° (input in
  millidegrees). Use pod speed
  at or above 40 kt, otherwise ground. Speeds are in milliknots.
* `seedWind` takes ground and air speed (each ≤ 1000000) and one minus
  the cosine of their direction difference in ppm (≤ 2000000). Apply
  the law of cosines before rounding axes. An earlier implementation
  rounded each component first and sometimes rejected exactly 100 kt.
  With aligned directions the proof reduces the decision to the exact
  speed difference and airspeed minimum. The replay also checks 150
  integer triangles. Nonzero angles depend on supplied quantization.
* `windAxis` takes those speeds and the corresponding direction components
  in ppm biased by 1000000. It returns the nearest milliknot biased by
  2000000. `windUsable` checks a supplied airspeed and two already
  quantized components on that grid. Initial component differences
  were below 0.001 kt. A grid decision can differ from `seedWind` at a
  boundary, so the latter governs initialization.
* `headingSource` uses yaw availability, compass status, age and variance,
  the same GPS triple and an unresolved disagreement flag. Status 0 is
  missing, 1 excluded, 2 available. Require age below 60000 ms and use
  squared millidegrees for variance. The 576 source combinations matched.
  A separate first compass report at tick zero yielded estimate (2)
  instead of compass (3) on the panel with the same 75° heading.

The four-state wind filter update, measurement alignment and calibration,
geodetic and trigonometric conversions, procedure data decoding and
display integration still need separate specifications. These are
experimental file contracts and host tests. No device or flight performance
is inferred.
