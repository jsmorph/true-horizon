# Executable comparisons with the panel

For a quick replay of the twenty-four additional binaries, run
`make -C verified compare` from the repository root with Node 22+, a
C++17 compiler, awk, sed and Bash. This uses the checked-in files and runs no Lean
build. To rebuild and prove the same files, run `make -C verified parity`.
It checks the file contracts, compares fresh bytes with `dist/`, then
runs the same synthetic histories. The C++ programs use the
[original headers](../firmware/panel/) at the fork base
[`c05705e`](https://github.com/yegors/true-horizon/tree/c05705e7812374ef033936d2d0329f3da4ddb393).
[ROUTES.md](ROUTES.md) describes how two fixtures isolate functions from those
headers. [FINAL.md](FINAL.md) covers the path, wind and tile comparisons,
including the failed-read fixture. [SEQUENCING.md](SEQUENCING.md) covers
turn anticipation and mixed procedures. The tests pin specific differences so a
firmware fix prompts review.
`make -C verified check` also checks the base module, source axioms and IMU bridge.

## Where the comparison stands

|Area|Covered in the verified modules|Still outside the comparison or proof|
|---|---|---|
|Airports and performance|[Chooser, altitude, escape and profile calculations](SPEC.md), [eligibility and nearest 12](ROUTES.md#glide)|Survey data, indexed search, aircraft model accuracy and integration|
|Traffic|[Flight state and alert persistence](#flight-state-and-traffic-persistence), [encounters](#traffic-geometry-and-advisory-time)|Receiver filtering, ownship identification, geodesy, track selection and speech|
|Alerting|[Condition timers, recovery and priority](#cautions-recovery-and-display-order)|Remaining condition detectors, advisory rotation and voice queue|
|Terrain and glide|[Arrival and recovery](#arrival-and-terrain-clearance), [energy and coverage](SPEC.md), [sampling](ROUTES.md#terrain), [radials](ROUTES.md#glide) and [fallback](FINAL.md#terrain)|Storage I/O and concurrency, obstacle completeness, turns in wind, sample generation and worker scheduling|
|Guidance|[Flight director commands](#flight-director-commands), [leg, minimums and airspace kernels](SPEC.md), [leg decisions](ROUTES.md#approaches), [geometry](ROUTES.md#geometry), [final approach](FINAL.md) and [procedure sequencing](SEQUENCING.md)|Pack normalization, bearing inputs, host state updates, polygon assembly and continuous control|
|Sensors|[Heading and IMU health](#heading-outliers-taxi-and-imu-health), [fusion bridge and projection](SPEC.md), [drift and covariance](ROUTES.md#heading), [wind and source selection](FINAL.md#wind-and-heading)|Full sensor fusion equivalence, calibration, wind filter updates, noise inputs and real sensor error|

The strongest counterexamples are the [120° jump](#a-first-outlier-changes-the-displayed-heading-by-120),
[zero-time waits](#confirmed-time-arithmetic-defects) and
[pass-distance rounding](#exact-boundary-errors-in-the-panel-formula).
Timing and threshold rules are relative to the cited source and requirements.
The two alternative policies for contact and alert order are kept separate.

Proofs cover the modeled Wasm calls on the stated domains. Host data preparation,
C++ execution, JS sequencing, sensor interpretation, hardware and the choice of
requirements remain outside that proof. Examples are synthetic calls to the
components. Reaching the same case on a live device is a separate question.

## Flight state and traffic persistence

[Source and invariants](Horizon/Phase.lean) · [file theorem](checks/Phase.lean) ·
[phase.wasm](dist/phase.wasm) · [C++](checks/Phase.cpp) · [replay](checks/phase.mjs)

Use unsigned i64 words and 0/1 flags. Call `tick32(previous,now)` on raw ms
ticks less than one full 32-bit period apart. The elapsed-time proof allows
any number of prior wraps. Start with zero elapsed and zero state.

* Call `watch(phase,age,dt,positive)` per tracked aircraft, retaining the pair.
  Phase 1 times an uninterrupted positive run, 2 holds the alert and counts
  time since the last positive sample. Reset for a new, invalid or inhibited
  track. The input interval is in ms. The invariant and exact activation,
  retention, age and release rules are proved for every step.
* The four air/ground calls take the previous flight state (0 unknown,
  1 ground, 2 airborne). Encode available speed in tenths of a knot plus one,
  AGL in whole feet clipped at zero plus one, missing as zero. The flying
  threshold is unshifted in tenths of a knot, 50 through 3000.
  `fastEnough(state,ias,gs,height,threshold)` supplies the speed predicate.
  `blindRun(counter,dt,fast,height)` returns zero for no run or one plus
  elapsed ms capped at 10001. Pass this **new** count to
  `evidence(state,ias,gs,height,fast,counter)`. Feed the result to
  `confirmFlight(state,candidate,age,dt,seen)`. Retain its three outputs,
  in order. Candidate age is below 1000 ms. Initial classification is
  immediate on decisive evidence. A change of known state takes one second.

### Confirmed time arithmetic defects

|First call at tick 0|Panel result|Verified result and requirement|
|---|---|---|
|`traffic::Aircraft::judged(true,0)`|Alerted immediately|Qualifying, age 0. [TFC-009](../docs/systems/traffic.md) requires one second.|
|`AirGround::update(60,NAN,NAN,0)` from unknown|Airborne immediately|Unknown. [ALR-215](../docs/systems/alerting.md) requires ten seconds at speed with no height.|

Both [Traffic.h](../firmware/panel/Traffic.h) and
[PanelAlerts.h](../firmware/panel/PanelAlerts.h) substitute 1 for a zero
start tick. Unsigned subtraction then gives 4,294,967,295 ms on that very
call. Starting at 1 ms gives the expected waits. Zero can also occur at wrap.
`Behavior.first` checks the corresponding first decisions on the decoded file.

### Requirements to confirm

* ALR-214 says **over** 25 kt. With missing IAS, 25 kt GS and 201 ft
  AGL from unknown, the panel's inclusive comparison declares flight. We
  chose strict comparison. At 26 kt both declare flight.
* TFC-009 says held for a second. For positive, negative, positive at
  1000, 1500, 2000 ms the panel alerts. So does the base module's
  compatibility function `trafficLatch`. Here an observed negative cancels
  qualification. An unobserved gap up to 1500 ms still counts. A positive
  after 4000 ms of silence starts a new run even if previously active.
  The panel retains an existing alert if no negative observation expired it.
  These are choices about intermittent evidence.

## Traffic geometry and advisory time

[Definitions](Horizon/Encounter.lean) · [continuous-time proof](Horizon/Geometry.lean) ·
[file theorem](checks/Encounter.lean) · [encounter.wasm](dist/encounter.wasm) ·
[C++](checks/Encounter.cpp) · [replay](checks/encounter.mjs)

* `metrics(|N|,|E|,|VN|,|VE|,closingN,closingE)` takes centi-NM
  (≤ 7000 per axis), knots (≤ 2000 per axis) and two flags for strictly
  negative position × velocity. It returns squared range r, clipped closure
  c = max(0, −position · velocity), and squared speed v. All three fit the
  base traffic bounds. `lowLimits(aglKnown,aglFt,gsKt)` chooses low limits
  at or below 2000 ft, or below 120 kt when AGL is unavailable.
* `closest(r,c,v)` returns (36c, rv − c², v), the numerators of time in
  seconds and squared miss in centi-NM², then their common denominator.
  Zero denominator means relative speed ≤ 5 kt. The miss theorem assumes
  physically consistent inputs (c² ≤ rv). `closest_minimum` completes the
  square over real time.
* `advisoryTime(low,known,r,c,v,height,rate)` returns a flag and the
  **modified tau** as a fraction of seconds, 0/1 on rejection or inside the
  radius. Height is absolute separation in ft and rate is nonnegative
  vertical closure in ft/min, each ≤ 1,000,000. It uses the existing
  [traffic specification](Horizon/Traffic.lean), including the strict
  time test and inclusive miss threshold.
* `reaches(r,c,v,d,t)` gives horizontal contact at any **real** time from
  0 through t seconds inclusive, for squared radius d ≤ 10000 centi-NM²
  and t ≤ 60. The file theorem connects the calculation to an existential
  over the range polynomial. `contact_vectors` relates that polynomial to
  the sum of squares of the two signed coordinates, including receding
  motion. This alternative has no vertical test or alert persistence.
  Both traffic functions use r,c ≤ 100,000,000 and v ≤ 10,000,000.

### Exact boundary errors in the panel formula

[TFC-008](../docs/systems/traffic.md) excludes a pass **more than** the
specified distance away. Use equal heights and constant relative velocity.
Both input positions are exactly representable in binary32.

|Limits|Position N,E (NM)|Velocity N,E (kt)|Exact miss|Panel modified-tau result|Exact modified-tau result|
|---|---|---|---|---|---|
|High|(1, 2.75)|(−264, −315)|1 NM|Rejected|Accepted|
|Low|(0.5, 1.25)|(−700, −735)|0.5 NM|Rejected|Accepted|

In the first case the panel's own `closest` returns about 0.99999994 NM.
The subtraction in `threatSeconds` rounds the squared miss above 1.
The decoded program's `passEdge` example gives 1,689,210,000 / 168,921
= 10,000 centi-NM² exactly and 2,973,600 / 113,025 < 30 seconds.
These are errors relative to the panel's stated modified-tau filter.
Neither path enters the smaller 0.55 or 0.2 NM radius.

### Time to entry and modified tau differ

[TFC-007](../docs/systems/traffic.md) and the comment above
[`threatSeconds`](../firmware/panel/Traffic.h) describe entry. With high
limits, equal heights, 1.25 NM range and 120 kt directly inbound, entry
at 0.55 NM takes exactly 21 seconds. Modified tau is 30.24 seconds,
so the panel rejects the encounter. The file theorem's `exampleCalls`
proves both the rejection and the closed-window answers at 20 and 21 s.
At 1 NM the panel reports 20.925 s for an entry in 13.5 s.
These questions also differ on crossing tracks. The replay reports both
directions of disagreement, including strict versus inclusive time boundaries.
Choosing which policy should raise an alert requires a requirements decision.

## Cautions, recovery and display order

[Definitions](Horizon/Alerts.lean) · [file theorem](checks/Alerts.lean) ·
[alerts.wasm](dist/alerts.wasm) · [C++](checks/Alerts.cpp) · [replay](checks/alerts.mjs)

`qualify(old,dt,valid,value,trip,clear,instant,delay)` uses ms, a positive
magnitude and the following thresholds. Output 0 means idle, otherwise one
plus accumulated ms up to delay + 1 (active). Start at 0, use dt < 2³²,
delay ≤ 10000, and keep the thresholds fixed during a run. Trip and clear
comparisons are strict. Instant is inclusive and zero disables it.

|Input magnitude|Trip|Clear|Instant|Delay (ms)|
|---|---:|---:|---:|---:|
|Absolute bank, degrees|45|42|50|1000|
|Pitch up, degrees|25|23|30|1000|
|Pitch down, degrees|10|8|15|1000|
|Step deficit, ft|100|50|0|2000|
|Altitude hold error, ft|200|150|0|0|
|Extreme bank, degrees|60|58|0|0|
|Steep bank, degrees|30|20|0|0|
|Nose high, degrees|30|28|0|0|
|Nose low, degrees|20|18|0|0|
|Absolute pitch, degrees|80|75|0|0|

`recovery(bank,right,high,vertical,limit,low,steep,previous)` uses the last
five switches, absolute bank in degrees and the previous recovery code.
It returns 0 or the 1-based recovery row (5 to 9) of
[`alertSpecs`](../firmware/panel/PanelAlerts.h). Multiply by 10 before
merging with live causes. `prefer(a,b)` picks the lower nonzero key.
`API.votes` proves that an arbitrary list of actual calls picks a member
of minimum active rank, with zero exactly when none is active.

`flightCaution(early,step,high,bank,low,hold)` uses the first five switches.
`displayCause(live,old,eligible,age)` applies the same order during retention.
Use ten times the one-based table position through TERRAIN N/A, 360 for a
carried ground caution, zero for absence. Withdraw eligibility at landing
or loss of the subject. Age is ms since the displayed cause changed.
Keep policies fixed for each history. The caller supplies active causes,
age and eligibility. Voice, warning-to-warning smoothing and advisory
rotation are separate.

### Priority conflict with a concrete requirement

[ALR-027](../docs/systems/alerting.md) specifies table order, with BANK
ANGLE before ALTITUDE. The panel's live `decide` promotes step-down
ALTITUDE over TRAFFIC and BANK ANGLE, while `keepUp` ranks it as ordinary
ALTITUDE. At t=0 start 170 ft below a step. At 2 s the step qualifies.
Use 50° bank from the specified time through just before 2.6 s.

|Bank begins|Panel at 2.5 s|Table order|Early step order|
|---|---|---|---|
|1.5 s|BANK ANGLE|BANK ANGLE|ALTITUDE|
|2.0 s|ALTITUDE|BANK ANGLE|ALTITUDE|
|2.1 s|ALTITUDE|BANK ANGLE|ALTITUDE|

The simultaneous case contradicts ALR-027 as written. The same two
detectors are active in each row. The table interpretation uses key 285
for the step and 290 for hold deviation. The competing early-step
interpretation uses 175, consistent with the live code and the original
four-cause `live` experiment. The file proves the higher priority wins
for **every** retained age under either ordering.

A separate test starts a 46° bank at 0 ms relative time, removes the
pitch sample at 500 ms and restores it at 1000 ms. The panel raises BANK
ANGLE at 1000 ms because short-circuiting skips the timer reset. The
verified interpretation requires uninterrupted valid observations and
raises it at 2000 ms. The same difference occurs at 26° up and 11° down.
This choice depends on how a missing sample is meant to affect the dwell.

## Arrival and terrain clearance

[Definitions](Horizon/Clearance.lean) · [file theorem](checks/Clearance.lean) ·
[clearance.wasm](dist/clearance.wasm) · [C++](checks/Clearance.cpp) · [replay](checks/clearance.mjs)

* `ceiling5(d)` is the arrival ceiling in fifths of a foot for range in
  centi-NM. `arriving(known,d,h,angle,held,inbound)` uses whole ft above
  the threshold clipped at 0 (≤ 1,000,000) and tenths of a degree off
  bearing. The inbound override bypasses the closure test only.
* `floor42(d)` returns availability and the exact interpolated premature
  descent floor in 1/42 ft on the centi-NM grid. The interval is closed
  from 0.50 to 15 NM. The proof checks both segments at shared endpoints.
* `buffers(phase,down,held)` returns caution, warning and imminent margins
  in 0.1 mm. Phases are 0 cruise, 1 landing, 2 takeoff. Use `margins` in
  the base module for descent hysteresis. Held means a warning already
  active. It adds 15 m to the imminent margin.
* `recoveryHeight(margin,sink,lead)` returns a numerator in ft with
  denominator 14945334600. Bounds are 762000 margin units, 30000 ft/min
  down and 6 s. For premature descent loss use zero margin and 2 s.
  The `pair` file proof connects both output margins to the two level-off
  heights based on 0.25 g and the respective reaction times.
* `pullGain(delta,t,lead)` returns additional gain above continuing at
  the initial vertical speed, in cm scaled by 313812800. Supply the
  nonnegative increase in vertical rate to reach the climb target in cm/s
  (≤ 20000), and whole seconds through 80. The proof distinguishes the
  delay, constant acceleration and final constant rate. As in
  [TerrainClearance.h](../firmware/panel/TerrainClearance.h), the replay
  uses a six-degree target. Tangent and quantization of that target are
  outside the proof. Each interval of one second at a 0.005 m/s rounding
  error can contribute at most 0.005 m to the final difference.

## Flight director commands

[Definitions](Horizon/Director.lean) · [file theorem](checks/Director.lean) ·
[director.wasm](dist/director.wasm) · [C++](checks/Director.cpp) · [replay](checks/director.mjs)

The replay calls [FlightDirector::update](../firmware/panel/FlightDirector.h)
on each synthetic frame. The file theorem feeds the actual NAV call into
the bank command, including the turn-direction rule near a reversal.

* `navTurn(desired,track,cross)` takes tracks in tenths of a degree in
  [0,3600) and right-positive cross-track in centi-NM biased by 1000
  (0–2000). Intercept is limited to 45°. The shortest signed turn uses
  a +3600 bias in tenths of a degree. A half turn keeps its original sign.
* `bankStep(turn,old,cap,ticks)` takes the previous target with the same
  bias (1800–5400), a bank cap up to 250 tenths and 50 ms ticks. It limits
  the change to 6°/s over at most half a second. The tests exercise the
  default 20° cap. Computing a cap from true airspeed is a host operation.
* `captureAlt(flc,remaining,rate)` takes whole ft remaining (≤ 100000).
  For VS use the selected magnitude in ft/min. For level change use the
  current rate toward the altitude clipped at zero. A level-change capture
  uses at least 200 ft/min for the test. `altitudeRate(remaining,cap)`
  calculates a magnitude under the hold limit. The host restores direction.
* `vsRate(up,rate,above)` takes selected magnitude (≤ 2000 ft/min) and
  aircraft height above reference in ft biased by 5000 (0–10000). Output
  is half ft/min biased by 10000. `pathRate(nominal,below)` uses nominal
  ft/min biased by 5000 (600–10000) and the path height **minus** aircraft
  height biased by 5000 (0–10000). Subtract 5000 from the output in ft/min.

The C++ and Wasm results agree in 4536 NAV frames within 0.0002° and
exactly in 1560 VS/FLC and 54 glidepath rate frames. These are one-step
commands. They exclude the aircraft response and pitch smoothing. In a
shared example the selected altitude is 600 ft higher and the selected
rate is 100 ft/min up. At 201 ft above the reference path the correction
is −300 ft/min. Both command −200 ft/min. Whether path recapture should
reverse the direction is a separate requirement to decide.

## Heading outliers, taxi and IMU health

[Definitions](Horizon/Sensors.lean) · [file theorem](checks/Sensors.lean) ·
[sensors.wasm](dist/sensors.wasm) · [C++](checks/Sensors.cpp) · [replay](checks/sensors.mjs)

### A first outlier changes the displayed heading by 120°

Run [HeadingFusion::update](../firmware/panel/HeadingFusion.h) every
200 ms with yaw 0°, compass sigma 2°, and twenty readings of 0°. Then
supply 120° from the first bad tick onward, keeping yaw at 0°.

|Raw tick at first outlier|Panel heading on first outlier|After 8000 ms|After 8200 ms|
|---|---:|---:|---:|
|0 (wrap)|120°|120°|120°|
|1|0°|0°|120°|
|123456|0°|0°|120°|
|Verified rejection policy at all three origins|0°|0°|120°|

The prior readings for the first two cases precede a genuine 32-bit wrap.
`Offset::update` rejects the innovation, then writes 1 as the first
rejection time when the clock is 0. In the same update, unsigned 0 − 1
exceeds 8000. The recovery code discards the estimate and initializes
from the very sample just rejected. The 1 ms shift is a control. It
changes neither the measurements nor their intervals.

`Behavior.first` proves that for **any** first residual outside the
five-sigma gate, the decoded correction and reference calls retain the
prior angle and begin a rejection run. This holds for any incoming time
delta. The C++ replay propagates the panel's covariance. To isolate the
gate and timeout the Wasm replay fixes predicted variance at 0.320879 deg²
and measurement variance at 4 deg². The formal claim covers all bounded
variances satisfying the rejection inequality.

### Other zero-timestamp cases

* With a new valid GPS epoch, 5 kt, zero turn and track sigma 15°, ground
  contact beginning at tick 0 admits a GPS heading immediately. It then
  withholds it at 200 ms and at 3000 ms. The required three seconds in
  `updateGps` have elapsed at 3000 ms.
* [imuStreamLost](../firmware/panel/ImuProcessing.h) reports a lost stream
  for a gyro report timestamped zero, no other sensor, and a session
  already four seconds old. The raw timestamp alone cannot distinguish
  a real report at wrap from no report. Preserve presence at ingestion.

### Calling convention

* `correctHeading` reuses the [base model](SPEC.md) in millidegrees and
  squared millidegrees. `referenceStep(prior,observed,corrected,accepted,
  age,dt,backed)` takes that result, returning angle, new rejection age
  and reset flag. Require positive measurement variance. Set backed only
  to veto reinitialization of a GPS reference corroborated by the compass.
  Age is 0 for no rejection or 1 + elapsed ms capped at 8002. Supply the
  time between evaluated measurements, less than 2³² ms.
* `taxi(age,dt,ground,valid,speed,rate,sigma)` updates the ground timer
  every frame. Its age saturates at 3001. Supply an eligible fresh GPS
  solution with usable yaw as valid. Inputs are nonnegative whole knots,
  degrees per second and degrees. Return codes 0, 1, 2 mean withhold,
  update offset, update offset and learn drift, respectively.
* `streamLost(elapsed,gyro,gAge,accel,aAge)` uses ms since start and
  explicit presence and age per sensor. `repeats(count,same)` counts
  unchanged raw triples per sensor up to 100. `stuck(gyro,accel)` requires
  both counters to reach 100. The replay checks 321 reports including
  separate recoveries of each sensor.
