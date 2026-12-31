# Executable comparisons with the panel

Run `make -C verified parity` at the repository root. This builds the named
modules, proves their file contracts, byte-compares the checked files with
`dist/`, then runs synthetic C++ and Wasm traces. The C++ programs include the
[original headers](../firmware/panel/) at the fork base
[`c05705e`](https://github.com/yegors/true-horizon/tree/c05705e7812374ef033936d2d0329f3da4ddb393).
The tests pin specific differences so a firmware fix prompts review.
`make -C verified check` also checks the base module, source axioms and IMU bridge.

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
