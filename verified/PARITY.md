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
