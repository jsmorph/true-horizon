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
