# P4 wind and energy calculation

**Review claim.** Starting at the linked C++ function `horizon_flight` with
an admitted input packet, [solution_image](Performance.lean) proves that
the function returns to its saved address in 826 P4 instructions. It leaves
the 11 input words intact, restores the stack and all non-scratch registers
and writes the following four results. Rejected paths write four zeros,
including a zero rate. A nonzero returned rate is equivalent to acceptance.

| Output | Accepted result |
| --- | --- |
| 11 | Ground speed in tenths of a knot |
| 12 | Starting altitude in centifeet biased by 6,553,600, after both whole-foot debits |
| 13 | Upward-rounded loss rate in ft/NM, from 1 to 50,000 |
| 14 | Arrival reserve rounded up in feet |

The [path object](Kernel.h) is noncopyable. Starting at byte 48, words
12–14 also form the first three words of either scan packet. The
[handoff proof](Trip.lean) uses the base address and preservation of
those twelve bytes during acquisition. It derives the flight result and
acceptance from the code and a positive rate at the scan entry.

## Inputs and conversion

Words 0–9 contain binary32 encodings. The [domain](Instrument.lean) checks
their mathematical values and ranges. It assumes the caller has supplied
the appropriate wind, direction, performance data and initial-speed choice.
The computation uses no floating-point instruction.

| Word | Input | Mathematical conversion and limits |
| --- | --- | --- |
| 0–1 | North and east wind | Nearest tenths of a knot, magnitude ≤5,000 |
| 2–3 | Cosine and sine of the bearing | Nearest ten-thousandth, magnitude ≤10,000 |
| 4 | True airspeed | Nearest tenth for wind, ceiling in whole knots for costs. Limits 3,000 and 300 respectively |
| 5 | Glide ratio | Nearest hundredth, 400–6,000 |
| 6 | Altitude | Floor to centifeet, then bias. Result 0–20,000,000 |
| 7 | Reserve | Ceiling in feet, 0–5,000 |
| 8 | Absolute turn | Ceiling in degrees, 0–180 |
| 9–10 | Bounded initial speed and a separate integer flag | Flag 0 takes the floor of word 9 in knots, at most the cost speed. Flag 1 takes the cost speed |

The signed [nearest routine](Nearest.lean) permits stored exponents ≤143
and scales 1–10,000. It calculates the magnitude with ties away from zero
and restores the sign. For scaled magnitude N/D the result M satisfies
2MD ≤ 2N + D and 2N < 2MD + D. [Binary](Binary.lean) relates this to
the exact integer quotient, including subnormals and both signed zeros.
Floor and ceiling use the [endpoint rules](CHAIN.md). These formulas
bound conversion of the supplied words. They do not account for sensor
or trigonometric error.

## Decision and trace

The [dataflow specification](FlightSpec.lean) fixes 18 calls. For every
admitted packet the linked routine computes both signed wind components,
rounds headwind and absolute crosswind up, and rounds tailwind down.
With true speed V and crosswind C, [forward](Root.lean) produces F with
F² ≤ max(0,V²−C²) < (F+1)². Twelve bisections preserve a bracket within
0–4,096. The previous floating-point square-root proposal is unnecessary.

Acceptance requires C < V, positive ground speed G, 50G > V, the rate
limit above and enough biased altitude to subtract both debits. The
[wind and energy equations](README.md) give the rate and costs. The
[performance theorem](Performance.lean) proves both directions and supplies
the executed calls required by the accepted-path flight proof.

[The build record](evidence.json) identifies the linked region and its
proof. [Replay](Replay.lean) compares the complete packet, return address,
stack and preserved registers on 125 synthetic cases. WAMR checks the
shared operations. Additional tests cover ties, exponent limits, crosswind
at the true speed and rejected paths. A [negative test](reject.py) changes
the headwind shift from 16 to 15 in both images and rebuilds the proof.

The claim requires the recorded code, ordinary mapped nonoverlapping
packet and stack memory, a valid return address and uninterrupted execution
in the [P4 model](model.py). It excludes preparation of the packet,
terrain queries, scheduling, timing and aircraft performance
validation. This is experimental software.
