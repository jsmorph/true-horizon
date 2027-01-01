# Procedure sequencing and turn anticipation

This experiment starts with normalized steps in the local plane. It covers
the six step kinds from [Approach.h](../firmware/panel/Approach.h), using
one cursor for the selected leg, steering, vertical target and status. The
panel remains unchanged. These are proposed requirements and simulated
comparisons against the fork base. No flight logs or procedure data are used.

## Reproduce the comparisons

From the repository root use `make -C verified compare` with the committed
files. Use `make -C verified sequence` to rebuild the procedure artifacts,
check their exact byte sequences and both composition proofs, and run the
fixtures. For the entire experimental core use `make -C verified check`.
The [build notes](README.md#reproduce-the-checks) describe the toolchain.

| Input to the synthetic panel | Observed behavior | Proposed behavior |
|---|---|---|
| Northbound to (0,0), then right around (2,0) to (2,2), 120 kt, 0.15 NM before entry | Calls the next course 45°, advances and commands 355.71° | Entry tangent 0°, zero lead, remain on the straight |
| North to (0,0), east 0.3 NM, then south, 120 kt, still 0.25 NM before the first fix | Skips the east leg and commands 180° | Limit each turn to 0.15 NM of the shared segment. Continue north |
| 5° before exit on a right arc of radius 2 NM ending at the missed approach point (MAP), 120 kt, at minimum altitude | Enters the missed segment with no go-around command | Stay on the arc. No automatic missed approach until crossing and an altitude trigger |
| Procedure turn entering the inbound phase, course 0°, outbound course 180° | Publishes 180° with the new inbound floor of 800 ft | Publish 0° with 800 ft |
| Five steps, four immediately complete | Shows step 4's heading with step 5's target | Both come from step 5 |
| Reissue vectors to final from the same position | Grows a four-step procedure to 64 rows, then loses the join | Each command produces the same five rows |
| Vectors to final from a coded missed segment | Returns to the final fix with missed mode still set | Re-enter approach mode and reset leg history |

For example, these commands print the corresponding C++ records. The
fixtures print zero-based step indices. Distances in the test columns
are in thousandths of a nautical mile (NM) unless marked otherwise.

```sh
verified/build/junction | grep -E '^tangent 1 90 120 150 |^short 120 300 250 '
verified/build/passage | grep '^arc 2 90 5 500 '
verified/build/readout | grep '^hold 19 0 0 90 2 '
verified/build/stepper | grep '^chain 5 0 '
verified/build/vectors | grep -E '^again (1|2|60|61) |^return '
```

### What causes the differences

* The panel's `nextCourse` falls back to the bearing between fixes.
  For a turn along a circle this can be the chord instead of the tangent.
  The discrepancy changes the anticipation distance even at an exactly
  tangent junction. It advanced early on 202 of 336 tangent cases.
* `Flyer::lead` limits the turn angle, but there is no allowance for the
  length of adjacent legs. In 56 of 140 short-leg samples the aircraft
  reached the third command before flying the middle leg. Splitting the
  available length equally is a conservative design choice. It prevents
  overlapping windows. It does not guarantee a flyable turn or prevent
  every possible skip on an off-course or discontinuous track.
* The arc branch compares remaining length with lead regardless of role.
  In 96 arc samples we found eight early fly-over transfers and 14
  missed-mode entries without the specified trigger. The latter include
  both premature transfers and transfers at or past the MAP at minimum
  altitude. A curved MAP is synthetic. Its presence in a particular
  navigation dataset is a separate question.
* An intercept compares perpendicular offset with anticipation measured
  **along** the incoming course. For 180 kt and 30° the unprojected
  distance is about 0.256 NM. Its perpendicular component is about
  0.128 NM, so the existing 0.2 NM floor governs. At 0.25 NM the panel
  hands over and the proposed rule waits. There were 11 differences
  among 264 intercepts. Projecting that distance is a policy choice.
* At exactly 2.5 NM abeam a fix the panel's strict tests for passing
  and recovering both fail. The adapter treats this boundary as outside
  and uses the recovery direction. The comparison includes nine samples
  either side of and at the boundary.
* The four-iteration limit in `Flyer::update` permits the cursor to move
  after the last lateral calculation. Across 128 chains, 120 showed
  different visible and internal indices. Across 56 MAP observations,
  20 had stale missed or past-MAP flags. The controller also refuses to
  fall through a missed boundary on a procedure lacking a usable MAP.
* Of 288 hold observations, 32 entered with a stale holding flag. In 60
  the panel course and the updated phase disagreed. The cases include
  phase transitions through the hold, with and without a coded exit.
  The 2,080 checks of the highest remaining missed altitude matched.
* `addJoinPoint` inserts into the active table. In a sequence of 65
  commands at the same location the last five could no longer insert.
  A separate 240-case comparison covers initial join positions and indices.
  This tests calls to the controller, independent of which cockpit
  commands the user interface makes available.

## Using the executable files

Run as a Node ES module in `verified/`.

```js
import {readFileSync} from "node:fs";
import {openProcedure,procedureModules} from "./procedure.mjs";
const files = Object.fromEntries(procedureModules.map(k =>
  [k,readFileSync("dist/"+k+".wasm")]));
const flight = openProcedure(files,{steps:[
  {type:"fix", to:[0,0], course:0},
  {type:"arc", to:[2,2], center:[2,0], right:true},
  {type:"manual", course:90}
]});
const report = position => ({position, groundKt:120, altitudeFt:1000});
flight.update(report([0,-5]),"start");
console.log(flight.update(report([0,-0.15]))); // step 0, desiredTrack 0
console.log(flight.update(report([0,0])));     // step 1, desiredTrack 0
```

The [adapter](procedure.mjs) uses zero-based indices. Commands are
`start` (optional third argument for the initial step), `tick` (default),
`stop`, `go` and `vectors`. A vector command uses the optional track.
Positions are [east, north] NM. Courses and bearings are true degrees.
Speeds are knots. Altitudes are whole feet. Use `null` or omit missing
altitudes. The output includes the visited indices and the current leg's
desired track, cross-track, remaining distance, target, phase and flags.

Use 1–64 steps. Supply `finalFix`, `missedPoint`, `missedFirst`,
`minimumFt`, `decision` and `inferredFt` when applicable. The inferred
height is a host input at the final fix. Use `floorFt` for a normalized
step constraint. For the optional vertical path on straight and curved
final legs supply `threshold`, `crossingFt`, `angle` and, for an offset
threshold, `finalCourse`. See [final geometry](FINAL.md).

| Step type | Fields |
|---|---|
| `fix` | `to`, optional `course`, `lineFromPrevious`, `flyOver` |
| `climb` | `course`, optional `altitudeFt` for completion |
| `intercept` | `course`, followed by a step defining a line when available |
| `manual` | `course`, never completes automatically |
| `arc` | `center`, `right`, `to`, entry from prior fix or `from`, optional `flyOver` |
| `hold` | `to`, `term` (PT, HA, HF or HM), inbound `course` or known entry line, optional `right`, `minutes`, `lengthNm` and `altitudeFt` |

## Verified contracts

The Wasm interface uses unsigned 64-bit words, one-based ordinals
(0 absent), bearings in millidegrees (360000 missing), lengths in
micro-NM, speed in milliknots and heights biased by 65536 ft (0 absent).
Use the domains in the linked Lean files and [geometry contracts](FINAL.md).
Boolean flags use 0 and 1. The proof is conditional on input bounds and
the selected rules. The table links the file certificates and the independent
replay harnesses.

| Specification | Bytes | Proof | Panel fixture | Replay |
|---|---|---|---|---|
| [Junction](Horizon/Junction.lean) | [junction.wasm](dist/junction.wasm) | [Junction.lean](checks/Junction.lean) | [Junction.cpp](checks/Junction.cpp) | [junction.mjs](checks/junction.mjs) |
| [Passage](Horizon/Passage.lean) | [passage.wasm](dist/passage.wasm) | [Passage.lean](checks/Passage.lean) | [Passage.cpp](checks/Passage.cpp) | [passage.mjs](checks/passage.mjs) |
| [Stepper](Horizon/Stepper.lean) | [stepper.wasm](dist/stepper.wasm) | [Stepper.lean](checks/Stepper.lean) | [Stepper.cpp](checks/Stepper.cpp) | [stepper.mjs](checks/stepper.mjs) |
| [Vectors](Horizon/Vectors.lean) | [vectors.wasm](dist/vectors.wasm) | [Vectors.lean](checks/Vectors.lean) | [Vectors.cpp](checks/Vectors.cpp) | [vectors.mjs](checks/vectors.mjs) |
| [Readout](Horizon/Readout.lean) | [readout.wasm](dist/readout.wasm) | [Readout.lean](checks/Readout.lean) | [Readout.cpp](checks/Readout.cpp) | [readout.mjs](checks/readout.mjs) |

### Turning and completion

1. `legBearing` uses the entry tangent on the next circular leg. Otherwise
   use the coded or inferred course. `turnGap` is the smaller unsigned
   angular separation. `turnLead` in [turns.wasm](dist/turns.wasm) uses the
   existing standard-rate model with a 60 kt speed floor and a 120° cap.
   The host supplies absolute sine and one plus cosine in parts per million.
2. `leadWindow` is zero for a fly-over, MAP, missing direction or zero
   change. Otherwise take the minimum of the raw lead and half of each
   supplied length, rounding down. When a length is unavailable the
   adapter passes twice the maximum raw lead. The disjointness theorem
   needs the same shared length at the two junctions.
3. `linePass` compares the signed projection in units of 10⁻¹² NM with
   bias 400000000000000. `arcPass` uses the signed angle from
   `arcFrame` as well as the clipped arc distance. Values 0–3 respectively
   mean continue, complete, recover to fix and passed MAP. Only the last
   authorizes evaluation of the automatic missed trigger.
4. `altitudePass` uses the 50 ft climb allowance or, without a coded
   altitude, strictly more than 2 NM from entry. `interceptPass` uses
   the larger of 0.2 NM and the projected lead. A successor with no
   usable line, or closing angle under 15°, permits handoff. Without a
   successor the intercept stays active. A manual course never completes
   on its own.
5. `holdGates` uses entry under 0.3 NM, outbound turn at half the reversal
   lead, and inbound crossing within 2 NM. `holdRule` selects altitude,
   one-lap or indefinite holding for the panel's term numbers 19–22.
   [holdStep](checks/Approach.lean) supplies the phase, lap flag and exit.

### Sequencing and display

* `activate` implements the five commands, including refusal of an
  unavailable explicit go-around. `legMemory` clears hold and altitude
  history on entry. `moveLeg` does not retreat, jump past the last step
  or enter the missed segment by ordinary fall-through. Automatic
  go-around requires the MAP and the existing [altitude trigger](ROUTES.md#approaches).
  With no coded missed segment the status changes in place. A completed
  last missed leg remains ended until another entry.
* `chooseJoin` selects the last eligible destination in a list. `joinKind`
  chooses a synthetic entry if a turn exceeds 45° or the aircraft is
  closer than 0.5 NM to the final fix, subject to capacity and a known
  course. `joinOffset` locates a join 4 NM back or a base 1 NM back and
  1 NM across, relative to the final fix and biased by 4 NM. `shiftFix`
  updates the three affected ordinals. The immutable route copy and
  insertion are host operations.
* `modeFlags`, `steering` and `turnFloor` use the resulting mode, leg and
  phase. Folding `higherFloor` returns the maximum of an arbitrary list,
  including the all-missing case. [approachTarget](checks/Approach.lean)
  applies the missed, final or pre-final target rule.

### What the composition proves

[Sequence.lean](checks/Sequence.lean) decodes the committed junction,
turns, passage, approach, stepper and readout files. `Flight.artifact`
requires their contracts and three further properties.

* `Protected` connects course selection, turn gap, raw lead, constrained
  lead and both gate calls. At a tangent, fly-over or MAP, positive
  signed remainder cannot complete a straight or curved leg. A straight
  leg can still ask for direct recovery.
* `CommandFrame` connects activation to the first observation. An
  inactive result produces no leg request in the adapter. For an active
  result, memory resets on entry and otherwise stays unchanged before
  the first visit. The proof uses the procedure after any join insertion.
* `Completion` gives a trace of calls for every valid active cursor and
  bounded history. `Walk` has no successful zero-budget case. Each
  transfer strictly increases the ordinal and resets local history.
  A frame evaluates at most the number of remaining rows, including the
  selected one. The final ordinal supplies both the output state and
  the row used for steering and altitude selection. An indefinite missed
  hold cannot complete automatically.
* Each visit in `Walk` also satisfies `Automatic`. Outside missed mode,
  a visit switches to missed mode **if and only if** the procedure has
  not ended, a marked straight or arc has reached or passed the MAP,
  altitude is available and either trigger holds. The triggers are a
  rise of at least 150 ft from a retained low or an altitude strictly
  more than 100 ft above the minimum. Tests on both turn directions
  exercise the boundaries, a missing sample and a restart. The proof
  takes the retained low as input to the visit.

A combined replay checks 362 observations on two final approaches with
opposite turn directions. Each crosses two tangent joins, follows a
nonincreasing target path to crossing height and waits for an altitude
trigger before entering the missed climb.

Theorems about progress concern automatic sequencing **within one
observation**, after command handling. They do not require a manual
course or indefinite hold to end over time. An explicit command can
restart or rejoin earlier in the procedure.

The adapter, mapping the input fixes to observations and display rows,
scheduling, memory between frames and JavaScript execution remain
outside the proofs. In particular, a host must supply consistent rows,
arc endpoints, signs, trigonometric components and lengths. The existing
[final-path proof](checks/FinalPath.lean) is separate. The model does not
verify navigation pack parsing, convert real geodetic inputs, plan feasible
roll or wind trajectories, or validate the path during turn anticipation.
This is an experimental comparison, with no claim of flight suitability.
