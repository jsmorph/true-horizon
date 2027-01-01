# Verification statements for the ESP32-P4 glide build

**Review scope.** The experimental `core-p4-glide` build uses nine native
routines to compute a glide over supplied terrain samples and qualify an
alternate field. They feed the existing native alert dispatcher. The stock
sketch is unchanged. Use synthetic inputs only.

**Decision supported by this evidence.** For the [recorded image](evidence.json),
the identified instruction ranges implement the discrete requirements below
when their stated assumptions hold. A field margin of zero meets the modeled
reserve exactly. A coverage gap supplies no evidence of clearance beyond it.
These claims do not establish continuous obstacle clearance, aircraft
performance, suitability for a flight scenario or authorization for service.

## What the executable proofs establish

The [artifact record](evidence.json) identifies the ELF and app by SHA-256.
For each claim it gives the entry address, length, bytes in memory order,
digest, theorem and number of replayed calls. The nine `glide_*` symbols
occupy 664 bytes. The [file theorems](goals.py) establish byte agreement and
[Verified](Files.lean) for **every** invocation at the stated PC with those instructions and an
even return address.

- The app and ELF ranges agree. Every word equals the expected encoding and
  decodes as the intended operation. Execution returns to the supplied address
  after exactly the listed byte count divided by four instructions.
- Memory, device reads, trace and registers outside x5–7, x10–17 and x28–31
  are preserved. The first argument is x10. Results use x10 and, for pairs,
  x11. Each numerical guarantee is conditional on the bounds in its row.

**Units.** All inputs are unsigned integers unless marked signed. Distance
`d` is in thousandths of a nautical mile. Height codes are hundredths of a
foot above −65,536 ft. Margin codes are in 1/2,000 ft with zero at
2,000,000,000. Ratio `R` is 100 times the glide ratio, from 400 to 6,000.
A flag is 0 or 1. Ceilings round toward positive infinity.

| Component and file theorem | Input assumptions | Guaranteed result |
| --- | --- | --- |
| G1 · Wind projection · [project_file](Rules.lean) | Signed north and east wind N,E in tenths of a knot, magnitudes ≤5,000. Signed cosine and sine C,S scaled by 10,000, magnitudes ≤10,000. | The signed along and lateral components are NC + ES and EC − NS, each of magnitude ≤100,000,000. |
| G2 · Wind-adjusted loss · [wind_file](Wind.lean) | True speed V ≤3,000. Crosswind magnitude X, proposed forward speed F, headwind H and tailwind T each ≤10,000, all in tenths of a knot. Ratio R as above. | With G = F + T − H, accept exactly when X < V, F² + X² ≤ V² < (F+1)² + X², G > 0 and 50G > V. Return ⌈607612V/(RG)⌉ ft/NM and G. Otherwise return two zeros. |
| G3 · Turn and acceleration · [costs_file](Costs.lean) | Initial speed W and best-glide true speed V in whole knots, W ≤ V ≤300. Absolute turn T ≤180° in whole degrees. Ratio R as above. | Turn loss is ⌈3569TV²/(10000R)⌉ ft. Acceleration loss is ⌈44271(V²−W²)/1000000⌉ ft. The sum is ≤200,000 ft. |
| G4 · Starting altitude · [start_file](Rules.lean) | Height code A ≤20,000,000. Combined loss L ≤200,000 whole feet. | Return A − 100L when representable. Underflow always produces a value above 20,000,000, which the adapter rejects. |
| G5 · Sample clearance · [point_file](Point.lean) | Start and ground codes A,B ≤20,000,000. Rate V ≤50,000 ft/NM, d ≤80,000, dV ≤750,000,000. Reserve Rₐ ≤5,000 whole feet. Field and known flags. | The margin and status are exactly those in the sample rule below, including equality, negative margins and missing coverage. |
| G6 · Limiting location · [limit_file](Rules.lean) | Two (margin code, distance) pairs. | Return the smaller margin with its own location. Keep the incumbent on equality. |
| G7 · Reach · [advance_file](Rules.lean) | Status, distance and prior reach. | Extend reach to the greater distance only on status 2. Continue only on 1 or 2. Otherwise stop with prior reach intact. |
| G8 · Boundary smoothing · [smooth_file](Rules.lean) | Left, center and right reaches L,C,Rᵣ each ≤80,000. | Return min(C, ⌊(L + 2C + Rᵣ)/4⌋). Smoothing cannot enlarge the center reach. |
| G9 · Alternate eligibility · [eligible_file](Rules.lean) | Airport index or 65,535 for none. Alternate and current margin codes, current ≤2,200,000,000. Tight flag. | Return the supplied index only when tight, alternate margin ≥0 ft and advantage ≥500 ft. Otherwise return 65,535. |

**G5 sample rule.** In margin units let N = min(d,2000)Rₐ, Q = N at
the field and Q = min(N,600000) en route. Let H = 20A − 2dV. The returned
margin code is 2,000,000,000 + H − 20B − Q. Apply the following tests in order.

1. Unknown coverage gives status 3. Discard the numeric margin.
2. H < 130,272,000 (below −400 ft) or H < 20B + Q gives status 0.
3. H < 20B + N gives status 1. Transit is possible without full reserve.
4. Otherwise status 2 awards reach.

**Sequences.** [ray_image and minimum_image](Traces.lean) prove results
over arbitrary sequences of calls to the actual linked G7 and G6 bytes.
Starting from zero, reach is the greatest fully reserved distance before
the first blocker or gap, or zero if none. Starting with the arrival pair,
the field scan returns the first witness of the smallest margin. These
theorems assume the host passes outputs forward and obeys the stop flag.

**G10 · Alert dispatch.** [Dwell.exact_image](../Image.lean) covers another
264 bytes from function entry to the selected continuation. Given a valid
clock, candidate, fallback, timer state, stack and memory as specified in
[the dispatcher statement](../README.md), a new candidate starts at age zero.
The same unreported candidate qualifies after 5,000 ms. OutOfReach takes
priority and records a qualifying alternate. Better takes priority over
Shrinking. The proof stops at the chosen branch entry.

## Reference agreement and test evidence

For the recorded ELF, `riscv32-esp-elf-objdump -d` shows direct JAL calls
to every claimed entry. There are five calls to G5, two to G8 and one to
each other entry. This checks the presence of call sites. Whether a given
flight exercises a site with the correct arguments remains a caller obligation.

[Reference.lean](Reference.lean) proves agreement with six corresponding
UInt64 Lean computations used by the Wasm modules. G2 combines `windForward`
and `windRate`. G3 compares the first two `costs` outputs. G4 compares acceptance
and representable heights with `glideBudget`. G5 proves identical status and
the exact conversion `Wasm margin = 800000000000 + 100 × native code`.
G7 proves equivalence to the reverse `rayReach` fold from zero. G8 agrees
with `smoothRay`.

[Host tests](Compare.cpp) run stock and staged headers on synthetic cases.
The staged calls use WAMR 2.4.0 for those six comparisons, with host conversions
and stop handling. G1, G6 and G9 use independent C++ calculations.
[Replay](Replay.lean) checks all 2,300 calls against the extracted P4 words
in the same machine model as the proofs. The separate dispatcher replay
checks 103 frames across all four exits. [Mutation tests](reject.py) alter
one destination register per routine in matching app and ELF copies. All
nine changes fail both encoding and decode checks. The dispatcher test
rejects a 5,001 ms deadline.

| Synthetic witness | Stock observation | Staged observation |
| --- | --- | --- |
| 4,000 ft over level terrain, 600 ft/NM, 1,000 ft reserve, 0.05 NM samples | Repeated float additions stop reach at 4.9500008 NM although the stock spare at exactly 5 NM is zero. | 5.000 NM with zero spare. |
| Same case, missing sample at 2 NM, field at 4 NM | Substitution on the radial and omission on the field path give 4.9500008 NM and +600 ft. | Reach stops at 1.950 NM. The field is unjudged. This is a deliberate coverage policy change. |
| Previous sweep batch already partial | Short-circuiting skips the current cleanup call that restores the terrain flag. | One cleanup call. |
| 2,600 ft ridge at 2 NM, field at 4 NM | Test of the staged model only. | The ridge limits the field margin to −100 ft at 2 NM. |

## What a reviewer must still establish

- The [adapter](Kernel.h) supplies the right physical inputs. It rounds
  airspeed and ratio to nearest grid points, rounds headwind and crosswind
  magnitude up and tailwind down, rounds terrain up and starting altitude
  down. No overall conservative error bound has been proved.
- The [staged caller](stage.py) selects valid fields, obtains the right terrain,
  visits every required sample, handles missing data and uses the returned
  values correctly. Radials use the floor test. Fields use the signed margin,
  exclude the last quarter mile and skip the route scan if already more than
  1,500 ft short. With no terrain store a field estimate is arrival-only.
  Terrain between samples and obstacles remain outside the claim.
- Wind estimation, atmospheric conversion, trigonometry, coordinates,
  profile constants, alert inputs and time gaps, the compiled C++ caller,
  display and audio require separate evidence. The [P4 model](model.py)
  extends pinned LeanExe to 32 register operands and halfword-aligned returns.
  The model, Lean kernel, file reading, symbol mapping, actual image loading,
  processor behavior, timing and hardware remain trust assumptions.

## Reproduce for a specific build

Use the [P4 prerequisites](../README.md#reproduce) and run from the repository root.

```sh
make -C verified core-p4-glide
make -C verified core-p4-glide-check
```

The first command cross-builds without uploading. The second rechecks the
existing staged build. [The checker](../check.sh) rebuilds the proof modules,
reads the app and ELF separately, and rejects axioms beyond `propext`,
`Classical.choice` and `Quot.sound` in the final theorems. Inspect the generated
file theorems in `verified/build/rv32/rv32/glide/Linked.lean`. Compare
`verified/build/rv32/glide-evidence.json` with the [recorded run](evidence.json).
A new image needs its own checks. Retain its ELF, app and matching report
together for review. The checked-in record contains only the claimed byte ranges and review metadata.
