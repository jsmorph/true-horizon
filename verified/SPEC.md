# Proposed requirements for the experimental core

The definitions here cover the base module and alternate-field notices. [PARITY.md](PARITY.md),
[ROUTES.md](ROUTES.md), [FINAL.md](FINAL.md) and [SEQUENCING.md](SEQUENCING.md)
specify the other twenty-four extensions, their comparison
fixtures and differences from the panel.

All exported parameters and results are unsigned 64-bit words in the order
written in the Lean definitions. The Wasm instances use i64. Preserve the bits
when crossing a signed interface. Flags use 0 and 1. Use nonwrapping monotonic
times in milliseconds within a boot unless specified otherwise. Start fresh
after a reset, extend a wrapping hardware counter in the host and do not mix
timestamps from different clocks. Missing values have explicit tags. Input
validation, database lookup, coordinate transforms and the driver loop remain
host obligations. The numeric bounds in each theorem are part of its contract.

The following five groups map to the matching sections in
[the executable checks](checks/replay.mjs). A deliberate change from the panel
requires review before adoption. The panel remains the comparison baseline.

## 1. Selection and performance

**1a.** [Glide](Horizon/Glide.lean) replaces the decision in [Glide.h](../firmware/panel/Glide.h).
Supply eligible candidates with unique stable positive IDs, a single optional
exclusion and the current raw margin of each. The adapter encodes feet as
`1048576 + floor(16 * feet)` for −65536 to +65536 ft. The JavaScript adapter
rejects missing values. The [panel adapter](runtime/README.md#what-runs) removes
unavailable slots before the sweep, preserves original indices and restarts its
own history on a change of exclusion or an observation gap of at least 5000 ms.
A nonnegative margin takes precedence over every negative one **before** applying
the incumbent's 250 ft preference. Among short fields maximize adjusted margin.
Among the others compare adjusted 500 ft bands capped at three, surface rank,
length rank and adjusted margin, keeping the first exact tie.

Fold `offer` from an absent winner. Resolve the incumbent again from this
frame's eligible rows. `settle` returns the chosen ID, challenger ID and start
time. Zero ID means absent. On loss of the incumbent or a transition from short
to a nonnegative option, switch immediately. Otherwise require the same winning
challenger for at least 3000 ms in the supplied frames. This changes the firmware
case where the bonus masks the sign of a short field. Search completeness, input
ordering on ties and the quality of the supplied margins are separate issues.

**1b.** [Decision](Horizon/Decision.lean) specifies `altitude` for an eligible
static pod and cabin sensor. Codes are none, pod and cabin in order from zero.
A pod returning from an outage must be good for 2000 ms with a usable cabin
source. Accept it immediately if it is the only eligible source. Preserve an
explicit timer-valid bit even at time zero. Sensor freshness, plausibility and
finite pressure are required upstream.

For `escape`, code 0 is missing clearance. Known clearances use the same biased
units as the chooser, excluding zero. Output is none, straight, left or right
in order from zero. At least 150 ft straight ahead suppresses a turn. Otherwise
a turn requires heading and a strictly better margin. Prefer right on equal
turn margins. Require over 300 ft of improvement gliding, over 150 ft powered
if both directions are below threshold, or any improvement to a clearing turn
powered. Only powered flight can turn with unknown straight clearance.
This decides among supplied clearances without predicting a trajectory.

**1c.** `profile` checks the fourteen joint limits in `profile_spec` using
tenths of a knot, hundredths of glide ratio and feet. `interpolate` is exact
integer interpolation with numerator rounded down for achieved climb or up
for required distance. Table coordinate differences and values are bounded
by one million. The caller supplies the bracketing pair from a strictly
increasing table of at least two rows. `table` clamps below the first row,
clamps climb above the last row and withholds landing performance above it.
`runway` compares the scaled obstacle distance plus the unpaved ground-roll
penalty against runway length rounded down to hundreds of feet. Apply it to
valid nonnegative upper bounds. Limits are 1000 hundreds of feet, setting
10000 ft, row values 100000 ft and surcharge 2000 parts per thousand. No
weather or aircraft performance claim follows from the table.

### Alternate-field notices

The [engine-out description](../docs/systems/engine-out.md) requires five
seconds of advantage for another field and one offer per field. Interpret
the five seconds as consecutive observations of **the same** qualifying
airport. An airport qualifies when the current field is tight, the alternative
is reachable and it has at least 500 ft more spare. The host supplies this
predicate using the original smoothed margin. Assume an uninterrupted stream
of valid judgments with less than one 32-bit tick wrap between them. The
duration between observations counts toward a run only when both qualify
with the same ID. No inference about unobserved motion is proved.

Start each declaration with an empty report set, pending ID zero and age
zero. ID zero denotes no qualifying field. `betterDwell` accepts previous ID,
age in [0,4999] ms, elapsed milliseconds below 2³², qualifying ID, its
membership bit and the current out-of-reach event bit. The results are next
ID, next age and notice kind. A missing or reported ID clears dwell. A new
ID starts at zero. A continuous run reaching 5000 ms gives kind 1. An
out-of-reach alert that includes a qualifying unreported field gives kind 2
immediately and takes priority. Either report clears dwell and inserts the
field into the report set. Kind zero leaves that set alone. The policy covers
the **Better** notice, not suppression of the panel's out-of-reach message.

[Better.lean](Horizon/Better.lean) proves the transition, bounded age, and
preservation of a duplicate-free, growing report list. The
[file theorem](checks/Better.lean) includes named calls on the decoded bytes.
The WAMR reference maintains membership in the host. In the separate
[P4 dwell build](rv32/README.md), the proof includes the native bitmap
update and its correspondence to the report list.

[The regression](checks/Better.cpp) calls Horizon's actual `glide::Watch`
once per second with 100 ft spare and a 900 ft alternative. At t=5, replacing
A with B causes Horizon to announce B immediately. The verified rule waits
until t=10. With A, B, A in successive eight-second windows, Horizon reports
at 5, 13 and 21 seconds. The verified rule omits the repeat at 21. Horizon
shares one timer across IDs and remembers only the last offered ID. A
constant-candidate control across clock rollover agrees at five seconds.

## 2. Terrain, glide energy and traffic

**2a.** [Paths](Horizon/Paths.lean) specifies phase hysteresis and descent
margins from [TerrainClearance.h](../firmware/panel/TerrainClearance.h).
`phase` uses hundredths of a nautical mile (NM), nonnegative whole feet above
threshold and tenths of a degree. It returns other, landing or departure
from zero. The host determines departure, threshold validity and inbound status.
`margins` takes a nonnegative sink magnitude in ft/min and returns descent
status, caution feet and reaction seconds. `loss` estimates the area under
a constant descent followed by quarter-gravity arrest to zero vertical rate.
For up to 10000 cm/s and 60000 ms, it rounds up by less than 2 cm relative
to that rational model. It does not cover a subsequent climb.

**2b.** [Energy](Horizon/Energy.lean) uses a rational approximation to the
[panel glide model](../firmware/panel/Glide.h). `costs` accepts whole-knot
true and initial speeds up to 1000, turns up to 180°, ratio in hundredths
from 400 through 6000, distance in hundredths of an NM and reserve up to 3000 ft.
Round up the individual turn, speed and arrival costs. The turn coefficient
is 0.003569 ft per degree per knot squared before division by glide ratio.
The acceleration coefficient is 0.044271 ft per knot squared. Full reserve
applies from two NM. The proofs use these specified constants. Atmospheric,
geodetic and trigonometric model errors are outside the bound.

`windRate` checks a proposed forward airspeed against the crosswind triangle.
Use tenths of a knot for all speeds, nonnegative head and tail components,
and at most 10000 counts for true, crosswind, forward and tail speeds. Require
positive ground progress above 2% of true speed. It returns availability
and the ceiling of the loss in ft/NM using 6076.12 ft/NM. A failed certificate
precludes using the returned zero as a rate. Supply `glideBudget` with turn,
speed and reserve in feet, distance in hundredths of an NM, and rate in
ft/NM, each at most one million. The result reports whether the budget
suffices and the absolute whole-foot surplus rounded down or deficit rounded up.

**2c.** [Traffic](Horizon/Traffic.lean) takes a relative horizontal squared
range in hundredths of NM squared, nonnegative closing dot product in
hundredths of NM times knots, squared relative speed in knots squared,
absolute vertical separation in feet and positive vertical closure in ft/min.
The adapter derives these quantities from consistent signed vectors. The
limits in that order are 100000000, 100000000, 10000000, 1000000 and 1000000.
`threat` tests modified time to contact and closest pass by cross multiplication.
High and low limits match [Traffic.h](../firmware/panel/Traffic.h) on this grid.
Contact at the radius is immediate. Time limits are strict. Missing height
shortens the horizontal window. Output is a threat bit, without time to contact.

## 3. Priorities and mode transitions

**3a.** [Modes](Horizon/Modes.lean) distinguishes the cause of two advisories
even if they share display text. `live` chooses warning, step-down, bank or
hold deviation, in that order, returning 1 through 4 or zero. `banner` may
retain an eligible advisory for less than 2000 ms, never above a live warning.
The producer withdraws a passed fix or superseded episode. These are four
cause classes, separate from voice queuing and all other annunciations.

**3b.** `permissions` returns map, traffic, vertical path and glide permissions.
A trusted GPS supplies all four. Dead reckoning supplies a map for less than
20 minutes, no new traffic, a path for less than 5 s and glide only below
1000 thousandths of an NM of uncertainty during that window of map validity.
Source classification and spoof detection precede this call. `lateral`
preserves the requested roll, heading or navigation mode (0, 1, 2) through
fallback, caps recovery credit at 500 ms per call and requires 1000 ms to
resume automatically. Input recovery credit must be below 1000 ms.
`vertical` models path withdrawal to altitude hold or pitch, with explicit
recapture. It abstracts the full flight director and produces no actuator signals.

**3c.** [Timers](Horizon/Timers.lean) uses idle, timing and active codes 0, 1, 2.
Initialize all state to zero. `trafficLatch` raises at 1 s, restarts timing
after gaps over 1500 ms and releases at 4 s without a detected threat.
Maintain start ≤ last detection ≤ now. Zero time is a real timestamp.
`pathCaution` requires a valid guided final and height in the 150–1000 ft
band. The host supplies those flags, a jump over 0.5 NM, nonnegative deficit,
raise and clear margins in feet (clear ≤ raise), and whether the aircraft
is moving away vertically. It times a continuous 2 s excess above the raise
margin after capture or while moving away. A jump resets the episode.
[Glidepath](FINAL.md#glidepath) handles the margins given a fractional loss.
The trigonometric conversion to that fraction remains outside.

## 4. Navigation and coverage

**4a.** [Navigation](Horizon/Navigation.lean) takes a zero-based leg index,
count, validity flags and nonnegative remaining distance and proposed turn
lead in hundredths of an NM. `sequenceLeg` clamps lead to 0.15–2 NM, requires
a successor and avoids index wraparound. The host computes geometry and
clamps past-fix distances to zero. `fixFloor` uses the ASCII constraint code
and two biased altitudes (feet + 65536, zero absent). `minimums` takes the
first applicable positive row ID in each class. Require a vertical path for
a decision altitude, then prefer straight-in descent to circling. Unlike
[Approach.h](../firmware/panel/Approach.h), reject categories outside A–D
and never fall back to a decision altitude without the vertical path.

**4b.** `passage` judges one horizontally clipped passage with a continuous
linear altitude and constant inclusive vertical limits in common units. It
tests the entire altitude interval, including an intersection between
endpoints. Return unknown, separate or intersecting as 0, 1 or 2. The host
must clip the horizontal path and split changing altitude limits first.

**4c.** `corridor` reduces lower aircraft altitude, upper terrain height and
required clearance in common unsigned units to unknown, clear or violated
as 0, 1 or 2. A known violation dominates missing data. For complete coverage
use [Coverage](Horizon/Coverage.lean). Start `cover` in state 1 with cursor 0.
Supply half-open distance intervals in increasing order, with overlaps allowed.
`finishCover` requires positive requested extent, no gap and coverage through
the end. The theorem gives a covering tile with adequate clearance for every
integer point in that extent. Terrain retrieval, datum, tile height bounds,
continuous path bounds within tiles and the corridor width are input obligations.

## 5. Attitude, heading and numerical error

**5a.** [Attitude](Horizon/Attitude.lean) requires 3000 ms of continuous pod
health before returning from an eligible panel source. `epoch` consumes start,
stop, availability (all in the same clock units) and fusion stage codes.
Only an ordered, available and successful propagation advances the clock.
A rejected observation keeps the prediction at that epoch. The
[fusion check](checks/Fusion.lean) uses the upstream 16-component state and
225-entry covariance validity relation. Retain the prior pair on propagation
failure. Supply a nonzero observation stage when no update is made.

**5b.** `rotate` wraps millidegree angles. `correctHeading` updates one
reference with a shortest-arc residual, five-sigma gate, positive measurement
variance and variance-weighted step rounded toward zero. Exact antipodes turn
clockwise. Headings are below 360000, changes at most 360000, variances at
most 10000000000 millidegrees squared. Learned compass deviation remains
external. [AirData](FINAL.md#wind-and-heading) handles source labeling
and wind initialization. [Offset](ROUTES.md#heading)
adds scalar reference drift and covariance prediction and correction.

**5c.** `project` returns a magnitude in microdegrees and an error budget in
nanodegrees. Use rate magnitude and rate uncertainty in millidegrees per
second, duration in microseconds, each at most one million. The host applies
the sign. [Projection](Horizon/Projection.lean) proves an arbitrary-length
signed error bound for integral witnesses in nanodegrees, given an initial
bound, valid per-interval uncertainties and total budget ≤ 10¹⁵ nanodegrees.
Each slice adds uncertainty times duration plus 500 nanodegrees for rounding.
The synthetic pure-roll test checks availability before using a sample and
never uses a later estimated state to project an earlier one. The bound does
not establish a rate bound for real sensors or general three-axis motion.
