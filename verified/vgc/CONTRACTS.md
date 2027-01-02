# VGC 0.1.0 public contracts

The [C ABI](include/vgc.h) exposes 29 raw integer RV32 routines. Names below
omit the `glide_` prefix. All arguments and component results are 32-bit
unsigned words unless explicitly specified as signed encodings. A
`uint64_t` return packs the first word in bits 0–31, the second in bits 32–63.
The caller must establish the input domain **before** a call; these are
not general-purpose range-checking wrappers. Return values outside the
specification's domain are not a safety indication.

## Units and common domains

| Quantity | Encoding |
| --- | --- |
| Height `a,g` | Centifeet plus 6,553,600; admissible 0–20,000,000 |
| Missing terrain | 20,000,001; only accepted where explicitly specified |
| Distance `d` | Thousandths of a nautical mile, 0–80,000 |
| Loss rate `v` | Whole ft/NM, 0–50,000 |
| Margin `m` | 1/2,000 ft plus 2,000,000,000; 0 means unjudged for field scans |
| Reserve `r` | Whole feet, 0–5,000 |
| Ratio `R` | 100× glide ratio, 400–6,000 |
| Level | 1/16 ft plus 1,600,000, range 0–4,800,000 |
| Trend | 1/64 ft/s plus 65,536, range 0–131,072 |
| Tick | Milliseconds modulo 2³²; elapsed-time interpretation requires less than one wrap |
| Flag | 0 or 1 |

## Flight and clearance

| Routine | Domain and output (low; high if present) | Formal rule |
| --- | --- | --- |
| project | Signed wind N,E in tenths of a knot, abs ≤5,000; cosine C and sine S scaled by 10,000, abs ≤10,000. Signed dot products NC+ES; EC−NS. | [ProjectRule](../rv32/glide/Rules.lean) |
| resolve | Signed projected components with abs ≤100,000,000. Round headwind up and tailwind down by 10,000, pack headwind in high 16 bits and tailwind in low 16 bits; round abs crosswind up by 10,000. | [ResolveRule](../rv32/glide/Scaling.lean) |
| forward | TAS V≤3,000, crosswind X≤10,000 (tenths of knot). Integer square root of max(0,V²−X²). | [ForwardRule](../rv32/glide/Root.lean) |
| wind | V≤3,000; X,F,H,T≤10,000, all tenths of a knot; ratio R. Let G=F+T−H. Return ceil(607612V/(RG)); G exactly if X<V, F²+X²≤V²<(F+1)²+X², G>0 and 50G>V. Otherwise 0;0. | [WindRule](../rv32/glide/Wind.lean) |
| costs | Whole knots W≤V≤300, absolute turn T≤180 whole degrees; R. Turn loss ceil(3569TV²/(10000R)); speed loss ceil(44271(V²−W²)/1000000), whole feet. Sum ≤200,000. | [CostsRule](../rv32/glide/Costs.lean) |
| start | Height A, turn and speed loss whose sum ≤200,000 ft. A−100×sum if nonnegative; otherwise a word greater than 20,000,000 (reject). | [StartRule](../rv32/glide/Rules.lean) |
| permit | All words. 1 exactly when start≤20,000,000 and 0<rate≤50,000; otherwise 0. | [PermitRule](../rv32/glide/Root.lean) |
| point | Height a,g, rate v, distance d, reserve r, d×v≤750,000,000, field/known flags. Exact margin; status per equation below. Discard numeric margin if unknown. | [PointRule](../rv32/glide/Point.lean) |
| plan | Positive unsigned exclusive end, stride, rate. Greatest n with n×stride<end and n×stride×rate≤750,000,000. | [PlanRule](../rv32/glide/More.lean) |
| horizonEnd | Height a and positive rate. Exclusive cutoff: d>0 is below cutoff iff d<80,000 and 10a≥65,136,000+d×rate. | [HorizonEndRule](../rv32/glide/TileProof.lean) |
| rayScan | Array domain below. Greatest full-reserve distance in passable prefix; 1 iff active after all rows (else 0). | [ScanRule true](../rv32/glide/ScanProof.lean) |
| fieldScan | Array domain below, initial arrival margin (0 if unknown). Minimum arrival/interior margin; first limiting distance (0 for arrival). A gap yields margin 0. | [ScanRule false](../rv32/glide/ScanProof.lean) |
| smooth | All three reaches ≤80,000. min(center, floor((left+2center+right)/4)). Never increases the center. | [SmoothRule](../rv32/glide/Rules.lean) |

Point: let N=min(d,2000)×r, Q=N at a field and min(N,600000) otherwise.
Let H=20a−2dv. Low=2,000,000,000+H−20g−Q. High=3 if unknown, 0 if
H<130,272,000 or H<20g+Q, 1 if H<20g+N, otherwise 2.
Status 2 denotes full reserve; 1 transit with reduced reserve. Treat a
field's margin separately from the radial altitude floor.

Scan arrays: `count` is the supplied number of readable aligned 32-bit
ordinary-memory words, immutable during execution. Each is a height code
or gap. Stride is positive; count×stride≤80,000 and
count×stride×rate≤750,000,000. Row i (one-based) occurs at i×stride.
Ray starts (reach=0, active=1). It freezes forever at the first gap,
floor breach or interior clearance failure. Field starts (arrival,0),
keeps the first strict minimum using the interior reserve cap, and marks
a gap as zero. All count rows are read, including after a blocker. Unused
argument positions in the raw ABI should be passed zero. The last distance
must be planned by the caller; a scan is not a proof of unsampled terrain.

## Conversion and terrain addressing

| Routine | Domain and result | Formal rule |
| --- | --- | --- |
| quant | Binary32 encoding with stored exponent ≤144, scale 1–10,000, arbitrary bias. Floor; ceiling of exact represented value × scale plus bias, modulo 2³². Adjacent or equal endpoints within one tick of that value if the rebased endpoints fit. | [QuantRule](../rv32/glide/QuantProof.lean) |
| nearest | Binary32 exponent ≤143, scale 1–10,000. Nearest integer with magnitude ties away from zero, returned as a signed word; error ≤ half a tick. | [NearestRule](../rv32/glide/Nearest.lean) |
| cell | Width W 1–1,296,000, row ≤W/2, col≤W; deltas are floored signed offsets biased by 65,536 in 0–131,071. Valid row (below W/2) or UINT32_MAX; modulo-W column. | [CellRule](../rv32/glide/TileProof.lean) |
| vertex | W as above, row<W/2, col<W, corner 0–3 NW/NE/SW/SE. Exact chunk index (row/256)×65536+col/256 after corner and longitude wrap; offset (row%256)×256+col%256. | [VertexRule](../rv32/glide/TileProof.lean) |
| peak | Four signed metre samples biased by 32,768, low water bit, 65,536 for a gap. Let top be greatest code with its low bit cleared. If 12,956≤top<65,536, return 53,600+ceil((top−12,956)×125000/381); else 20,000,001. High=top. All four words ≤65,536. | [PeakRule](../rv32/glide/TileProof.lean) |

The corner maximum bounds a weighted average of those corners, not
unsurveyed obstructions. Projection, cache identity and data acquisition
belong to the host.

## Ranking and decisions

| Routine | Domain and result | Formal rule |
| --- | --- | --- |
| levels | Margin code 1,800,000,000–2,400,000,000, level 0–4,800,000. floor((code−1,800,000,000)/125); 1,800,000,000+125×level. | [LevelsRule](../rv32/glide/Scaling.lean) |
| priority | Level L, surface S≤2, length K≤3, incumbent I and admitted A flags. If A=0 return 0. Let J=L+4000I, tier=0 if L<1,600,000 else 1+12×min(3,floor((J−1,600,000)/8000))+4S+K. Return 1+5,000,000×tier+J. Reachable rows outrank short rows. | [PriorityRule](../rv32/glide/Choice.lean) |
| bestScan | 0–65,535 readable immutable keys; first six arguments zero. Return first one-based maximum index or 0 for all zero/empty; maximum key or 0. | [BestRule](../rv32/glide/Choice.lean) |
| settleChoice | Winner, incumbent and rival one-based indices (0 absent), winner/incumbent levels, since and now tick. Unless a genuine contest, select winner immediately. Short incumbent versus reachable winner is not a contest. If same rival persisted ≥3000 ms select winner; else retain incumbent. High=0 clear, 1 keep rival epoch, 2 start new epoch. | [SettleChoiceRule](../rv32/glide/Latches.lean) |
| eligible | Candidate identifier (65,535 none), alternate/current margin code, current≤2,400,000,000, tight flag. Return candidate exactly if tight, current≤2,200,000,000, alternate≥2,000,000,000 and alternate≥current+1,000,000; else 65,535. | [EligibleRule](../rv32/glide/Rules.lean) |
| thresholds | Level, previous reached flag. Low=enter at ≥1,601,600 or retain at ≥1,600,000; high=level≥1,603,200. | [ThresholdsRule](../rv32/glide/Filters.lean) |
| pace | Two ticks, last and current level. Last=0 denotes startup: return 3000; current. Otherwise clip unsigned elapsed to 200–5000; last. | [PaceRule](../rv32/glide/Scaling.lean) |
| filterStep | Filtered, last and current levels, trend, elapsed 0–5000 ms. Exact smoothing and trend formulas below. Returns bounded level; bounded trend. Positive elapsed strictly decreases distance to stationary distinct input, without overshoot. | [FilterStepRule](../rv32/glide/Filters.lean) |
| hold | State 0–3 (active bit 1, timing bit 0), set/clear flags, delays, since and now ticks. If desired transition ceases, cancel timing retaining active bit. First desired observation starts timing. Subsequent desired observation at or beyond delay toggles active, with one rising edge bit 2 (result 6). Returns state; epoch. Mask result to low two bits before reuse. | [HoldRule](../rv32/glide/Latches.lean) |
| projection | Filtered level m, trend t, seconds s≤240, short-active flag. Let F=4m+t×s, B=6,400,000+65,536×s. Low=1 iff m≥1,600,000, t<65,472, short inactive and F<B; high=1 iff F≥B+19,200. | [ProjectionRule](../rv32/glide/Filters.lean) |
| alert | Filtered level, completed short and shrinking latch outputs (including rising edge). Low=tight if level<1,604,800 or either encoded latch≥2. High=2 if short encoded latch>3, else 1 if shrinking latch>3, else 0. | [AlertRule](../rv32/glide/Filters.lean) |

For filterStep let d be elapsed, D=min(d,3000), a=filtered and m=current.
The new level is (a×(3000−D)+m×D)/3000, rounded toward m. Let
u=floor((trend×(15000−d)+65536×d+7500)/15000).
Trend output is clip(floor((15u+4(m−last)+7)/15),0,131072).
These are discrete policy choices rather than independently validated
aircraft dynamics. The host chooses set/clear delays and manages epochs.

For the complete machine conditions and proof boundary, see
[ASSURANCE](ASSURANCE.md). For the original linked-build requirements and
WAMR comparisons see the [original statements](../rv32/glide/README.md)
and [scan and numerical rules](../rv32/glide/CHAIN.md).
