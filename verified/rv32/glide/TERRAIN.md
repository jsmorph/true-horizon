# Terrain addresses, radial reach and field clearance

**What is proved.** For the linked P4 code identified in [the build record](evidence.json),
[three theorems](Survey.lean) follow execution from C++ function entry to the
caller's return address. They establish the results in packet memory, including
the calculations, the arguments and results of each internal call, stack
restoration and the number of steps. No intermediate call trace is supplied.

| Entry and theorem | Input | Result |
| --- | --- | --- |
| `horizon_grid` · `grid_image` | Integer origin and grid width, binary32 row and column offsets in [−65,536, 65,536) | Floor both signed offsets. Wrap the column modulo width. Reject a cell whose top row is outside [0, width/2) with marker 0xffffffff. Otherwise store all four tile rows, tile columns and offsets within 256 × 256 tiles, including crossings of the longitude seam. Ignore the triples on rejection. |
| `horizon_ray` · `reach_image` | Start, loss rate, reserve, stride and a matching array of height codes | Derive the exclusive end from altitude and loss rate. Store the distance obtained by folding the reference ray rule over the planned samples. A blocked or missing row ends the clear prefix. Later clear rows cannot reopen it. |
| `horizon_field` · `clearance_image` | Same route inputs plus destination distance and elevation | Store the lowest score and its location, including arrival. A score ≥2,000,000,000 is equivalent to nonnegative arrival margin and clearance at every planned sample. Any missing row forces the unjudged score zero. |

**Preconditions.** The [memory layout](Bridge.lean) supplies mapped code, a valid
return address, writable disjoint packet and stack slots, and the stated
platform semantics. Width is 1–1,296,000, origin row 0–⌊width/2⌋ and column
0–width. [Route bounds](Ground.lean) are inclusive. Start and destination
height codes are at most 20,000,000, reserve at most 5,000 ft, loss rate
1–50,000 ft/NM, end 1–80,000 and destination distance 0–80,000 in
thousandths of a nautical mile. Distance times rate is at most 750,000,000
for a field. The field end excludes the final 250 distance units, with a
minimum end of one.

For a radial, [Extent](TerrainSpec.lean) specifies the acquired grid.
The compiled code recomputes the cutoff. For positive distance d in
milli-NM, a sample lies inside it exactly when d < 80,000 and
d × rate + 65,136,000 ≤ 10 × start. Thus the −400 ft floor is inclusive
and 80 NM is exclusive. [path_reach](Trip.lean) connects this condition
to flight output memory and the returned clear-prefix distance.

The [input array](ScanBridge.lean) is readable and disjoint from the stack
and packet. It has one height or gap code (20,000,001) for each positive
multiple of the stride below the end whose product with rate is at most
750,000,000. The compiled planner derives the count, including zero. The
proof checks every array read during the scan and allows the step count
to vary with length. The [clearance equation](Ground.lean) compares the
arrival loss, destination height and tapered reserve with start height
in units of 1/2,000 ft, then takes the minimum over the route.

**From addresses to a returned peak.** [tile_image](TileChain.lean)
starts at a grid entry. The host contract supplies a stable view of raw
samples in 0–65,536, a gap on a rejected row, or a peak entry with the
values read at the returned triples in order. The peak return is written
to the array. Given a non-gap array element, the proof derives the two
executions, an accepted cell, absence of the raw miss sentinel, and an
upward-rounded code bounding each decoded corner. [reachable_tiles](TileChain.lean)
derives this for every sample of a reachable profile with such a contract.

**Where evidence stops.** The panel supplies projection and terrain data.
Tile fetching, interpreting absent tiles as
water, mapping loading tiles to gaps and filling the array between calls
are tested host behavior. The proofs establish neither the quality of those
data nor clearance between samples. See the [interval assumptions](Envelope.lean).

**Reproduction.** Run `make core-p4-glide` under `verified`. The
[synthetic cases](TileTests.h) include seam, boundary, empty and missing
data cases. [Replay](Replay.lean) compares 96 grid, 116 ray and 149 field
packets with the linked instructions. [Negative checks](reject.py) regenerate
proofs after changing a vertex index, distance load or stride load in both
images. Each must fail at the affected handoff.
