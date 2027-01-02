# Destination comparison on the ESP32-P4

**Verification statement G32.** For the [recorded application and ELF](evidence.json),
start at 0x40104064 with the held result in x18 and the panel in x27.
Under the memory and ROM conditions below, [route](GeoRoute.lean) proves
the exact next instruction address and the destination pointer for every
pair of binary64 coordinates. A nonzero presence byte and two successful
comparisons are necessary and sufficient to reach 0x401040ea with x20
equal to x18 + 920. Every other case enters the listed search at
0x4010432e. The incoming comparison register is unrestricted.

| Condition in execution order | Steps to exit | ROM returns | Stack bytes written relative to x2 |
| --- | ---: | ---: | --- |
| Presence byte is zero | 2 | 0 | None |
| Latitude fails | 25 | 2 | 64–71 |
| Latitude passes and longitude fails | 43 | 4 | 64–79 |
| Both pass | 44 | 4 | 64–79 |

A step is one decoded application instruction or one modeled ROM return.
These counts say nothing about latency. The [image proof](GeoImage.lean)
checks all 40 instruction starts in 134 bytes, both halves of the constant
at 0x401e0270 and both file views. [Execution](GeoMachine.lean) uses the
P4 model for full integer instructions, the compressed register model
and explicit byte and stack operations. The proof follows both AUIPC/JALR
pairs on each axis to their absolute addresses and back via x1.

## Comparison requirement

Result byte 896 indicates presence. The result coordinates at 904 and
912 are compared with panel coordinates at 872 and 880 respectively.
Let T be the binary64 number with bits 0x3f1a36e2eb1c432d and P its
immediate predecessor. [Near](Double.lean) requires both operands to be
finite and their exact absolute difference to be at most (P + T) / 2.
The proof uses integer units of 2 to the power −1074. T is the nearest
binary64 value to one ten-thousandth. The predecessor is even, so the
midpoint rounds down and passes the strict comparison with T.

| Review question | Evidence |
| --- | --- |
| Are these the actual operands and the absolute difference? | [Loads](GeoLoad.lean), [subtraction and sign mask](GeoSub.lean), [stack round trip and compare](GeoSpill.lean) and [axis](GeoAxis.lean) follow the registers, both halves of each value and all eight spill bytes. |
| Does the result survive the first comparison? | [Frame and longitude](GeoAxis.lean) prove that every byte outside the four possible stack words survives and that the second pair of inputs comes from the initial memory. Registers x2, x9, x18, x24 and x27 survive both axes. |
| Does the sign mean the required decision? | [Midpoint](Double.lean) derives the comparison from nearest-even rounding. [Branch execution](GeoBranch.lean) tests the signed result including the most negative word. NaN and infinite inputs fail. Either zero sign is accepted against zero. |
| Is the arithmetic contract realizable? | [Binary search and nearest choice](GeoRound.lean) and [model_correct](GeoModel.lean) give an executable witness for all input encodings. It models only the arithmetic observations needed by this caller. |
| Does the UI use the same version? | [Selection](GeoSelect.lean) derives the decision from the acquired bytes and original panel inputs. [Update](GeoUpdate.lean) composes it with publication, later posts and the [sampled decision](CONTINUITY.md). The [screen update](SCREEN.md) continues execution from the actual branch exit, through the search when required and into the display instructions. |

## A boundary case for requirements review

Take a present destination with latitude T, requested latitude
`0x1.8p-68` and identical finite longitudes. The exact latitude
difference is **below 0.0001 degree**, yet the subtraction rounds to T
and the aircraft code searches the list. Changing the request to
`0x1p-67` gives the exact midpoint and selects the destination.
[decimal_edge](Double.lean) proves the first inequality and both decisions.
The [C++ tests](GeoCases.h) reproduce them in stock and staged code.
This distinguishes an exact decimal specification from the linked
floating calculation. No operational impact or intended decimal policy
is inferred.

## Conditions and exclusions

- The installed bytes and constant must match the images. The [map](GeoAxis.lean)
  requires ordinary aligned word storage, a readable presence byte and
  disjoint scratch words for the 960 result bytes and panel offsets 872–897.
  The result and current panel inputs must remain coherent during execution.
- The ROM is separate from the application. At 0x4fc008ac the subtraction
  must satisfy [Rounded](Double.lean) on magnitudes. Overflow may give a
  nonfinite value only above the largest finite magnitude. A nonfinite
  operand yields a nonfinite result. At 0x4fc008a0 the comparison against T
  must return a negative signed word exactly for smaller absolute values.
  Both routines return normally, preserve callee-saved registers and have
  no observable RAM or device effects. Other volatile results can be
  arbitrary. Neither the ROM bodies nor exception flags have been proved.
- [Update](GeoUpdate.lean) requires a sampled destination whenever the
  published presence byte is nonzero. The coordinate source, identity of
  the real location, geographic adequacy of the rectangular tolerance and
  continuity across the longitude wrap are outside this claim. The
  [remaining host contracts](CONTINUITY.md) still apply.

## Reproduction

Run `make -C verified core-p4-glide-check` with the matching build.
[GeoReplay](GeoReplay.lean) crosses 12 fixed vectors per axis with both
presence states. It checks the branch, step count, stack, preserved
registers and all 960 result bytes in 288 runs, including stale x10 values.
It also checks 15 unmapped addresses, the byte guard and the 14 word
device events. [Paired mutations](continuity_faults.py) alter 12 code
sites and both constant words in both images. Each case must fail at
the named proof after a clean control. [SweepReplay](SweepReplay.lean)
combines the four paths with both publishers, two input sets and zero
or three later publications. The host and linked tests are separate
from the WAMR integer reference.
