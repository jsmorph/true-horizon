# Flight packet construction: verification statements

**Scope.** The statements below concern the exact linked experimental ESP32-P4 image and the instruction semantics in the cited modules, not a release or an authorization finding. They do not establish the physical validity of the incoming measurements, atmospheric approximation, or the external mathematical library routines. The full caller prologue and rejected-path initialization are separate obligations.

| ID | Executable boundary | Requirement and proved statement | Conditions and exclusions |
|---|---|---|---|
| G22f | 0x4001e5be–0x4001e5e4, 38 bytes | `PacketTail.complete` executes all 12 linked instructions through the JAL; `PacketTail.packet_word` specifies all 11 input words by index, and `PacketTail.outside` proves that no other address can change. `PacketTail.packet_to_copy` connects the exact result to the native flight-controller execution, C++ return, time calculation, worker epilogue, and listed or destination field copy. | Mapped aligned ordinary-memory stores, a non-wrapping, separate packet and caller frame, native-controller input domain and layout, later ordinary-memory accesses. The native controller's inputs are derived from the packet stores; these premises do not supply its output. The beginning of the packet, float operands at entry, and ambient machine/environment assumptions remain open. |
| G22g | 0x4001e598–0x4001e5be, 38 bytes (10 instructions, two linked call sites) | `PacketHead.cosine_call` and `PacketHead.sine_call` derive exact targets, call links, angle argument, and the three preceding wind/cosine stores. `PacketHead.head_to_tail` relates all 11 input words and the retained saved frame at the start of G22f to the initial registers and the two explicitly contracted library return words. `PacketHead.head_to_copy` connects those stages through the actual copied field. | The linked bodies at 0x401b835a (cosf) and 0x401b8464 (sinf) are **not** verified here. `TrigReturned` states normal return, preserved stack and result pointer, retained callee-saved floating registers, and bytewise retention of the caller's 496-byte live region. No error bound or correct-rounding claim for these functions is supplied. The word returned by each is still an explicit input to the proof. |
| G22k | 0x4000b208–0x4000b222, 26 bytes and data word at 0x401e08ac | [Finite.complete](FiniteResult.lean) executes the seven instructions of the actual linked isfinite(float) helper. For every binary32 input word it returns one exactly if the magnitude bits are at most 0x7f7fffff. The five incoming floating exception bits are restored; all non-clobbered registers and memory are retained. | The literal read must be mapped and contain the specified word. This does not yet discharge reachability through the caller's admission branches. |

The packet inputs are ordered as north wind, east wind, cosine of bearing, sine of bearing, true airspeed, glide ratio, altitude, arrival reserve, turn, minimum of initial and glide speeds, and the comparison selecting full initial speed. G22f binds the raw bits, including IEEE-754 minimum and ordered comparison behavior under the model. G22g shows precisely which stores and call arguments provide the first three words. It is not a proof of the trigonometric functions.

**Evidence.** [PacketFlightReplay](PacketFlightReplay.lean) executes 750
connected traces from the compiled packet tail for all 125 WAMR Flight
packets; input words 3–10 are poisoned before the stores. [PacketHeadReplay](PacketHeadReplay.lean)
adds 750 traces with all 11 words poisoned. The trigonometric returns
are modeled, not executed. [FiniteReplay](FiniteReplay.lean) compares
4,120 host classifications for all 32 incoming exception flag patterns
(131,840 linked traces) and rejects 64 denied literal reads. The
[recorded evidence and independent rechecks](README.md) identify the
actual byte binding, digest and scope. No proof of the entire C++
function or of the trigonometric libraries is asserted.
