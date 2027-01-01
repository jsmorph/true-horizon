# Result publication between the two cores

**Claim.** For the [recorded P4 image](evidence.json), a completed post
transfers the writer's slot and returns a different slot for the next
sweep. An empty poll leaves ownership unchanged. After a positive poll the
reader takes the newest complete post at the exchange, including any
replacement posted since the poll. Intermediate results may be skipped.
There is no delivery deadline.

## Protocol

The staged worker writes directly into its back buffer, including when a
sweep takes multiple requests. The reader holds the front buffer. A single
aligned 32-bit token contains the third index (0, 1 or 2) and bit 2 for an
unread result. The initial indices are back 0, front 1 and middle 2, with
nothing unread. No result copy occurs in the publication path.

| Requirement | Evidence |
| --- | --- |
| Keep the three owners distinct and retain the reader's data during a post | [publish_rule and schedule](Channel.lean) apply to arbitrary payloads and finite schedules. Each post may replace the pending result. |
| Release the completed back slot and acquire a new back slot | [publish_image](Atomic.lean) checks all four instructions through return, the new token and the old token masked to an index. |
| Never consume a stale index observed by the poll | [poll_image and take_image](Atomic.lean) check both paths. The successful path splits at the atomic instruction. The second part uses the token after any finite number of intervening posts. The initial load only tests the flag. |
| Use the linked instruction encodings | [Fetch proofs](ports.py) check both file views in Lean. Each exchange must decode as AMOSWAP.W with acquire and release bits set. |

## Caller and payload evidence

| Linked path | Exact guarantee |
| --- | --- |
| [producer_image](Owners.lean) | From either call to `horizon_publish` through the store of the returned back index, only the token and private back word can change. The worker path also reads its statistics counter. |
| [post_payload](Exchange.lean) | If a completed slot contains the specified bytes before the call, the new pending slot contains all those bytes. The held front slot remains intact. |
| [empty_image](Receive.lean) | From the front-index load through the empty branch, the consumer leaves memory unchanged in an uninterrupted execution. An overlapping post can be observed on the next poll. |
| [exchange_image](Exchange.lean) | From that same load to the exchange, then from exchange through the front-index and pointer stores, the compiled consumer selects the last complete pending result. The pointer is the pool base plus 960 times its slot number. All 960 bytes correspond to that post. |
| [Held.packet](Exchange.lean) and [held_ballot](Held.lean) | Under retention, the consumer reads the count and fields of that payload. [The field and watch specification](ASSEMBLY.md) states the rest of the input contract. |

The producer theorem establishes the pending-byte condition. The
consumer theorem takes it at the exchange, after any intervening posts.
The proof allows a different memory image at that boundary. It requires
that the token, slot and pool still agree. The proof does not derive a
scheduler trace or a weak-memory execution of the entire firmware.
The instruction windows use [the recorded global addresses](Owners.lean)
and the installed caller code. The writer must enter with the right
address and owner. The reader must enter with the correct global pointer.
The result pool must be allocated, disjoint from control words and large
enough for three nonoverlapping objects, without address wrap.

**Scope.** One nonreentrant producer and one nonreentrant consumer use
three distinct, live result objects. Each uses only its current slot.
Completion of a write precedes the post. After exchange an owner must
finish updating its private index before starting its next operation.
The token is in ordinary coherent memory supporting aligned atomic word
exchanges. No other agent writes the token or mutates a published slot.

[The machine specialization](model.py) models the exchange as a single
indivisible transition. The model assumes the platform supplies the
visibility and ordering needed to use that interleaving, including for
the result payload in external RAM. See the [RISC-V unprivileged ISA,
atomic operations and memory ordering](https://docs.riscv.org/reference/isa/v20240411/_attachments/riscv-unprivileged.pdf).
The proof does not verify cache coherence, the operating system, compiler
barriers outside the entry points, allocation or the physical processor.

**Tests.** The [host harness](TransferTests.h) uses C++ atomic builtins
and two threads. It requires increasing serials, all 64 payload words
from the same post and receipt of the last of 60,000 posts. The separate
[instruction replay](PortReplay.lean) covers each legal middle index,
freshness value and distinct owner on both entries. Host stress is
evidence about the protocol on the host only.
