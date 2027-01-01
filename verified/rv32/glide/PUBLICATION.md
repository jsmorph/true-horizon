# Result publication between the two cores

**Claim.** For the [recorded P4 image](evidence.json), a completed post
transfers the writer's slot and returns a different slot for the next
sweep. An empty poll leaves ownership unchanged. After a positive poll the
reader takes the newest complete post at the exchange, including any
replacement posted since the poll. Intermediate results may be skipped.
There is no delivery deadline.

## Protocol

The [staged worker](WORKER.md) writes directly into its back buffer, including when a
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
| [relay_image](Relay.lean) | One compiled post precedes a successful poll. Zero or more completed posts may replace that result while the reader is paused. The theorem constructs the intermediate memory and derives the token, front pointer and all 960 bytes of the last result. |
| [retain_image](Relay.lean) | Any finite sequence of further posts leaves the acquired bytes intact until the next take. This supplies the retention condition for those writer operations. |
| [at_post](Capture.lean) | With no replacement before take, start directly from the producer's memory. The acquired bytes are the actual worker bytes. The resulting ownership permits further posts. |

**Interleaving model.** The reader prefix through the load and flag test
leaves memory unchanged. Each intervening sweep supplies new bytes for
its private slot. The model places them at the stored back index. Both
linked post sites execute the token exchange and store the next back
index. The resumed reader uses this resulting memory. The initial
producer needs no precondition on the old payload. The proof derives
the pending bytes at resumption.

This is a construction for the specified schedules. It assumes correct
producer entry registers, including the private index, and models each
completed sweep as a replacement confined to the back slot in shared
storage. Other firmware operations must respect this isolation. It
does not prove that a scheduler only produces such traces or analyze
all weak-memory behaviors. The instruction windows use [the recorded
global addresses](Owners.lean) and the installed caller code. The
reader must enter with the correct global pointer. The pool must be
allocated, disjoint from control words and large enough for three
nonoverlapping objects without address wrap. [low_region](Relay.lean)
gives one sufficient address bound.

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

[Shared-memory replay](RelayReplay.lean) exercises 120 linked schedules.
It spans all six assignments of distinct owners, both initial flag values,
both producer sites and zero through four intervening posts. Two subsequent
posts must leave the result intact. Six additional polls check empty
mailboxes. This matrix is separate from the theorem for unbounded finite
sequences and the desktop stress test.
