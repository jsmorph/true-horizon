# Airport selection in the linked P4 application

**Claim.** [Two execution theorems](Ballot.lean) start at the entry PCs
of the C++ ranking and chooser functions in [the recorded images](evidence.json).
Each ends on return to the saved address. They cover the stack, register
arguments, result words and all intermediate calls. Both assume the
[packet layout](Bridge.lean), installed code and a valid return address.

| Theorem | Admissible input | Guaranteed packet result |
| --- | --- | --- |
| `ranking_image` | Airport ID below 65,535. Margin code in [1,800,000,000, 2,400,000,000], surface 0–2, length 0–3 and incumbent bit 0 or 1. | Words 4 and 5 contain the floor in biased sixteenths and the [priority key](Selection.lean). The raw level reaches 1,600,000 exactly when the original score reaches 2,000,000,000. |
| `selection_image` | 0–12 corresponding keys and table rows. Skipped rows have zero key, zero raw level and absent ID. Slot 0 means absent. The one-based incumbent slot is at most the row count. The key array is readable and disjoint from the stack and packet. | Words 31–35 contain the first maximum nonzero slot or zero, settled slot, timer command, settled airport ID and top airport ID, respectively. If any admitted offer is reachable, the settled slot is nonzero, its airport ID is present and its raw margin is nonnegative. |

The key ranks reachability before incumbent credit. For reachable rows it
uses the capped 500 ft band, surface, length and credited margin. Credit is
250 ft. The [settlement rule](Selection.lean) switches immediately from a
short incumbent to a reachable challenger. Otherwise a competing winner
must persist for 3,000 ms. Command 2 starts a new rival timer, 1 retains
it and 0 clears the rival. Time differences use unsigned 32-bit subtraction.
Real elapsed time must be less than one full wrap for that interpretation.

**Data dependencies.** [The index proofs](ChoiceSpec.lean) derive the two
index bounds from the executed scan and settlement. They justify loads at
byte offsets 20, 72 and 144 plus four times the index, including slot zero. The
scan size is read from the packet. Its instruction count varies with length.
The proof does not assume the winning slot, the vote or an in-bounds result.

**Stored alternate.** The table retains the original score as well as
the raw sixteenths. [The gate](ChoiceSpec.lean) reads the settled slot's
raw level. At or above 1,600,000 it stores the ID and original score.
Below that threshold, including slot zero, it stores 65,535 and zero.
Words 49, 51 and 52 are the time, ID and score. Word 50 is preserved.
[Shared.load](Observation.lean) proves the next controller reads those
same words given the object address and byte stability between entries.

**Calling code.** [Assembly](ASSEMBLY.md) proves how the recorded
application admits and excludes rows, matches prior IDs, executes the
nested rank call and supplies the level, original score, ID and key arrays
in place. [held_ballot](Held.lean) derives the entry conditions of the
chooser from the result bytes and the compiled argument setup. For the
standalone chooser theorem the corresponding [table](Ballot.lean) remains
an input. The host must supply the intended fields and runway attributes,
maintain the correct exclusion and supply valid prior state. The [caller
proofs](CONTINUITY.md) check the actual loads and timer stores and derive
the retained words for the alternate path.
The equations do not establish field suitability or freshness.

**Checks.** The [host tests](DecisionTests.h) exercise 137 rank and 88
chooser packets, including empty, masked, tied and 12-slot lists, IDs
distinct from indices, a zero ID, wrap and 2,999/3,000/3,001 ms. The
[replay](Replay.lean) runs the extracted instructions and inspects memory
and registers. [Mutation tests](reject.py) substitute runway length for
incumbent credit and the challenger’s score for the incumbent’s. A third
mutation tests an ID for reachability in place of the raw level. The
regenerated argument proofs must reject all three.

## Calls across the linked image

[Site checks](Sites.lean) cover 82 single JAL calls and seven long
AUIPC/JALR pairs in this build. For the latter, the [model](model.py)
adds the upper immediate shifted by 12 to the first PC. JALR adds the
sign-extended lower immediate and clears bit zero. `longTransfer` proves
the two steps reach the checked target, set x1 to PC + 8 and preserve all
other registers, memory and device state. Both instructions are decoded
from matching ELF and application bytes. A negative test changes the
lower displacement in both files and the proposed immediate. The target
check must still reject it. These site checks apply if execution reaches
the site. The controller theorems additionally establish the execution
path within their stated regions.
