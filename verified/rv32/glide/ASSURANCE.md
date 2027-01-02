# Glide executable verification ledger

This ledger applies to the experimental linked application and ELF named in
[evidence.json](evidence.json). It is a statement of the present proof
boundary for the glide calculation and dispatch path. It is not an
operational approval or a claim that flight use is safe.

A linked-instruction theorem establishes a requirement for all states
meeting its stated premises in the specified machine model. A projected
instruction theorem omits parts of machine state or execution. A test
covers only the executed cases. Environmental promises must be discharged
by another proof or justified as explicit assumptions for the intended
operation. They remain open until this happens.

| Area | Executable proof achieved | Remaining safety-relevant work |
| --- | --- | --- |
| Flight performance and wind | [Native integer flight and numerical contracts](PERFORMANCE.md) | [Packet construction](PACKET_HEAD.md) proves the actual linked packet stores and two trigonometric call arguments. Input filtering and the production of their operands from sensors and selected aircraft profile, the two libm implementations, physical applicability and conservative error budget remain open. |
| Terrain clearance and reachability | [Linked grid, ray, tile and field computations](TERRAIN.md). The [route error proof](RouteError.lean) bounds the result for its specified sample locations. | Terrain data identity, actual coverage and gaps, intervening terrain between discrete samples, coordinate conversion and acquisition. |
| Worker field score and returned field | [Worker](WORKER.md) proves the linked copies. [Worker time](WORKER_TIME.md) proves the binary32 time computation. [Native flight to worker copy](WORKER_RETURN.md) derives the actual ground-speed word, distance restore, linked returns and exact copied seconds. [Terrain score](SCORE_EXECUTABLE.md) connects the native field result, score conversion call, result stores, and actual second path call. | The nonzero signed conversion ROM body, earlier path setup and rejection code, and the original worker distance and terrain acquisition are still open. Integrate the actual time segment into the overarching score and publication proof, prove row identity and loop/count admission. |
| Publication and acquisition | [Publication](PUBLICATION.md) proves both post implementations, take, ownership and retention under the specified memory model. | Complete the proof from worker construction to the post, including destination admission, and validate platform memory ordering and concurrent-writer conditions. |
| Packet assembly and chooser | [Assembly](ASSEMBLY.md) and [selection](SELECTION.md) prove native assembly, ranking and election calls from admitted bytes. | All caller setup, field identity and validity conditions must hold at the reached input state. Complete the remaining primary UI path. |
| Destination eligibility | [Coordinates](COORDINATES.md) proves both branches of the binary64 comparison through the two ROM contracts. | ROM implementations or justified processor-library obligations, source coordinates and the intended geographic tolerance. |
| Search and display admission | [Screen](SCREEN.md) proves the first match, row loads, rejection, alternate history reload and chooser writeback under the stated bounds and separation. | Reject or prove unreachable malformed inputs in the complete host path. Prove validity and freshness of the actual field inputs. |
| Comparison and retention | [Comparison](COMPARISON.md) executes the intervening caller through its branches and direct stores, proving the protected bytes and live registers survive. | The clock and shadow call bodies, initial floating state, diagnostics and display requirements. |
| Watch seconds and dispatch | [Seconds](SECONDS.md) proves the linked clamp and quantizer. [Continuity](CONTINUITY.md) composes the acquired field, chooser, watch and selected dispatch continuation. | The physical meaning and freshness of the worker seconds word, complete scheduler and entry-state proof, exceptional behavior, outputs and deadlines. |
| Actual processor and operational conditions | Application and ELF matching, model-based executable proofs, WAMR comparison, synthetic replays, mutation tests and independent proof replay within its recorded scope. | Machine-model applicability, ROM and peripheral behavior, memory layout and concurrency, worst-case timing, hardware and system-level validation, agreed operational requirements and hazards. |

## Release boundary

The current build is an experimental verification target. The root
[screen_update](ScreenUpdate.lean) theorem is conditional on a sampled
worker history, the captured result's destination admission, reachable
memory and storage conditions, external call contracts and the prior
watch state. It ends at a dispatch continuation. It does not establish
a complete execution from raw aircraft observations to pilot-visible
and audible outputs.

The primary acceptance criterion for completing this effort is a
requirement tied to the exact executable, with concrete entry and exit
conditions, discharged intermediate assumptions and explicit trusted
dependencies. A large theorem count cannot substitute for that
criterion. The [reproduction and replay reports](README.md) identify
the proof checker and exactly which declarations were independently
checked. The known counterexamples and stated exclusions must remain
visible to reviewers.
