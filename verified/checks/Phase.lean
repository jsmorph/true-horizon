module
public import Horizon.PhaseCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Phase

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  tick32 : Entry m "tick32" 2 2 1
    (fun (a,b) => Horizon.tick32 a b)
  watch : Entry m "watch" 3 4 2
    (fun (a,b,c,d) => Horizon.watch a b c d)
  fastEnough : Entry m "fastEnough" 4 5 1
    (fun (a,b,c,d,e) => Horizon.fastEnough a b c d e)
  blindRun : Entry m "blindRun" 5 4 1
    (fun (a,b,c,d) => Horizon.blindRun a b c d)
  evidence : Entry m "evidence" 6 6 1
    (fun (a,b,c,d,e,f) => Horizon.evidence a b c d e f)
  confirmFlight : Entry m "confirmFlight" 7 5 3
    (fun (a,b,c,d,e) => Horizon.confirmFlight a b c d e)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.tick32.pure⟩,
    ⟨?_, ?_, compiled.watch.pure⟩,
    ⟨?_, ?_, compiled.fastEnough.pure⟩,
    ⟨?_, ?_, compiled.blindRun.pure⟩,
    ⟨?_, ?_, compiled.evidence.pure⟩,
    ⟨?_, ?_, compiled.confirmFlight.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  elapsed : ∀ env store (b n : UInt64) (x dt : Nat),
    b.toNat = x % 4294967296 → n.toNat = (x+dt) % 4294967296 → dt < 4294967296 →
    ∃ d : UInt64, Call m env store "tick32" (b,n) d ∧ d.toNat = dt
  advisory : ∀ env store (s a d p : UInt64), WatchInv s a → d.toNat < 4294967296 →
    ∃ y, Call m env store "watch" (s,a,d,p) y ∧ WatchStep s a d p y
  missing : ∀ env store (a d f h : UInt64), a.toNat ≤ 10001 → d.toNat < 4294967296 →
    ∃ y, Call m env store "blindRun" (a,d,f,h) y ∧ BlindStep a d f h y
  -- Neither decision can fire on the first observation, even at clock zero.
  first : ∀ env store (d : UInt64),
    Call m env store "watch" ((0 : UInt64), (0 : UInt64), d, (1 : UInt64))
      ((1 : UInt64), (0 : UInt64)) ∧
    Call m env store "blindRun" ((0 : UInt64),d,(1 : UInt64),(0 : UInt64)) (1 : UInt64) ∧
    Call m env store "evidence" ((0 : UInt64),(601 : UInt64),(0 : UInt64),
      (0 : UInt64),(1 : UInt64),(1 : UInt64)) (0 : UInt64)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  elapsed env store b n x dt hb hn hd :=
    ⟨_, h.tick32.call env store (b,n), tick_spec b n x dt hb hn hd⟩
  advisory env store s a d p hs hd :=
    ⟨_, h.watch.call env store (s,a,d,p), watch_spec s a d p hs hd⟩
  missing env store a d f g ha hd :=
    ⟨_, h.blindRun.call env store (a,d,f,g), blind_spec a d f g ha hd⟩
  first env store d := by
    refine ⟨?_, ?_, h.evidence.call env store (0,601,0,0,1,1)⟩
    · simpa [Horizon.watch] using h.watch.call env store (0,0,d,1)
    · simpa [Horizon.blindRun] using h.blindRun.call env store (0,d,1,0)

file_theorems phase compiled "../build/phase.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/phase.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ phase_file phase_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Phase
