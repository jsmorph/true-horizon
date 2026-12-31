module
public import Horizon.TurnsCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Turns

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  turnLead : Entry m "turnLead" 2 3 1
    (fun (a,b,c) => Horizon.turnLead a b c)
  holdSize : Entry m "holdSize" 3 3 2
    (fun (a,b,c) => Horizon.holdSize a b c)
  holdOut : Entry m "holdOut" 4 6 3
    (fun (a,b,c,d,e,f) => Horizon.holdOut a b c d e f)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.turnLead.pure⟩,
    ⟨?_, ?_, compiled.holdSize.pure⟩,
    ⟨?_, ?_, compiled.holdOut.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  lead : ∀ e s (v a b : UInt64), v.toNat ≤ 1000000 → a.toNat ≤ 1000000 →
    b.toNat ≤ 2000000 → ∃ n : UInt64, Call m e s "turnLead" (v,a,b) n ∧
      LeadModel v.toNat a.toNat b.toNat n.toNat
  outbound : ∀ e s (v d t a r x y : UInt64),
    v.toNat ≤ 1000000 → d.toNat ≤ 200000000 → t.toNat ≤ 12000 →
    a.toNat < 360000 → x.toNat ≤ 800000000000000 → y.toNat ≤ 800000000000000 →
    ∃ (z : UInt64 × UInt64) (p : UInt64 × UInt64 × UInt64), Call m e s "holdSize" (v,d,t) z ∧
      Call m e s "holdOut" (a,r,x,y,z.1,z.2) p ∧
      HoldSizeModel v.toNat d.toNat t.toNat z ∧ OutModel a r x y z.1 z.2 p

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  lead e s v a b hv ha hb := ⟨_,h.turnLead.call e s (v,a,b),turn_lead_spec v a b hv ha hb⟩
  outbound e s v d t a r x y hv hd ht ha hx hy := by
    let z := Horizon.holdSize v d t
    have size : HoldSizeModel v.toNat d.toNat t.toNat z := hold_size_spec v d t hv hd ht
    exact ⟨z,_,h.holdSize.call e s (v,d,t),h.holdOut.call e s (a,r,x,y,z.1,z.2),
      size,hold_out_spec _ _ _ _ _ _ ha hx hy size.2.2.1 size.2.2.2⟩

file_theorems turns compiled "../build/turns.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/turns.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ turns_file turns_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Turns
