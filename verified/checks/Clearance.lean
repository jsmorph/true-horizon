module
public import Horizon.ClearanceCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Clearance

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  ceiling5 : Entry m "ceiling5" 2 1 1 Horizon.ceiling5
  arriving : Entry m "arriving" 3 6 1
    (fun (a,b,c,d,e,f) => Horizon.arriving a b c d e f)
  floor42 : Entry m "floor42" 4 1 2 Horizon.floor42
  buffers : Entry m "buffers" 5 3 3
    (fun (a,b,c) => Horizon.buffers a b c)
  recoveryHeight : Entry m "recoveryHeight" 6 3 1
    (fun (a,b,c) => Horizon.recoveryHeight a b c)
  pullGain : Entry m "pullGain" 7 3 1
    (fun (a,b,c) => Horizon.pullGain a b c)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.ceiling5.pure⟩,
    ⟨?_, ?_, compiled.arriving.pure⟩,
    ⟨?_, ?_, compiled.floor42.pure⟩,
    ⟨?_, ?_, compiled.buffers.pure⟩,
    ⟨?_, ?_, compiled.recoveryHeight.pure⟩,
    ⟨?_, ?_, compiled.pullGain.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  arrival : ∀ e s (k d h a w i : UInt64), h.toNat ≤ 1000000 →
    ∃ y : UInt64, Call m e s "arriving" (k,d,h,a,w,i) y ∧ (y = 1 ↔ Arrival k d h a w i)
  floor : ∀ e s (d : UInt64), ∃ y, Call m e s "floor42" d y ∧ FloorModel d.toNat y
  loss : ∀ e s (margin v t : UInt64), margin.toNat ≤ 762000 → v.toNat ≤ 30000 → t.toNat ≤ 6 →
    ∃ y : UInt64, Call m e s "recoveryHeight" (margin,v,t) y ∧
      HeightModel margin.toNat v.toNat t.toNat y.toNat
  gain : ∀ e s (d t l : UInt64), d.toNat ≤ 20000 → t.toNat ≤ 80 →
    ∃ y : UInt64, Call m e s "pullGain" (d,t,l) y ∧ GainModel d.toNat t.toNat l.toNat y.toNat
  -- Feed both actual output margins to the actual height calculation.
  pair : ∀ e s (p d h v : UInt64), v.toNat ≤ 30000 →
    ∃ (b : UInt64 × UInt64 × UInt64) (c w : UInt64), Call m e s "buffers" (p,d,h) b ∧
      Call m e s "recoveryHeight" (b.1,v,(6 : UInt64)) c ∧
      Call m e s "recoveryHeight" (b.2.1,v,(if p = 0 then 4 else 2 : UInt64)) w ∧
      HeightModel b.1.toNat v.toNat 6 c.toNat ∧
      HeightModel b.2.1.toNat v.toNat (if p = 0 then 4 else 2) w.toNat

theorem API.behavior {m : Wasm.Module} (api : API m) : Behavior m where
  arrival e s k d h a w i hh :=
    ⟨_, api.arriving.call e s (k,d,h,a,w,i), arriving_spec k d h a w i hh⟩
  floor e s d := ⟨_, api.floor42.call e s d, premature_floor_spec d⟩
  loss e s m v t hm hv ht :=
    ⟨_, api.recoveryHeight.call e s (m,v,t), height_spec m v t hm hv ht⟩
  gain e s d t l hd ht := ⟨_, api.pullGain.call e s (d,t,l), gain_spec d t l hd ht⟩
  pair e s p d h v hv := by
    let b := Horizon.buffers p d h
    obtain ⟨_, _, add, hc, hi⟩ := buffers_spec p d h
    have hw : b.2.1.toNat ≤ 762000 := by unfold b; omega
    refine ⟨b, _, _, api.buffers.call e s (p,d,h), api.recoveryHeight.call e s (b.1,v,6),
      api.recoveryHeight.call e s (b.2.1,v,if p = 0 then 4 else 2),
      height_spec _ _ _ hc hv (by decide), ?_⟩
    split <;> exact height_spec _ _ _ hw hv (by decide)

file_theorems clearance compiled "../build/clearance.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/clearance.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ clearance_file clearance_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Clearance
