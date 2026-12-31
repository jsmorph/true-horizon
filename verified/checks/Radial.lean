module
public import Horizon.RadialCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Radial

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  root32 : Entry m "root32" 4 1 1 Horizon.root32
  planarRange : Entry m "planarRange" 5 2 1
    (fun (a,b) => Horizon.planarRange a b)
  windForward : Entry m "windForward" 6 2 1
    (fun (a,b) => Horizon.windForward a b)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.root32.pure⟩,
    ⟨?_, ?_, compiled.planarRange.pure⟩,
    ⟨?_, ?_, compiled.windForward.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  root : ∀ e s (n : UInt64), ∃ r : UInt64, Call m e s "root32" n r ∧ RootWindow n r 1
  distance : ∀ e s (x y : UInt64), x.toNat ≤ 2000000000 → y.toNat ≤ 2000000000 →
    ∃ r : UInt64, Call m e s "planarRange" (x,y) r ∧ IsRange x.toNat y.toNat r.toNat
  forward : ∀ e s (v c : UInt64), v.toNat ≤ 2000000000 →
    ∃ f : UInt64, Call m e s "windForward" (v,c) f ∧ ForwardLimit v.toNat c.toNat f.toNat

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  root e s n := ⟨_,h.root32.call e s n,root_spec n⟩
  distance e s x y hx hy := ⟨_,h.planarRange.call e s (x,y),planar_spec x y hx hy⟩
  forward e s v c hv := ⟨_,h.windForward.call e s (v,c),forward_spec v c hv⟩

file_theorems radial compiled "../build/radial.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/radial.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ radial_file radial_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Radial
