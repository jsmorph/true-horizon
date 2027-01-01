module
public import Horizon.PassageCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Passage

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  linePass : Entry m "linePass" 2 4 1
    (fun (a,b,c,d) => Horizon.linePass a b c d)
  arcPass : Entry m "arcPass" 3 4 1
    (fun (a,b,c,d) => Horizon.arcPass a b c d)
  interceptPass : Entry m "interceptPass" 4 6 1
    (fun (a,b,c,d,e,f) => Horizon.interceptPass a b c d e f)
  altitudePass : Entry m "altitudePass" 5 3 1
    (fun (a,b,c) => Horizon.altitudePass a b c)
  holdGates : Entry m "holdGates" 6 5 3
    (fun (a,b,c,d,e) => Horizon.holdGates a b c d e)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.linePass.pure⟩,
    ⟨?_, ?_, compiled.arcPass.pure⟩,
    ⟨?_, ?_, compiled.interceptPass.pure⟩,
    ⟨?_, ?_, compiled.altitudePass.pure⟩,
    ⟨?_, ?_, compiled.holdGates.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

structure Behavior (m : Wasm.Module) : Prop where
  straight : ∀ e s (x d l p : UInt64), l.toNat ≤ 11000000 →
    ∃ z, Call m e s "linePass" (x,d,l,p) z ∧ LinePassModel x d l p z
  curve : ∀ e s (x d l p : UInt64),
    ∃ z, Call m e s "arcPass" (x,d,l,p) z ∧ ArcPassModel x d l p z
  intercept : ∀ e s (n g a x l t : UInt64), x.toNat ≤ 800000000000000 →
    l.toNat ≤ 11000000 → t.toNat ≤ 1000000 →
    ∃ z : UInt64, Call m e s "interceptPass" (n,g,a,x,l,t) z ∧ (z = 1 ↔ InterceptModel n g a x l t)
  climb : ∀ e s (a t d : UInt64), a.toNat ≤ 200000 →
    ∃ z : UInt64, Call m e s "altitudePass" (a,t,d) z ∧
      (z = 1 ↔ (t = 0 ∧ 2000000 < d.toNat) ∨ (t ≠ 0 ∧ a ≠ 0 ∧ t.toNat ≤ a.toNat+50))
  hold : ∀ e st (s o l a d : UInt64), l.toNat ≤ 11000000 →
    ∃ z, Call m e st "holdGates" (s,o,l,a,d) z ∧ GatesModel s o l a d z

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  straight e s x d l p hl := ⟨_,h.linePass.call e s (x,d,l,p),line_pass_spec x d l p hl⟩
  curve e s x d l p := ⟨_,h.arcPass.call e s (x,d,l,p),arc_pass_spec x d l p⟩
  intercept e s n g a x l t hx hl ht :=
    ⟨_,h.interceptPass.call e s (n,g,a,x,l,t),intercept_pass_spec n g a x l t hx hl ht⟩
  climb e s a t d ha := ⟨_,h.altitudePass.call e s (a,t,d),altitude_pass_spec a t d ha⟩
  hold e st s o l a d hl := ⟨_,h.holdGates.call e st (s,o,l,a,d),gates_spec s o l a d hl⟩

file_theorems passage compiled "../build/passage.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/passage.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ passage_file passage_file_decode

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Passage
