module
public import Horizon.StepperCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Stepper

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  activate : Entry m "activate" 2 6 3
    (fun (a,b,c,d,e,f) => Horizon.activate a b c d e f)
  moveLeg : Entry m "moveLeg" 3 7 3
    (fun (a,b,c,d,e,f,g) => Horizon.moveLeg a b c d e f g)
  legMemory : Entry m "legMemory" 4 4 3
    (fun (a,b,c,d) => Horizon.legMemory a b c d)
  holdRule : Entry m "holdRule" 5 2 1
    (fun (a,b) => Horizon.holdRule a b)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.activate.pure⟩,
    ⟨?_, ?_, compiled.moveLeg.pure⟩,
    ⟨?_, ?_, compiled.legMemory.pure⟩,
    ⟨?_, ?_, compiled.holdRule.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

structure Behavior (m : Wasm.Module) : Prop where
  command : ∀ e s (op i n p b old : UInt64), ∃ z, Call m e s "activate" (op,i,n,p,b,old) z ∧
    Activation op i n p b old z
  advance : ∀ e s (i n b mode ended a g : UInt64), i.toNat ≤ n.toNat → n.toNat ≤ 64 →
    ∃ z, Call m e s "moveLeg" (i,n,b,mode,ended,a,g) z ∧ Moves i n b mode ended a g z
  reset : ∀ e s (r p l a : UInt64), ∃ z : Cursor, Call m e s "legMemory" (r,p,l,a) z ∧
    (r = 1 → z = (0,0,0)) ∧ (r ≠ 1 → z = (p,l,a))
  hold : ∀ e s (t mode : UInt64), ∃ z : UInt64, Call m e s "holdRule" (t,mode) z ∧
    (z = 2 ↔ t = 20) ∧ (z = 1 ↔ t = 19 ∨ t = 21 ∨ (t = 22 ∧ mode ≠ 1)) ∧
    (t = 22 → mode = 1 → z = 0)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  command e s op i n p b old := ⟨_,h.activate.call e s (op,i,n,p,b,old),activate_spec op i n p b old⟩
  advance e s i n b old ended a g hi hn :=
    ⟨_,h.moveLeg.call e s (i,n,b,old,ended,a,g),move_spec i n b old ended a g hi hn⟩
  reset e s r p l a := ⟨_,h.legMemory.call e s (r,p,l,a),memory_spec r p l a⟩
  hold e s t mode := ⟨_,h.holdRule.call e s (t,mode),hold_rule_spec t mode⟩

file_theorems stepper compiled "../build/stepper.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/stepper.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ stepper_file stepper_file_decode

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Stepper
