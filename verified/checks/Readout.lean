module
public import Horizon.ReadoutCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Readout

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  higherFloor : Entry m "higherFloor" 2 2 1
    (fun (a,b) => Horizon.higherFloor a b)
  modeFlags : Entry m "modeFlags" 3 6 3
    (fun (a,b,c,d,e,f) => Horizon.modeFlags a b c d e f)
  turnFloor : Entry m "turnFloor" 4 5 1
    (fun (a,b,c,d,e) => Horizon.turnFloor a b c d e)
  steering : Entry m "steering" 5 7 1
    (fun (a,b,c,d,e,f,g) => Horizon.steering a b c d e f g)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.higherFloor.pure⟩,
    ⟨?_, ?_, compiled.modeFlags.pure⟩,
    ⟨?_, ?_, compiled.turnFloor.pure⟩,
    ⟨?_, ?_, compiled.steering.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def MaxCalls (m : Wasm.Module) (e : HostEnv Unit) (s : Store Unit) : List UInt64 → UInt64 → Prop
  | [], z => z = 0
  | x::xs, z => ∃ y : UInt64, MaxCalls m e s xs y ∧ Call m e s "higherFloor" (x,y) z

theorem API.scan {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (xs : List UInt64) : MaxCalls m e s xs (xs.foldr Horizon.higherFloor 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨_,ih,h.higherFloor.call e s (x,xs.foldr Horizon.higherFloor 0)⟩

structure Behavior (m : Wasm.Module) : Prop where
  highest : ∀ e s xs, ∃ z, MaxCalls m e s xs z ∧ GreatestFloor xs z
  flags : ∀ e s (i f b mode a p : UInt64), ∃ z,
    Call m e s "modeFlags" (i,f,b,mode,a,p) z ∧ FlagsModel i f b mode a p z
  floor : ∀ e s (k t p x y : UInt64), ∃ z : UInt64,
    Call m e s "turnFloor" (k,t,p,x,y) z ∧
    z = if k = 5 ∧ t = 19 ∧ p = 2 ∧ y ≠ 0 then y else x
  course : ∀ e s (k p a c d i o : UInt64), ∃ t : UInt64,
    Call m e s "steering" (k,p,a,c,d,i,o) t ∧
    (k = 5 → (p = 0 → t = d) ∧ (p = 1 → t = o) ∧ (p = 2 → t = i)) ∧
    (k ≠ 5 → t = if a = 2 then d else c)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  highest e s xs := ⟨_,h.scan e s xs,suffix_spec xs⟩
  flags e s i f b mode a p := ⟨_,h.modeFlags.call e s (i,f,b,mode,a,p),flags_spec i f b mode a p⟩
  floor e s k t p x y := ⟨_,h.turnFloor.call e s (k,t,p,x,y),turn_floor_spec k t p x y⟩
  course e s k p a c d i o := ⟨_,h.steering.call e s (k,p,a,c,d,i,o),steering_spec k p a c d i o⟩

file_theorems readout compiled "../build/readout.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/readout.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ readout_file readout_file_decode

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Readout
