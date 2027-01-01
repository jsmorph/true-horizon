module
public import Horizon.JunctionCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Junction

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  legBearing : Entry m "legBearing" 2 5 1
    (fun (a,b,c,d,e) => Horizon.legBearing a b c d e)
  turnGap : Entry m "turnGap" 3 2 1
    (fun (a,b) => Horizon.turnGap a b)
  leadWindow : Entry m "leadWindow" 4 6 1
    (fun (a,b,c,d,e,f) => Horizon.leadWindow a b c d e f)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.legBearing.pure⟩,
    ⟨?_, ?_, compiled.turnGap.pure⟩,
    ⟨?_, ?_, compiled.leadWindow.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

structure Behavior (m : Wasm.Module) : Prop where
  course : ∀ e s (k c i p r : UInt64), ∃ y, Call m e s "legBearing" (k,c,i,p,r) y ∧
    BearingModel k c i p r y
  delta : ∀ e s (a b : UInt64), ∃ y, Call m e s "turnGap" (a,b) y ∧ GapModel a b y
  lead : ∀ e s (d o a t x y : UInt64), ∃ z, Call m e s "leadWindow" (d,o,a,t,x,y) z ∧
    WindowModel d o a t x y z
  adjacent : ∀ e s (d o a t x y f p b w z : UInt64), ∃ u v : UInt64,
    Call m e s "leadWindow" (d,o,a,t,x,y) u ∧ Call m e s "leadWindow" (f,p,b,w,y,z) v ∧
    u.toNat + v.toNat ≤ y.toNat

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  course e s k c i p r := ⟨_,h.legBearing.call e s (k,c,i,p,r),leg_bearing_spec k c i p r⟩
  delta e s a b := ⟨_,h.turnGap.call e s (a,b),turn_gap_spec a b⟩
  lead e s d o a t x y := ⟨_,h.leadWindow.call e s (d,o,a,t,x,y),window_spec d o a t x y⟩
  adjacent e s d o a t x y f p b w z :=
    ⟨_,_,h.leadWindow.call e s (d,o,a,t,x,y),h.leadWindow.call e s (f,p,b,w,y,z),
      disjoint_turns (window_spec d o a t x y) (window_spec f p b w y z)⟩

file_theorems junction compiled "../build/junction.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/junction.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ junction_file junction_file_decode

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Junction
