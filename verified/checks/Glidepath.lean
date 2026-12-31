module
public import Horizon.GlidepathCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Glidepath

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  dotMargin : Entry m "dotMargin" 2 3 1
    (fun (a,b,c) => Horizon.dotMargin a b c)
  pathJump : Entry m "pathJump" 3 2 1
    (fun (a,b) => Horizon.pathJump a b)
  pathWatch : Entry m "pathWatch" 5 10 2
    (fun (a,b,c,d,e,f,g,h,i,j) => Horizon.pathWatch a b c d e f g h i j)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.dotMargin.pure⟩,
    ⟨?_, ?_, compiled.pathJump.pure⟩,
    ⟨?_, ?_, compiled.pathWatch.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def inputs (age dt : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 :=
  (age,0,dt,1,0,480000,120000,91000000000,70000000000,1)

structure Behavior (m : Wasm.Module) : Prop where
  margin : ∀ e s (h f r : UInt64), h.toNat ≤ 200000000 → f.toNat ≤ 1000000 →
    ∃ y : UInt64, Call m e s "dotMargin" (h,f,r) y ∧
      y.toNat = max (h.toNat*f.toNat) (if r = 1 then 50000000000 else 40000000000)
  jump : ∀ e s (p n : UInt64), p.toNat ≤ 2800000000 → n.toNat ≤ 2800000000 →
    ∃ y : UInt64, Call m e s "pathJump" (p,n) y ∧
      (y = 1 ↔ 500000 < max p.toNat n.toNat - min p.toNat n.toNat)
  watch : ∀ e s (a c d ok j h x hi lo away : UInt64), a.toNat ≤ 2001 →
    d.toNat < 4294967296 → x.toNat ≤ 200000000 →
    ∃ y, Call m e s "pathWatch" (a,c,d,ok,j,h,x,hi,lo,away) y ∧
      WatchModel a c d ok j h x hi lo away y
  exactTime : ∀ e s, ∃ first : UInt64 × UInt64,
    Call m e s "pathWatch" (inputs 0 0) first ∧ first = (1,0) ∧
    Call m e s "pathWatch" (inputs first.1 1999) ((2000,0) : UInt64 × UInt64) ∧
    Call m e s "pathWatch" (inputs first.1 2000) ((2001,0) : UInt64 × UInt64)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  margin e s a f r ha hf := ⟨_,h.dotMargin.call e s (a,f,r),dot_margin_spec a f r ha hf⟩
  jump e s p n hp hn := ⟨_,h.pathJump.call e s (p,n),path_jump_spec p n hp hn⟩
  watch e s a c d ok j k x hi lo away ha hd hx :=
    ⟨_,h.pathWatch.call e s (a,c,d,ok,j,k,x,hi,lo,away),path_watch_spec a c d ok j k x hi lo away ha hd hx⟩
  exactTime e s := ⟨(1,0),h.pathWatch.call e s (inputs 0 0),rfl,
    h.pathWatch.call e s (inputs 1 1999),h.pathWatch.call e s (inputs 1 2000)⟩

file_theorems glidepath compiled "../build/glidepath.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/glidepath.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ glidepath_file glidepath_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Glidepath
