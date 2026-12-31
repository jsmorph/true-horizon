module
public import Horizon.CurveCompiled
public import Horizon.ArcBounds
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Curve

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  arcFrame : Entry m "arcFrame" 4 6 3
    (fun (a,b,c,d,e,f) => Horizon.arcFrame a b c d e f)
  arcDistance : Entry m "arcDistance" 5 2 1
    (fun (a,b) => Horizon.arcDistance a b)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.arcFrame.pure⟩,
    ⟨?_, ?_, compiled.arcDistance.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

-- Both the signed angle and the distance consumed by vertical guidance
-- refer to the same arc frame. The second call cannot resurrect a lap.
structure Behavior (m : Wasm.Module) : Prop where
  route : ∀ e s (a b p r u v : UInt64), a.toNat < 360000 → b.toNat < 360000 →
    p.toNat < 360000 → u.toNat ≤ 200000000 → v.toNat ≤ 200000000 →
    ∃ (z : UInt64 × UInt64 × UInt64) (d : UInt64),
      Call m e s "arcFrame" (a,b,p,r,u,v) z ∧ Call m e s "arcDistance" (u,z.2.2) d ∧
      ArcModel a b p r u v z ∧ ArcDistance u.toNat z.2.2.toNat d.toNat ∧
      ArcAccuracy u.toNat z.2.2.toNat d.toNat ∧
      (z.2.2.toNat ≤ 360000 → d = 0)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  route e s a b p r u v ha hb hp hu hv := by
    let z := Horizon.arcFrame a b p r u v
    have model : ArcModel a b p r u v z := arc_frame_spec a b p r u v ha hb hp hu hv
    have bound := model.2.2.1
    have dist := arc_distance_spec u z.2.2 hu bound
    exact ⟨_,_,h.arcFrame.call e s (a,b,p,r,u,v),h.arcDistance.call e s (u,z.2.2),
      model,dist,arc_accuracy _ _ _ hu bound dist,fun le => UInt64.toNat_inj.mp (dist.1 le)⟩

file_theorems curve compiled "../build/curve.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/curve.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ curve_file curve_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Curve
