module
public import Horizon.AirDataCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.AirData

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  seedSpeed : Entry m "seedSpeed" 2 3 1
    (fun (a,b,c) => Horizon.seedSpeed a b c)
  windAxis : Entry m "windAxis" 3 4 1
    (fun (a,b,c,d) => Horizon.windAxis a b c d)
  windUsable : Entry m "windUsable" 5 3 1
    (fun (a,b,c) => Horizon.windUsable a b c)
  headingSource : Entry m "headingSource" 6 8 1
    (fun (a,b,c,d,e,f,g,h) => Horizon.headingSource a b c d e f g h)
  seedWind : Entry m "seedWind" 7 3 1
    (fun (a,b,c) => Horizon.seedWind a b c)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.seedSpeed.pure⟩,
    ⟨?_, ?_, compiled.windAxis.pure⟩,
    ⟨?_, ?_, compiled.windUsable.pure⟩,
    ⟨?_, ?_, compiled.headingSource.pure⟩,
    ⟨?_, ?_, compiled.seedWind.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  speed : ∀ e s (g t v : UInt64), ∃ a : UInt64, Call m e s "seedSpeed" (g,t,v) a ∧
    a.toNat = if g.toNat ≥ 20000 ∧ v.toNat ≤ 15000 then
      (if t.toNat ≥ 40000 then t.toNat else g.toNat) else 0
  startup : ∀ e s (g a b : UInt64), g.toNat ≤ 1000000 → a.toNat ≤ 1000000 →
    b.toNat ≤ 2000000 → ∃ y : UInt64, Call m e s "seedWind" (g,a,b) y ∧
      (y = 1 ↔ SeedWindModel g.toNat a.toNat b.toNat) ∧
      (b = 0 → 30000 ≤ a.toNat → (y = 1 ↔ max g.toNat a.toNat - min g.toNat a.toNat ≤ 100000))
  vector : ∀ e s (g a n x h k : UInt64),
    g.toNat ≤ 1000000 → a.toNat ≤ 1000000 → n.toNat ≤ 2000000 → x.toNat ≤ 2000000 →
    h.toNat ≤ 2000000 → k.toNat ≤ 2000000 →
    ∃ u v ok : UInt64, Call m e s "windAxis" (g,a,n,h) u ∧ Call m e s "windAxis" (g,a,x,k) v ∧
      Call m e s "windUsable" (a,u,v) ok ∧
      AxisModel g.toNat a.toNat n.toNat h.toNat u.toNat ∧
      AxisModel g.toNat a.toNat x.toNat k.toNat v.toNat ∧
      (ok = 1 ↔ WindModel a.toNat u.toNat v.toNat)
  display : ∀ e s (y c t p g u q a : UInt64),
    ∃ z, Call m e s "headingSource" (y,c,t,p,g,u,q,a) z ∧ SourceModel y c t p g u q a z

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  speed e s g t v := ⟨_,h.seedSpeed.call e s (g,t,v),seed_spec g t v⟩
  startup e s g a b hg ha hb := by
    have spec := seed_wind_spec g a b hg ha hb
    refine ⟨_,h.seedWind.call e s (g,a,b),spec,?_⟩
    intro hz hmin
    rw [spec,hz]
    exact collinear_seed _ _ hmin
  vector e s g a n x b k hg ha hn hx hb hk := by
    have north := axis_spec g a n b hg ha hn hb
    have east := axis_spec g a x k hg ha hx hk
    exact ⟨_,_,_,h.windAxis.call e s (g,a,n,b),h.windAxis.call e s (g,a,x,k),
      h.windUsable.call e s (a,Horizon.windAxis g a n b,Horizon.windAxis g a x k),
      north,east,wind_usable_spec _ _ _ north.1 east.1⟩
  display e s y c t p g u q a :=
    ⟨_,h.headingSource.call e s (y,c,t,p,g,u,q,a),source_spec y c t p g u q a⟩

file_theorems airdata compiled "../build/airdata.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/airdata.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ airdata_file airdata_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.AirData
