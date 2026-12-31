module
public import Horizon.SensorsCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Sensors

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  correctHeading : Entry m "correctHeading" 3 4 2
    (fun (a,b,c,d) => Horizon.correctHeading a b c d)
  referenceStep : Entry m "referenceStep" 4 7 3
    (fun (a,b,c,d,e,f,g) => Horizon.referenceStep a b c d e f g)
  taxi : Entry m "taxi" 5 7 2
    (fun (a,b,c,d,e,f,g) => Horizon.taxi a b c d e f g)
  streamLost : Entry m "streamLost" 6 5 1
    (fun (a,b,c,d,e) => Horizon.streamLost a b c d e)
  repeats : Entry m "repeats" 7 2 1
    (fun (a,b) => Horizon.repeats a b)
  stuck : Entry m "stuck" 8 2 1
    (fun (a,b) => Horizon.stuck a b)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.correctHeading.pure⟩,
    ⟨?_, ?_, compiled.referenceStep.pure⟩,
    ⟨?_, ?_, compiled.taxi.pure⟩,
    ⟨?_, ?_, compiled.streamLost.pure⟩,
    ⟨?_, ?_, compiled.repeats.pure⟩,
    ⟨?_, ?_, compiled.stuck.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  first : ∀ e s (p z v r dt b : UInt64), p.toNat < 360000 → z.toNat < 360000 →
    v.toNat ≤ 10000000000 → r.toNat ≤ 10000000000 →
    (let a := Arc p.toNat z.toNat
     25*(v.toNat+r.toNat) < min a (360000-a) * min a (360000-a)) →
    ∃ y : UInt64 × UInt64, Call m e s "correctHeading" (p,z,v,r) y ∧
      Call m e s "referenceStep" (p,z,y.1,y.2,(0 : UInt64),dt,b) (p,(1 : UInt64),(0 : UInt64))
  reference : ∀ e s (p z c ok a d b : UInt64), a.toNat ≤ 8002 → d.toNat < 4294967296 →
    ∃ y, Call m e s "referenceStep" (p,z,c,ok,a,d,b) y ∧ Reference p z c ok a d b y
  freshness : ∀ e s (u g x a y : UInt64),
    ∃ o : UInt64, Call m e s "streamLost" (u,g,x,a,y) o ∧
      (o = 1 ↔ 3000 ≤ u.toNat ∧ (g = 1 → 1200 ≤ x.toNat) ∧ (a = 1 → 1200 ≤ y.toNat))
  startup : ∀ e s (d : UInt64),
    Call m e s "taxi" ((0,d,1,1,5,0,15) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      ((1,0) : UInt64 × UInt64)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  first e s p z v r d b hp hz hv hr no := by
    refine ⟨_, h.correctHeading.call e s (p,z,v,r), ?_⟩
    have eq := first_outlier p z v r d b hp hz hv hr no
    let y := Horizon.correctHeading p z v r
    have call := h.referenceStep.call e s (p,z,y.1,y.2,0,d,b)
    rw [← eq]
    exact call
  reference e s p z c ok a d b ha hd :=
    ⟨_, h.referenceStep.call e s (p,z,c,ok,a,d,b), reference_spec p z c ok a d b ha hd⟩
  freshness e s u g x a y :=
    ⟨_, h.streamLost.call e s (u,g,x,a,y), stream_spec u g x a y⟩
  startup e s d := by
    simpa [Horizon.taxi] using h.taxi.call e s (0,d,1,1,5,0,15)

file_theorems sensors compiled "../build/sensors.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/sensors.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ sensors_file sensors_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Sensors
