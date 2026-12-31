module
public import Horizon.EncounterCompiled
public import Horizon.Geometry
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Encounter

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  metrics : Entry m "metrics" 4 6 3
    (fun (a,b,c,d,e,f) => Horizon.metrics a b c d e f)
  lowLimits : Entry m "lowLimits" 5 3 1
    (fun (a,b,c) => Horizon.lowLimits a b c)
  closest : Entry m "closest" 6 3 3
    (fun (a,b,c) => Horizon.closest a b c)
  advisoryTime : Entry m "advisoryTime" 7 7 3
    (fun (a,b,c,d,e,f,g) => Horizon.advisoryTime a b c d e f g)
  reaches : Entry m "reaches" 8 5 1
    (fun (a,b,c,d,e) => Horizon.reaches a b c d e)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.metrics.pure⟩,
    ⟨?_, ?_, compiled.lowLimits.pure⟩,
    ⟨?_, ?_, compiled.closest.pure⟩,
    ⟨?_, ?_, compiled.advisoryTime.pure⟩,
    ⟨?_, ?_, compiled.reaches.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  vector : ∀ env store (x y u v i j : UInt64), x.toNat ≤ 7000 → y.toNat ≤ 7000 →
    u.toNat ≤ 2000 → v.toNat ≤ 2000 →
    ∃ o, Call m env store "metrics" (x,y,u,v,i,j) o ∧ MetricsModel x.toNat y.toNat u.toNat v.toNat i j o
  modified : ∀ env store (l k r c v h z : UInt64),
    r.toNat ≤ 100000000 → c.toNat ≤ 100000000 → v.toNat ≤ 10000000 →
    h.toNat ≤ 1000000 → z.toNat ≤ 1000000 →
    ∃ o, Call m env store "advisoryTime" (l,k,r,c,v,h,z) o ∧
      Advisory l k r.toNat c.toNat v.toNat h.toNat z.toNat o
  cpa : ∀ env store (r c v : UInt64), r.toNat ≤ 100000000 → v.toNat ≤ 10000000 →
    c.toNat ≤ 100000000 → c.toNat*c.toNat ≤ r.toNat*v.toNat →
    ∃ o, Call m env store "closest" (r,c,v) o ∧ ClosestModel r.toNat c.toNat v.toNat o
  geometry : ∀ env store (r c v d t : UInt64), r.toNat ≤ 100000000 → c.toNat ≤ 100000000 →
    v.toNat ≤ 10000000 → d.toNat ≤ 10000 → t.toNat ≤ 60 →
    ∃ o : UInt64, Call m env store "reaches" (r,c,v,d,t) o ∧
      (o = 1 ↔ Contact r.toNat c.toNat v.toNat d.toNat t.toNat)
  -- 1.25 NM, directly inbound at 120 kt, same altitude, high limits.
  exampleCalls : ∀ env store,
    Call m env store "metrics" ((125,0,120,0,1,0) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      ((15625,15000,14400) : UInt64 × UInt64 × UInt64) ∧
    Call m env store "advisoryTime" ((0,1,15625,15000,14400,0,0) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      ((0,0,1) : UInt64 × UInt64 × UInt64) ∧
    Call m env store "reaches" ((15625,15000,14400,3025,21) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (1 : UInt64) ∧
    Call m env store "reaches" ((15625,15000,14400,3025,20) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (0 : UInt64)
  -- Exactly on the one NM pass boundary, with a strictly earlier modified tau.
  passEdge : ∀ env store,
    Call m env store "metrics" ((100,275,264,315,1,1) :
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      ((85625,113025,168921) : UInt64 × UInt64 × UInt64) ∧
    Call m env store "closest" ((85625,113025,168921) : UInt64 × UInt64 × UInt64)
      ((4068900,1689210000,168921) : UInt64 × UInt64 × UInt64) ∧
    Call m env store "advisoryTime" ((0,1,85625,113025,168921,0,0) :
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      ((1,2973600,113025) : UInt64 × UInt64 × UInt64)

theorem API.behavior {m : Wasm.Module} (a : API m) : Behavior m where
  vector e s x y u v i j hx hy hu hv :=
    ⟨_, a.metrics.call e s (x,y,u,v,i,j), metrics_spec x y u v i j hx hy hu hv⟩
  modified e s l k r c v h z hr hc hv hh hz :=
    ⟨_, a.advisoryTime.call e s (l,k,r,c,v,h,z), advisory_spec l k r c v h z hr hc hv hh hz⟩
  cpa e s r c v hr hv hc ok :=
    ⟨_, a.closest.call e s (r,c,v), closest_spec r c v hr hv hc ok⟩
  geometry e s r c v d t hr hc hv hd ht :=
    ⟨_, a.reaches.call e s (r,c,v,d,t), reaches_contact r c v d t hr hc hv hd ht⟩
  exampleCalls e s :=
    ⟨a.metrics.call e s (125,0,120,0,1,0), a.advisoryTime.call e s (0,1,15625,15000,14400,0,0),
      a.reaches.call e s (15625,15000,14400,3025,21), a.reaches.call e s (15625,15000,14400,3025,20)⟩
  passEdge e s :=
    ⟨a.metrics.call e s (100,275,264,315,1,1), a.closest.call e s (85625,113025,168921),
      a.advisoryTime.call e s (0,1,85625,113025,168921,0,0)⟩

file_theorems encounter compiled "../build/encounter.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/encounter.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ encounter_file encounter_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Encounter
