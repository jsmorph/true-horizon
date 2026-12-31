module
public import Horizon.SpatialCompiled
public import Horizon.Geodesy
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Spatial

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  lonDelta : Entry m "lonDelta" 2 2 1
    (fun (a,b) => Horizon.lonDelta a b)
  lonApply : Entry m "lonApply" 3 2 1
    (fun (a,b) => Horizon.lonApply a b)
  chord2 : Entry m "chord2" 5 6 1
    (fun (a,b,c,d,e,f) => Horizon.chord2 a b c d e f)
  edgeParity : Entry m "edgeParity" 7 7 1
    (fun (a,b,c,d,e,f,g) => Horizon.edgeParity a b c d e f g)
  rayCut : Entry m "rayCut" 8 5 2
    (fun (a,b,c,d,e) => Horizon.rayCut a b c d e)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.lonDelta.pure⟩,
    ⟨?_, ?_, compiled.lonApply.pure⟩,
    ⟨?_, ?_, compiled.chord2.pure⟩,
    ⟨?_, ?_, compiled.edgeParity.pure⟩,
    ⟨?_, ?_, compiled.rayCut.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def Stream (m : Wasm.Module) (env : HostEnv Unit) (s : Store Unit) (p : Point) :
    List (Point × Point) → UInt64 → Prop
  | [], y => y = 0
  | (a,b)::es, y => ∃ z : UInt64, Stream m env s p es z ∧
      Call m env s "edgeParity" (a.x,a.y,b.x,b.y,p.x,p.y,z) y

theorem API.stream {m : Wasm.Module} (h : API m) (env : HostEnv Unit) (s : Store Unit)
    (p : Point) (es : List (Point × Point)) :
    Stream m env s p es (es.foldr (toggleEdge p) 0) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    exact ⟨_, ih, h.edgeParity.call env s (a.x,a.y,b.x,b.y,p.x,p.y,es.foldr (toggleEdge p) 0)⟩

structure Behavior (m : Wasm.Module) : Prop where
  ring : ∀ env s p es, ∃ y, Stream m env s p es y ∧
    (y = 1 ↔ (es.filter (fun e => decide (crossesRay p e))).length % 2 = 1)
  cut : ∀ env s (a b c d y : UInt64), a.toNat ≤ 360000000 → c.toNat ≤ 360000000 →
    d.toNat ≤ 360000000 → ∃ q, Call m env s "rayCut" (a,b,c,d,y) q ∧
      CutModel a.toNat b.toNat c.toNat d.toNat y.toNat q
  seam : ∀ env s (a b : UInt64), a.toNat ≤ 360000000 → b.toNat ≤ 360000000 →
    ∃ d y : UInt64, Call m env s "lonDelta" (a,b) d ∧ Call m env s "lonApply" (a,d) y ∧
      180000000 ≤ d.toNat ∧ d.toNat ≤ 540000000 ∧ y.toNat = b.toNat % 360000000
  rounding : ∀ e s (a b c u v w : UInt64) (x y z : ℝ),
    a.toNat ≤ 20000000 → b.toNat ≤ 20000000 → c.toNat ≤ 20000000 →
    u.toNat ≤ 20000000 → v.toNat ≤ 20000000 → w.toNat ≤ 20000000 →
    Represents a u x → Represents b v y → Represents c w z →
    ∃ d : UInt64, Call m e s "chord2" (a,b,c,u,v,w) d ∧ ChordError d x y z
  chord : ∀ e s (x y z u v w : UInt64), x.toNat ≤ 20000000 → y.toNat ≤ 20000000 →
    z.toNat ≤ 20000000 → u.toNat ≤ 20000000 → v.toNat ≤ 20000000 → w.toNat ≤ 20000000 →
    ∃ d : UInt64, Call m e s "chord2" (x,y,z,u,v,w) d ∧
      d.toNat = sqGap x.toNat u.toNat + sqGap y.toNat v.toNat + sqGap z.toNat w.toNat

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  ring e s p es := ⟨_, h.stream e s p es, edges_spec p es⟩
  cut e s a b c d y ha hc hd :=
    ⟨_, h.rayCut.call e s (a,b,c,d,y), cut_spec a b c d y ha hc hd⟩
  seam e s a b ha hb := by
    have spec := lon_delta_spec a b ha hb
    exact ⟨_, _, h.lonDelta.call e s (a,b), h.lonApply.call e s (a,Horizon.lonDelta a b),
      spec.1, spec.2.1, lon_inverse a b ha hb⟩
  rounding e s a b c u v w x y z ha hb hc hu hv hw hx hy hz :=
    ⟨_, h.chord2.call e s (a,b,c,u,v,w), chord_error a b c u v w x y z ha hb hc hu hv hw hx hy hz⟩
  chord e s x y z u v w hx hy hz hu hv hw :=
    ⟨_, h.chord2.call e s (x,y,z,u,v,w), chord_spec x y z u v w hx hy hz hu hv hw⟩

file_theorems spatial compiled "../build/spatial.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/spatial.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ spatial_file spatial_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Spatial
