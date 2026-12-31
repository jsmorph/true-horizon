module
public import Horizon.TrackCompiled
public import Horizon.LineBounds
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Track

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  trackLine : Entry m "trackLine" 3 4 2
    (fun (a,b,c,d) => Horizon.trackLine a b c d)
  joinAhead : Entry m "joinAhead" 4 6 1
    (fun (a,b,c,d,e,f) => Horizon.joinAhead a b c d e f)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.trackLine.pure⟩,
    ⟨?_, ?_, compiled.joinAhead.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  projection : ∀ e s (x y u v : UInt64), x.toNat ≤ 400000000 → y.toNat ≤ 400000000 →
    u.toNat ≤ 2000000 → v.toNat ≤ 2000000 →
    ∃ out, Call m e s "trackLine" (x,y,u,v) out ∧ LineModel x y u v out ∧
      LineAccuracy x y u v out
  joining : ∀ e s (c d o l a t : UInt64), a.toNat < 360000 → t.toNat < 360000 →
    ∃ y : UInt64, Call m e s "joinAhead" (c,d,o,l,a,t) y ∧ (y = 1 ↔ JoinModel c d o l a t)
  endpoint : ∀ e s (u v o l a : UInt64), u.toNat ≤ 2000000 → v.toNat ≤ 2000000 →
    o.toNat < 400000000000000 → 50000 ≤ l.toNat → a.toNat < 360000 →
    ∃ p : UInt64 × UInt64, Call m e s "trackLine" ((200000000,200000000,u,v) : UInt64 × UInt64 × UInt64 × UInt64) p ∧
      Call m e s "joinAhead" (p.1,p.2,o,l,a,a) (1 : UInt64)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  projection e s x y u v hx hy hu hv := by
    have eq := line_spec x y u v hx hy hu hv
    exact ⟨_,h.trackLine.call e s (x,y,u,v),eq,line_accuracy _ _ _ _ _ eq⟩
  joining e s c d o l a t ha ht :=
    ⟨_,h.joinAhead.call e s (c,d,o,l,a,t),join_ahead_spec c d o l a t ha ht⟩
  endpoint e s u v o l a hu hv ho hl ha := by
    let p := Horizon.trackLine 200000000 200000000 u v
    have model : LineModel 200000000 200000000 u v p :=
      line_spec _ _ _ _ (by decide) (by decide) hu hv
    have z : shiftPos 200000000 = 0 := by decide
    have hit : Horizon.joinAhead p.1 p.2 o l a a = 1 := by
      apply (join_ahead_spec _ _ _ _ _ _ ha ha).mpr
      simp [JoinModel,model.1,model.2,z,hl]
      unfold trackWord
      omega
    refine ⟨p,h.trackLine.call e s (200000000,200000000,u,v),?_⟩
    have out := h.joinAhead.call e s (p.1,p.2,o,l,a,a)
    rw [← hit]
    exact out

file_theorems track compiled "../build/track.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/track.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ track_file track_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Track
