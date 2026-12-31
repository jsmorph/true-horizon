module
public import Horizon.OffsetCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Offset

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  updateCov : Entry m "updateCov" 2 5 3
    (fun (a,b,c,d,e) => Horizon.updateCov a b c d e)
  predictCov : Entry m "predictCov" 3 5 3
    (fun (a,b,c,d,e) => Horizon.predictCov a b c d e)
  driftRate : Entry m "driftRate" 4 6 1
    (fun (a,b,c,d,e,f) => Horizon.driftRate a b c d e f)
  roundCov : Entry m "roundCov" 6 6 3
    (fun (a,b,c,d,e,f) => Horizon.roundCov a b c d e f)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.updateCov.pure⟩,
    ⟨?_, ?_, compiled.predictCov.pure⟩,
    ⟨?_, ?_, compiled.driftRate.pure⟩,
    ⟨?_, ?_, compiled.roundCov.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

-- A two-call postcondition on the state that can actually be fed back.
-- Even a very small positive variance cannot be rounded to zero.
def Feedback (m : Wasm.Module) : Prop :=
  ∀ e s (p c u r l : UInt64), 0 < p.toNat → p.toNat ≤ 10000000000 →
    c.toNat ≤ 20000000 → u.toNat ≤ 1000000 → r.toNat ≤ 500000000 →
    0 < r.toNat → c.toNat*c.toNat ≤ p.toNat*u.toNat →
    ∃ y z : UInt64 × UInt64 × UInt64,
      Call m e s "updateCov" (p,c,u,r,l) y ∧
      Call m e s "roundCov" (y.1,y.2.1,y.2.2,p+r,p+r,p+r) z ∧
      0 < z.1.toNat ∧ z.2.1.toNat*z.2.1.toNat ≤ z.1.toNat*z.2.2.toNat

theorem API.feedback {m : Wasm.Module} (h : API m) : Feedback m := by
  intro e s p c u r l positive hp hc hu hr pos psd
  let y := Horizon.updateCov p c u r l
  let d := p+r
  have post : Posterior p.toNat c.toNat u.toNat r.toNat l.toNat y :=
    posterior_spec p c u r l hp hc hu hr pos psd
  obtain ⟨top,_,bottom,det,alive⟩ := post
  have denom : d.toNat = p.toNat+r.toNat := by rw [show d = p+r from rfl,UInt64.toNat_add]; omega
  have upper : d.toNat ≤ 11000000000 := by omega
  have lower : 0 < d.toNat := by omega
  have a : y.1.toNat ≤ 6000000000000000000 := by
    rw [top]; exact Nat.le_trans (Nat.mul_le_mul hp hr) (by decide)
  have b : y.2.2.toNat ≤ 6000000000000000000 := by
    have := Nat.mul_le_mul (Nat.add_le_add hp hr) hu
    omega
  have spec := round_spec y.1 y.2.1 y.2.2 d d d a b lower lower lower upper upper
  let z := Horizon.roundCov y.1 y.2.1 y.2.2 d d d
  have bound : y.1.toNat ≤ z.1.toNat*d.toNat := spec.1.1
  have good : 0 < z.1.toNat := by
    have alive' := alive positive
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero,Nat.zero_mul] at bound
    omega
  exact ⟨y,z,h.updateCov.call e s (p,c,u,r,l),
    h.roundCov.call e s (y.1,y.2.1,y.2.2,d,d,d),good,spec.2.2.2 (Nat.mul_le_mul_right _ det)⟩

structure Behavior (m : Wasm.Module) : Prop where
  feedbackState : Feedback m
  posterior : ∀ e s (p c u r l : UInt64),
    p.toNat ≤ 10000000000 → c.toNat ≤ 20000000 → u.toNat ≤ 1000000 →
    r.toNat ≤ 500000000 → 0 < r.toNat → c.toNat*c.toNat ≤ p.toNat*u.toNat →
    ∃ y, Call m e s "updateCov" (p,c,u,r,l) y ∧ Posterior p.toNat c.toNat u.toNat r.toNat l.toNat y
  predict : ∀ e s (p c u q t : UInt64),
    p.toNat ≤ 10000000000 → c.toNat ≤ 20000000 → u.toNat ≤ 1000000 →
    q.toNat ≤ 1000000000 → t.toNat ≤ 10000 → c.toNat*c.toNat ≤ p.toNat*u.toNat →
    ∃ y, Call m e s "predictCov" (p,c,u,q,t) y ∧ Prediction p.toNat c.toNat u.toNat q.toNat t.toNat y
  drift : ∀ e s (v m' n c d l : UInt64),
    v.toNat ≤ 1000 → m'.toNat ≤ 180000 → c.toNat ≤ 20000000 → 0 < d.toNat →
    ∃ y : UInt64, Call m e s "driftRate" (v,m',n,c,d,l) y ∧
      DriftModel v.toNat m'.toNat n.toNat c.toNat d.toNat l.toNat y.toNat
  rounding : ∀ e' s (a b c d e f : UInt64),
    a.toNat ≤ 6000000000000000000 → c.toNat ≤ 6000000000000000000 →
    0 < d.toNat → 0 < e.toNat → 0 < f.toNat → d.toNat ≤ 11000000000 → f.toNat ≤ 11000000000 →
    ∃ y, Call m e' s "roundCov" (a,b,c,d,e,f) y ∧
      RoundModel a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat y

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  feedbackState := h.feedback
  posterior e s p c u r l hp hc hu hr pos psd :=
    ⟨_, h.updateCov.call e s (p,c,u,r,l), posterior_spec p c u r l hp hc hu hr pos psd⟩
  predict e s p c u q t hp hc hu hq ht psd :=
    ⟨_, h.predictCov.call e s (p,c,u,q,t), predict_spec p c u q t hp hc hu hq ht psd⟩
  drift e s v m' n c d l hv hm hc hd :=
    ⟨_, h.driftRate.call e s (v,m',n,c,d,l), drift_spec v m' n c d l hv hm hc hd⟩
  rounding e' s a b c d e f ha hc hd he hf bd bf :=
    ⟨_, h.roundCov.call e' s (a,b,c,d,e,f), round_spec a b c d e f ha hc hd he hf bd bf⟩

file_theorems offset compiled "../build/offset.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/offset.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ offset_file offset_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Offset
