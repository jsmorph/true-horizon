module
public import Horizon.Traffic
@[expose] public section
namespace Horizon

-- Position magnitudes in centi-NM, relative speed magnitudes in knots.
-- The last two flags say whether each component is closing.
def metrics (x y u v nx ny : UInt64) : UInt64 × UInt64 × UInt64 :=
  have toward := (if nx = 1 then x*u else 0) + (if ny = 1 then y*v else 0)
  have away := (if nx = 1 then 0 else x*u) + (if ny = 1 then 0 else y*v)
  (x*x+y*y, if toward > away then toward-away else 0, u*u+v*v)

def MetricsModel (x y u v : Nat) (nx ny : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  let inward := (if nx = 1 then x*u else 0) + (if ny = 1 then y*v else 0)
  let outward := (if nx = 1 then 0 else x*u) + (if ny = 1 then 0 else y*v)
  out.1.toNat = x*x+y*y ∧ out.2.1.toNat = inward - outward ∧ out.2.2.toNat = u*u+v*v ∧
    out.1.toNat ≤ 100000000 ∧ out.2.1.toNat ≤ 100000000 ∧ out.2.2.toNat ≤ 10000000

theorem metrics_spec (x y u v ax ay : UInt64) (hx : x.toNat ≤ 7000) (hy : y.toNat ≤ 7000)
    (hu : u.toNat ≤ 2000) (hv : v.toNat ≤ 2000) :
    MetricsModel x.toNat y.toNat u.toNat v.toNat ax ay (metrics x y u v ax ay) := by
  have hxx := Nat.mul_le_mul hx hx
  have hyy := Nat.mul_le_mul hy hy
  have huu := Nat.mul_le_mul hu hu
  have hvv := Nat.mul_le_mul hv hv
  have hxu := Nat.mul_le_mul hx hu
  have hyv := Nat.mul_le_mul hy hv
  have clip (a b : UInt64) :
      (if a > b then a-b else 0 : UInt64).toNat = a.toNat - b.toNat := by
    split
    · rename_i h; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)))
    · rename_i h; rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h; simp; omega
  by_cases n : ax = 1 <;> by_cases e : ay = 1 <;>
    simp only [MetricsModel, metrics, clip, n, e, ite_true, ite_false,
      UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] <;> omega

def lowLimits (aglKnown agl gs : UInt64) : UInt64 :=
  if aglKnown = 1 then (if agl ≤ 2000 then 1 else 0) else (if gs < 120 then 1 else 0)

theorem low_spec (k h g : UInt64) : lowLimits k h g = 1 ↔
    (k = 1 ∧ h.toNat ≤ 2000) ∨ (k ≠ 1 ∧ g.toNat < 120) := by
  by_cases e : k = 1 <;> simp [lowLimits, e, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

-- First two words are numerators, with the same denominator. A zero
-- denominator means relative motion too slow to display a prediction.
def closest (r c v : UInt64) : UInt64 × UInt64 × UInt64 :=
  if v > 25 then (36*c, r*v-c*c, v) else (0,0,0)

def ClosestModel (r c v : Nat) (out : UInt64 × UInt64 × UInt64) : Prop :=
  (v ≤ 25 ∧ out = (0,0,0)) ∨
  (25 < v ∧ out.1.toNat = 36*c ∧ out.2.2.toNat = v ∧ out.2.1.toNat + c*c = r*v)

theorem closest_spec (r c v : UInt64) (hr : r.toNat ≤ 100000000) (hv : v.toNat ≤ 10000000)
    (hc : c.toNat ≤ 100000000) (valid : c.toNat*c.toNat ≤ r.toNat*v.toNat) :
    ClosestModel r.toNat c.toNat v.toNat (closest r c v) := by
  have hrv := Nat.mul_le_mul hr hv
  have hcc := Nat.mul_le_mul hc hc
  have le : c*c ≤ r*v := by simp [UInt64.le_iff_toNat_le, UInt64.toNat_mul]; omega
  simp [closest, ClosestModel, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split <;> simp [UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mul] <;> omega

-- Preserve the panel's modified tau separately from geometric entry.
-- (decision, seconds numerator, seconds denominator). Use 0/1 inside.
def advisoryTime (low known r c v h z : UInt64) : UInt64 × UInt64 × UInt64 :=
  have d : UInt64 := if low = 1 then 400 else 3025
  if threat low known r c v h z = 1 then
    (if r ≤ d then (1,0,1) else (1,(r-d)*36,c))
  else (0,0,1)

def Advisory (l k : UInt64) (r c v h z : Nat) (out : UInt64 × UInt64 × UInt64) : Prop :=
  let d := if l = 1 then 400 else 3025
  (out.1 = 1 ↔ ThreatModel l k r c v h z) ∧
  (out.1 = 1 → out.2.2.toNat > 0 ∧
    (if r ≤ d then out.2 = (0,1) else out.2.1.toNat = (r-d)*36 ∧ out.2.2.toNat = c))

theorem advisory_spec (l k r c v h z : UInt64)
    (hr : r.toNat ≤ 100000000) (hc : c.toNat ≤ 100000000)
    (hv : v.toNat ≤ 10000000) (hh : h.toNat ≤ 1000000) (hz : z.toNat ≤ 1000000) :
    Advisory l k r.toNat c.toNat v.toNat h.toNat z.toNat (advisoryTime l k r c v h z) := by
  have spec := threat_spec l k r c v h z hr hc hv hh hz
  let d : UInt64 := if l = 1 then 400 else 3025
  have hd : d.toNat = (if l = 1 then 400 else 3025) := by unfold d; split <;> rfl
  have near : r ≤ d ↔ r.toNat ≤ (if l = 1 then 400 else 3025) := by
    rw [UInt64.le_iff_toNat_le, hd]
  by_cases yes : threat l k r c v h z = 1
  · have truth := spec.mp yes
    by_cases e : r ≤ d
    · simp [advisoryTime, Advisory, yes, truth, near.mp e, show r ≤ (if l = 1 then 400 else 3025) from e]
    · have pos : 0 < c.toNat := (truth.1.resolve_left (mt near.mpr e)).1
      have sub := UInt64.toNat_sub_of_le r d (by rw [UInt64.le_iff_toNat_le] at e ⊢; omega)
      simp only [Advisory, advisoryTime, yes, truth, show (if l = 1 then 400 else 3025 : UInt64) = d from rfl,
        e, mt near.mpr e, ite_false]
      simp [pos, UInt64.toNat_mul, sub, hd]; omega
  · simp [advisoryTime, Advisory, ← spec, yes]

-- Horizontal range at the closest time in [0,t], with t in seconds.
-- If CPA lies beyond the window, test its endpoint instead.
def reaches (r c v d t : UInt64) : UInt64 :=
  if v*t ≤ 36*c then
    (if 1296*r + v*t*t ≤ 1296*d + 72*c*t then 1 else 0)
  else if r*v ≤ d*v + c*c then 1 else 0

def ReachesModel (r c v d t : Nat) : Prop :=
  if v*t ≤ 36*c then 1296*r + v*t*t ≤ 1296*d + 72*c*t else r*v ≤ d*v + c*c

theorem reaches_spec (r c v d t : UInt64) (hr : r.toNat ≤ 100000000)
    (hc : c.toNat ≤ 100000000) (hv : v.toNat ≤ 10000000)
    (hd : d.toNat ≤ 10000) (ht : t.toNat ≤ 60) :
    reaches r c v d t = 1 ↔ ReachesModel r.toNat c.toNat v.toNat d.toNat t.toNat := by
  have ht1 := Nat.mul_le_mul hv ht
  have ht2 := Nat.mul_le_mul ht1 ht
  have hct := Nat.mul_le_mul hc ht
  have hrv := Nat.mul_le_mul hr hv
  have hdv := Nat.mul_le_mul hd hv
  have hcc := Nat.mul_le_mul hc hc
  have ht3 : ((72:UInt64)*c*t).toNat = 72*(c.toNat*t.toNat) := by
    have e : ((72:UInt64)*c).toNat = 72*c.toNat := by simp [UInt64.toNat_mul]; omega
    rw [UInt64.toNat_mul, e, Nat.mul_assoc]; omega
  have ht4 : (v*t*t).toNat = v.toNat*t.toNat*t.toNat := by
    have e : (v*t).toNat = v.toNat*t.toNat := by rw [UInt64.toNat_mul]; omega
    rw [UInt64.toNat_mul, e]; omega
  simp only [reaches, ReachesModel, UInt64.le_iff_toNat_le, UInt64.toNat_add, ht3, ht4,
    UInt64.toNat_mul, UInt64.reduceToNat, Nat.mul_assoc 72]
  have e : v.toNat * t.toNat % 18446744073709551616 ≤ 36 * c.toNat % 18446744073709551616 ↔
      v.toNat * t.toNat ≤ 36 * c.toNat := by omega
  simp only [e]
  split <;> simp <;> omega

end Horizon
