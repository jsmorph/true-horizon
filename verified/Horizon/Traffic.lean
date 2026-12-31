module
public import Std
@[expose] public section
namespace Horizon

-- r2 in centi-NM squared, closing = max(0, -position ⋅ relativeVelocity)
-- in centi-NM × knot, speed2 in knots squared. No division near zero.
def horizontal (r2 closing speed2 radius2 pass2 limit : UInt64) : UInt64 :=
  if r2 ≤ radius2 then 1 else
    if (r2 - radius2) * 36 < closing * limit &&
       r2 * speed2 ≤ closing * closing + pass2 * speed2 then 1 else 0

def Horizontal (r c v d p t : Nat) : Prop :=
  r ≤ d ∨ (c > 0 ∧ (r-d)*36 < c*t ∧ r*v ≤ c*c + p*v)

theorem horizontal_spec (r c v d p t : UInt64)
    (hr : r.toNat ≤ 100000000) (hc : c.toNat ≤ 100000000)
    (hv : v.toNat ≤ 10000000) (hp : p.toNat ≤ 10000) (ht : t.toNat ≤ 30) :
    horizontal r c v d p t = 1 ↔ Horizontal r.toNat c.toNat v.toNat d.toNat p.toNat t.toNat := by
  by_cases h : r ≤ d
  · simp [horizontal,h,Horizontal,UInt64.le_iff_toNat_le.mp h]
  · have h' := mt UInt64.le_iff_toNat_le.mpr h
    have dl : d ≤ r := by rw [UInt64.le_iff_toNat_le]; omega
    have hb : c.toNat*t.toNat ≤ 3000000000 := Nat.mul_le_mul hc ht
    have hx : r.toNat*v.toNat ≤ 1000000000000000 := Nat.mul_le_mul hr hv
    have hy : c.toNat*c.toNat ≤ 10000000000000000 := Nat.mul_le_mul hc hc
    have hz : p.toNat*v.toNat ≤ 100000000000 := Nat.mul_le_mul hp hv
    have hpos : 0 < c.toNat*t.toNat → 0 < c.toNat := fun g => Nat.pos_of_mul_pos_right g
    simp only [horizontal,h,ite_false,Bool.and_eq_true,decide_eq_true_eq,Horizontal,
      UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.toNat_mul,
      UInt64.toNat_sub_of_le r d dl, UInt64.reduceToNat]
    split <;> simp <;> omega

-- Height is absolute separation in ft. Rate is the nonnegative vertical
-- closure in ft/min. Missing height selects the shorter horizontal window.
def threat (low known r c v height rate : UInt64) : UInt64 :=
  let window := if low = 1 then (if known = 1 then 20 else 15)
                else (if known = 1 then 30 else 20)
  let vertical := if low = 1 then 600 else 800
  if known = 1 && height > vertical && height * 60 ≥ rate * window then 0
  else horizontal r c v (if low = 1 then 400 else 3025)
         (if low = 1 then 2500 else 10000) window

def ThreatModel (low known : UInt64) (r c v h rate : Nat) : Prop :=
  let window := if known = 1 then (if low = 1 then 20 else 30)
                else (if low = 1 then 15 else 20)
  Horizontal r c v (if low = 1 then 20*20 else 55*55)
    (if low = 1 then 50*50 else 100*100) window ∧
  (known ≠ 1 ∨ h ≤ (if low = 1 then 600 else 800) ∨ h*60 < rate*window)

theorem threat_spec (l k r c v h z : UInt64)
    (hr : r.toNat ≤ 100000000) (hc : c.toNat ≤ 100000000)
    (hv : v.toNat ≤ 10000000) (hh : h.toNat ≤ 1000000) (hz : z.toNat ≤ 1000000) :
    threat l k r c v h z = 1 ↔ ThreatModel l k r.toNat c.toNat v.toNat h.toNat z.toNat := by
  have aux (t : UInt64) (ht : t.toNat ≤ 30) :
      (z*t).toNat = z.toNat*t.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hz ht) (by decide)
  have al : (h*60).toNat = h.toNat*60 := by simp [UInt64.toNat_mul]; omega
  have model (d p t : UInt64) (hp : p.toNat ≤ 10000) (ht : t.toNat ≤ 30) :=
    horizontal_spec r c v d p t hr hc hv hp ht
  by_cases L : l = 1 <;> by_cases K : k = 1 <;>
    simp [threat, ThreatModel, L, K,
      model 400 2500 15 (by decide) (by decide),
      model 3025 10000 20 (by decide) (by decide),
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, al,
      aux 20 (by decide), aux 30 (by decide)]
  all_goals split <;> simp [model 400 2500 20 (by decide) (by decide),
    model 3025 10000 30 (by decide) (by decide)] <;> omega

end Horizon
