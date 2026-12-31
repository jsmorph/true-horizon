module
public import Std
@[expose] public section
namespace Horizon

-- Whole knots, whole degrees of turn, ratio in hundredths. These rational
-- coefficients specify the model for a 30 degree turn. No transcendental
-- functions or floating point conversions are implicit in the theorem.
def costs (tas slow turn ratio distance reserve : UInt64) : UInt64 × UInt64 × UInt64 :=
  let speed := if slow < tas then ((tas*tas - slow*slow) * 44271 + 999999) / 1000000 else 0
  let turnLoss := (3569 * turn * tas * tas + 10000 * ratio - 1) / (10000 * ratio)
  let arrival := if distance < 200 then (distance * reserve + 199) / 200 else reserve
  (turnLoss,speed,arrival)

theorem costs_spec (v w t r d a : UInt64) (hv : v.toNat ≤ 1000) (hw : w.toNat ≤ 1000)
    (ht : t.toNat ≤ 180) (hr : 400 ≤ r.toNat) (hr' : r.toNat ≤ 6000) (ha : a.toNat ≤ 3000) :
    let out := costs v w t r d a
    let num := 3569 * t.toNat * v.toNat * v.toNat
    let den := 10000 * r.toNat
    out.1.toNat = (num + den - 1) / den ∧
    out.2.1.toNat = ((v.toNat*v.toNat - w.toNat*w.toNat)*44271+999999)/1000000 ∧
    out.2.2.toNat = (min d.toNat 200 * a.toNat + 199) / 200 := by
  have h1 : 3569 * t.toNat ≤ 642420 := by omega
  have h2 : 3569 * t.toNat * v.toNat ≤ 642420000 := Nat.mul_le_mul h1 hv
  have h3 : 3569 * t.toNat * v.toNat * v.toNat ≤ 642420000000 := Nat.mul_le_mul h2 hv
  have ht1 : (3569*t*v*v + 10000*r).toNat =
      3569 * t.toNat * v.toNat * v.toNat + 10000*r.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (show 3569*t.toNat < 2^64 by omega),
        Nat.mod_eq_of_lt (show 3569*t.toNat*v.toNat < 2^64 by omega)]
    omega
  have hpos : 1 ≤ 3569*t*v*v + 10000*r := by rw [UInt64.le_iff_toNat_le, ht1]; simp; omega
  simp only [costs]
  refine ⟨?_, ?_, ?_⟩
  · rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hpos, ht1]
    simp only [UInt64.toNat_mul, UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (show 10000*r.toNat < 2^64 by omega)]
  · have sq (x : UInt64) (h : x.toNat ≤ 1000) : (x*x).toNat = x.toNat*x.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h h) (by decide)
    have hv2 : v.toNat * v.toNat ≤ 1000000 := Nat.mul_le_mul hv hv
    split
    · rename_i h
      have h' := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
      have hwv : w*w ≤ v*v := by
        rw [UInt64.le_iff_toNat_le, sq v hv, sq w hw]
        exact Nat.mul_le_mul h' h'
      simp only [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul,
        UInt64.toNat_sub_of_le _ _ hwv, UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (show v.toNat*v.toNat < 2^64 by omega),
          Nat.mod_eq_of_lt (show w.toNat*w.toNat < 2^64 from Nat.lt_of_le_of_lt
            (Nat.mul_le_mul hw hw) (by decide))]
      omega
    · rename_i h
      have h' := Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr h)
      rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul h' h')]
      decide
  · split
    · rename_i h
      have hx : d.toNat ≤ 200 := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
      have hm : d.toNat*a.toNat ≤ 600000 := Nat.mul_le_mul hx ha
      simp only [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat,
        Nat.min_eq_left hx]
      omega
    · rename_i h
      have hx : 200 ≤ d.toNat := by simp [UInt64.lt_iff_toNat_lt] at h; exact h
      rw [Nat.min_eq_right hx]
      omega

-- The host proposes a conservative along-air speed in tenths of a knot.
-- Check it against the crosswind triangle before computing a loss rate.
def windRate (tas cross forward head tail ratio : UInt64) : UInt64 × UInt64 :=
  let push := forward + tail
  let ground := push - head
  let den := ratio * ground
  if cross < tas && forward*forward + cross*cross ≤ tas*tas &&
     head < push && tas < 50*ground && 400 ≤ ratio && ratio ≤ 6000
  then (1,(607612*tas + den - 1) / den) else (0,0)

set_option maxRecDepth 4096 in
theorem wind_spec (v c f h t r : UInt64)
    (hv : v.toNat ≤ 10000) (hc : c.toNat ≤ 10000)
    (hf : f.toNat ≤ 10000) (ht : t.toNat ≤ 10000) :
    let z := windRate v c f h t r
    let ground := f.toNat + t.toNat - h.toNat
    let den := r.toNat * ground
    (z.1 = 1 ↔ c.toNat < v.toNat ∧
      f.toNat*f.toNat + c.toNat*c.toNat ≤ v.toNat*v.toNat ∧
      v.toNat < 50*ground ∧ 400 ≤ r.toNat ∧ r.toNat ≤ 6000) ∧
    (z.1 = 1 → den > 0 ∧ z.2.toNat = (607612*v.toNat + den - 1)/den) := by
  have v2 : v.toNat*v.toNat ≤ 100000000 := Nat.mul_le_mul hv hv
  have c2 : c.toNat*c.toNat ≤ 100000000 := Nat.mul_le_mul hc hc
  have f2 : f.toNat*f.toNat ≤ 100000000 := Nat.mul_le_mul hf hf
  have sum : (f+t).toNat = f.toNat + t.toNat := by simp [UInt64.toNat_add]; omega
  by_cases ok : h < f+t
  · have lb : h ≤ f+t := by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ok)
    have pos := UInt64.lt_iff_toNat_lt.mp ok
    have diff := UInt64.toNat_sub_of_le (f+t) h lb
    rw [sum] at diff pos
    have test : v < 50*(f+t-h) ↔ v.toNat < 50*(f.toNat+t.toNat-h.toNat) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, diff]; simp; omega
    have tri : f*f+c*c ≤ v*v ↔ f.toNat*f.toNat+c.toNat*c.toNat ≤ v.toNat*v.toNat := by
      simp [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_mul]
      omega
    simp only [windRate, Bool.and_eq_true, decide_eq_true_eq, ok, test, tri,
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
    split
    · rename_i good
      have limit : r.toNat ≤ 6000 := by omega
      have small : r.toNat*(f.toNat+t.toNat-h.toNat) ≤ 120000000 :=
        Nat.mul_le_mul limit (by omega : f.toNat+t.toNat-h.toNat ≤ 20000)
      have nonzero : 0 < r.toNat*(f.toNat+t.toNat-h.toNat) := Nat.mul_pos (by omega) (by omega)
      have exactSum : (607612*v + r*(f+t-h)).toNat =
          607612*v.toNat + r.toNat*(f.toNat+t.toNat-h.toNat) := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, diff]; omega
      have one : 1 ≤ 607612*v + r*(f+t-h) := by
        rw [UInt64.le_iff_toNat_le, exactSum]; simp; omega
      have den : (r*(f+t-h)).toNat = r.toNat*(f.toNat+t.toNat-h.toNat) := by
        rw [UInt64.toNat_mul, diff, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ one, exactSum, den]
      simp [good,nonzero]
    · rename_i bad; simp at bad; simp; grind
  · have neg := mt UInt64.lt_iff_toNat_lt.mpr ok
    simp [windRate,ok]
    omega

end Horizon
