module
public import Std
@[expose] public section
namespace Horizon

-- Clockwise millidegrees. 360000 is missing, never north. For a curve
-- use the tangent at the shared fix, even when a course is coded.
def legBearing (kind coded inferred radial right : UInt64) : UInt64 :=
  if kind = 4 then
    if radial ≥ 360000 then 360000
    else (radial + (if right = 1 then 90000 else 270000)) % 360000
  else if coded < 360000 then coded else inferred

def BearingModel (k c i p r y : UInt64) : Prop :=
  (k = 4 → p.toNat < 360000 →
    y.toNat = (p.toNat + (if r = 1 then 90000 else 270000)) % 360000) ∧
  (k = 4 → 360000 ≤ p.toNat → y = 360000) ∧
  (k ≠ 4 → y = if c.toNat < 360000 then c else i)

theorem leg_bearing_spec (k c i p r : UInt64) :
    BearingModel k c i p r (legBearing k c i p r) := by
  simp only [BearingModel,legBearing,ge_iff_le,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,
    UInt64.reduceToNat]
  refine ⟨?_,?_,?_⟩
  · intro hk hp
    simp only [hk,ite_true,Nat.not_le.mpr hp,ite_false]
    split <;> simp [UInt64.toNat_mod,UInt64.toNat_add] <;> omega
  · intro hk hp; simp [hk,hp]
  · intro hk; simp [hk]

-- The smaller unsigned turn between two known directions.
def turnGap (a b : UInt64) : UInt64 :=
  let d := if a < b then b-a else a-b
  if a ≥ 360000 || b ≥ 360000 then 360000
  else if d > 180000 then 360000-d else d

def gapSize (a b : Nat) := max a b - min a b

def GapModel (a b d : UInt64) : Prop :=
  if a.toNat < 360000 ∧ b.toNat < 360000 then
    let x := gapSize a.toNat b.toNat
    d.toNat = min x (360000-x) ∧ d.toNat ≤ 180000 ∧ (d = 0 ↔ a = b)
  else d = 360000

theorem turn_gap_spec (a b : UInt64) : GapModel a b (turnGap a b) := by
  let d := if a < b then b-a else a-b
  have eq : d.toNat = gapSize a.toNat b.toNat := by
    unfold d gapSize
    split
    · rename_i h; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
        (by simp only [UInt64.lt_iff_toNat_lt] at h; omega))]
      simp only [UInt64.lt_iff_toNat_lt] at h; omega
    · rename_i h; simp only [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  unfold GapModel
  unfold turnGap
  simp only [ge_iff_le,Bool.or_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.reduceToNat]
  split
  · rename_i h
    simp only [show ¬(360000 ≤ a.toNat ∨ 360000 ≤ b.toNat) by omega,ite_false]
    have small : ∀ z : UInt64, z.toNat = gapSize a.toNat b.toNat →
        (if z > 180000 then 360000-z else z).toNat = min (gapSize a.toNat b.toNat)
          (360000-gapSize a.toNat b.toNat) ∧
        (if z > 180000 then 360000-z else z).toNat ≤ 180000 ∧
        ((if z > 180000 then 360000-z else z) = 0 ↔ a = b) := by
      intro z hz
      unfold gapSize at hz ⊢
      split
      · rename_i high
        have sub : (360000-z).toNat = 360000-z.toNat := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
          rfl
        simp only [gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat] at high
        simp only [← UInt64.toNat_inj,sub,UInt64.reduceToNat]; omega
      · rename_i low
        simp only [gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat] at low
        simp only [← UInt64.toNat_inj,UInt64.reduceToNat]; omega
    exact small d eq
  · rename_i bad; simp [show 360000 ≤ a.toNat ∨ 360000 ≤ b.toNat by omega]

-- All lengths in micro-NM. When a leg has no fixed length, use an
-- unrestrictive bound. Zero is a real, degenerate segment.
def leadWindow (delta over map raw prior following : UInt64) : UInt64 :=
  let a := if raw < prior/2 then raw else prior/2
  if delta = 0 || delta ≥ 360000 || over = 1 || map = 1 then 0
  else if a < following/2 then a else following/2

def WindowModel (d o m t x y z : UInt64) : Prop :=
  z.toNat = (if d.toNat = 0 ∨ 360000 ≤ d.toNat ∨ o = 1 ∨ m = 1 then 0
    else min t.toNat (min (x.toNat/2) (y.toNat/2))) ∧
  z.toNat ≤ t.toNat ∧ 2*z.toNat ≤ x.toNat ∧ 2*z.toNat ≤ y.toNat

theorem window_spec (d o m t x y : UInt64) : WindowModel d o m t x y (leadWindow d o m t x y) := by
  have hz : d = 0 ↔ d.toNat = 0 := by rw [← UInt64.toNat_inj]; simp
  simp only [leadWindow,WindowModel,Bool.or_eq_true,decide_eq_true_eq,hz,ge_iff_le,
    UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,UInt64.toNat_div,UInt64.reduceToNat]
  simp only [or_assoc]
  split
  · simp
  · split <;> split <;> (try simp only [UInt64.toNat_div,UInt64.reduceToNat] at *) <;> omega

theorem disjoint_turns {d o m t x y u e p q w z v : UInt64}
    (before : WindowModel d o m t x y u) (after : WindowModel e p q w y z v) :
    u.toNat + v.toNat ≤ y.toNat := by
  have := before.2.2.2
  have := after.2.2.1
  omega

end Horizon
