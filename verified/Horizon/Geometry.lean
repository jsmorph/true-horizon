module
public import Horizon.Encounter
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Horizon

-- Squared range at a real-valued time in seconds, scaled by 36².
-- A knot covers one centi-NM in 36 seconds.
def Contact (r c v d t : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ 1296*r + v*s*s ≤ 1296*d + 72*c*s

theorem minimize (r c v d t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    (if v*t ≤ 36*c then 1296*r + v*t*t ≤ 1296*d + 72*c*t else r*v ≤ d*v + c*c) ↔
      Contact r c v d t := by
  split
  · rename_i last
    refine ⟨fun h => ⟨t, ht, le_rfl, h⟩, ?_⟩
    rintro ⟨s, _, hs, h⟩
    have k : 0 ≤ 72*c - v*(t+s) := by nlinarith only [last, mul_le_mul_of_nonneg_left hs hv]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hs) k]
  · rename_i before
    have vp : 0 < v := by
      by_contra! h
      nlinarith only [before, hc, mul_nonpos_of_nonpos_of_nonneg h ht]
    constructor
    · intro h
      refine ⟨36*c/v, div_nonneg (mul_nonneg (by norm_num) hc) hv,
        (div_le_iff₀ vp).mpr (by nlinarith only [before]), ?_⟩
      field_simp
      nlinarith only [h, mul_le_mul_of_nonneg_right h hv]
    · rintro ⟨s, _, _, h⟩
      nlinarith only [mul_le_mul_of_nonneg_left h hv, sq_nonneg (v*s-36*c)]

theorem reaches_contact (r c v d t : UInt64) (hr : r.toNat ≤ 100000000)
    (hc : c.toNat ≤ 100000000) (hv : v.toNat ≤ 10000000)
    (hd : d.toNat ≤ 10000) (ht : t.toNat ≤ 60) :
    reaches r c v d t = 1 ↔ Contact r.toNat c.toNat v.toNat d.toNat t.toNat := by
  rw [reaches_spec r c v d t hr hc hv hd ht, ReachesModel,
    ← minimize _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  norm_cast

-- Negative radial closure is clipped to zero for the forward-time
-- minimum. For a diverging track the minimum is at time zero.
theorem contact_vectors (x y u w d t : ℝ) (ht : 0 ≤ t) :
    Contact (x*x+y*y) (max 0 (-(x*u+y*w))) (u*u+w*w) d t ↔
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ (36*x+u*s)^2 + (36*y+w*s)^2 ≤ 1296*d := by
  unfold Contact
  rcases le_total 0 (-(x*u+y*w)) with h | h
  · rw [max_eq_right h]
    apply exists_congr
    intro s
    have eq : (36*x+u*s)^2 + (36*y+w*s)^2 =
        1296*(x*x+y*y) + (u*u+w*w)*s*s - 72*(-(x*u+y*w))*s := by ring
    rw [eq, sub_le_iff_le_add]
  · rw [max_eq_left h]
    have nonneg (s : ℝ) : 0 ≤ (u*u+w*w)*s*s := by
      rw [mul_assoc]; exact mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (mul_self_nonneg _)
    constructor
    · rintro ⟨s, _, _, e⟩
      exact ⟨0, le_rfl, ht, by nlinarith only [e, nonneg s]⟩
    · rintro ⟨s, hs, _, e⟩
      exact ⟨0, le_rfl, ht, by nlinarith only [e, nonneg s,
        mul_nonpos_of_nonpos_of_nonneg h hs]⟩

-- The CPA fractions also specify a global minimum in continuous time.
theorem closest_minimum (r c v n q : ℝ) (hv : 0 < v) (hc : 0 ≤ c)
    (hn : n = 36*c) (hq : q+c*c = r*v) :
    0 ≤ n/v ∧ ∀ s : ℝ, 1296*r + v*s*s - 72*c*s =
      1296*(q/v) + v*(s-n/v)^2 := by
  subst n
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hc) hv.le, fun s => ?_⟩
  rw [show q = r*v-c*c by linarith only [hq]]
  field_simp
  ring

end Horizon
