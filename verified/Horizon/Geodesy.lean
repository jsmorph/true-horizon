module
public import Horizon.Spatial
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Horizon

-- A component of the separation between two rounded Cartesian positions.
-- The two half-unit rounding errors allow at most one unit of error here.
def Represents (a b : UInt64) (x : ℝ) : Prop :=
  ∃ u v : ℝ, x = u-v ∧ |(a.toNat : ℝ)-u| ≤ 1/2 ∧ |(b.toNat : ℝ)-v| ≤ 1/2

theorem represents_gap (a b : UInt64) (x : ℝ) (h : Represents a b x) :
    |((a.toNat : ℝ)-b.toNat)-x| ≤ 1 := by
  obtain ⟨u,v,rfl,hu,hv⟩ := h
  obtain ⟨l,r⟩ := abs_le.mp hu
  obtain ⟨l',r'⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gap_real (a b : Nat) : (sqGap a b : ℝ) = ((a : ℝ)-b)^2 := by
  unfold sqGap
  rcases le_total a b with hab|hba
  · rw [max_eq_right hab,min_eq_left hab,Nat.cast_pow,Nat.cast_sub hab]; ring
  · rw [max_eq_left hba,min_eq_right hba,Nat.cast_pow,Nat.cast_sub hba]

-- Distance between points changes by at most two units under rounding
-- each Cartesian coordinate to the nearest integer. Stay in squared
-- arithmetic and quantify over nonnegative lengths to avoid a sqrt oracle.
theorem length_upper (a b c x y z s t : ℝ)
    (h : s^2 = a^2+b^2+c^2) (k : t^2 = x^2+y^2+z^2)
    (ht : 0 ≤ t) (ha : |a-x| ≤ 1) (hb : |b-y| ≤ 1) (hc : |c-z| ≤ 1) :
    s ≤ t+2 := by
  have component (u v : ℝ) (hu : |u-v| ≤ 1) : u^2 ≤ v^2+2*|v|+1 := by
    have le : |u| ≤ |v|+1 := by
      have p := abs_add_le (u-v) v
      rw [sub_add_cancel] at p
      linarith
    have q := mul_self_le_mul_self (abs_nonneg u) le
    nlinarith only [q, sq_abs u, sq_abs v]
  have n : |x|+|y|+|z| ≤ 2*t := by
    have n' : (|x|+|y|+|z|)^2 ≤ 3*t^2 := by
      nlinarith only [k,sq_abs x,sq_abs y,sq_abs z,sq_nonneg (|x|-|y|),
        sq_nonneg (|y|-|z|),sq_nonneg (|x|-|z|)]
    nlinarith only [n',ht,sq_nonneg t]
  have bound : s^2 ≤ (t+2)^2 := by
    nlinarith only [n,h,k,component a x ha,component b y hb,component c z hc]
  nlinarith only [bound,ht]

def ChordError (d : UInt64) (x y z : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s^2 = d.toNat → t^2 = x^2+y^2+z^2 → |s-t| ≤ 2

theorem chord_error (a b c u v w : UInt64) (x y z : ℝ)
    (ha : a.toNat ≤ 20000000) (hb : b.toNat ≤ 20000000) (hc : c.toNat ≤ 20000000)
    (hu : u.toNat ≤ 20000000) (hv : v.toNat ≤ 20000000) (hw : w.toNat ≤ 20000000)
    (hx : Represents a u x) (hy : Represents b v y) (hz : Represents c w z) :
    ChordError (chord2 a b c u v w) x y z := by
  intro s t hs ht h k
  rw [chord_spec a b c u v w ha hb hc hu hv hw,Nat.cast_add,Nat.cast_add,
    gap_real,gap_real,gap_real] at h
  have i := represents_gap a u x hx
  have j := represents_gap b v y hy
  have l := represents_gap c w z hz
  have first := length_upper _ _ _ _ _ _ _ _ h k ht i j l
  rw [abs_sub_comm] at i j l
  have second := length_upper _ _ _ _ _ _ _ _ k h hs i j l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Horizon
