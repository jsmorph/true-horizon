module
public import Horizon.Curve
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Horizon

-- Only the radius and angle supplied to the executable are quantized.
-- At most 0.64 micro-NM additional error, including final rounding.
def ArcAccuracy (r l q : Nat) : Prop :=
  |(q : ℝ) - r * ((l-360000 : Nat) : ℝ) * Real.pi / 180000| ≤ 0.64

theorem arc_accuracy (r l q : Nat) (hr : r ≤ 200000000) (hl : l ≤ 720000)
    (h : ArcDistance r l q) : ArcAccuracy r l q := by
  have maxProd := Nat.mul_le_mul hr (show l-360000 ≤ 360000 by omega)
  have hi : ((r*(l-360000) : Nat) : ℝ) ≤ 72000000000000 := by exact_mod_cast maxProd
  have lo : 0 ≤ ((r*(l-360000) : Nat) : ℝ) := Nat.cast_nonneg _
  have left : (q : ℝ)*5978700000 ≤ ((r*(l-360000) : Nat) : ℝ)*104348 + 2989350000 := by
    exact_mod_cast h.2.1
  have right : ((r*(l-360000) : Nat) : ℝ)*104348 < (q : ℝ)*5978700000 + 2989350000 := by
    exact_mod_cast h.2.2
  unfold ArcAccuracy
  rw [← Nat.cast_mul]
  have lb := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le lo
  have ub := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le lo
  apply abs_le.mpr
  constructor <;> linarith only [hi,lo,left,right,lb,ub]

end Horizon
