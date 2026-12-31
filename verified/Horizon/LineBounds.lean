module
public import Horizon.Track
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Horizon

-- Coordinates are represented exactly on the micro-NM grid.
-- True east and north direction components s,t are dimensionless.
def LineAccuracy (x y u v : UInt64) (out : UInt64 × UInt64) : Prop :=
  let a : ℝ := shiftPos x
  let b : ℝ := shiftPos y
  let c : ℝ := trackWord out.1
  let d : ℝ := trackWord out.2
  ∀ s t : ℝ, |(shiftUnit u : ℝ)-1000000*s| ≤ 1/2 → |(shiftUnit v : ℝ)-1000000*t| ≤ 1/2 →
    |c/1000000 - (a*t-b*s)| ≤ (|a|+|b|)/2000000 ∧
    |d/1000000 + (a*s+b*t)| ≤ (|a|+|b|)/2000000

theorem line_accuracy (x y u v : UInt64) (out : UInt64 × UInt64)
    (h : LineModel x y u v out) : LineAccuracy x y u v out := by
  simp only [LineAccuracy,h.1,h.2,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_add]
  intro s t hs ht
  have bound (a b e f : ℝ) (he : |e| ≤ 1/2) (hf : |f| ≤ 1/2) :
      |a*e + b*f| ≤ (|a|+|b|)/2 := by
    have ab := abs_add_le (a*e) (b*f)
    rw [abs_mul,abs_mul] at ab
    linarith only [ab, mul_le_mul_of_nonneg_left he (abs_nonneg a),
      mul_le_mul_of_nonneg_left hf (abs_nonneg b)]
  have c := bound (shiftPos x) (- (shiftPos y : ℝ)) _ _ ht hs
  have d := bound (- (shiftPos x : ℝ)) (- (shiftPos y : ℝ)) _ _ hs ht
  rw [abs_neg] at c
  simp only [abs_neg] at d
  constructor
  · obtain ⟨i,j⟩ := abs_le.mp c
    exact abs_le.mpr ⟨by linarith only [i],by linarith only [j]⟩
  · obtain ⟨i,j⟩ := abs_le.mp d
    exact abs_le.mpr ⟨by linarith only [i],by linarith only [j]⟩

-- Both channel signs matter. Moving along the course reduces to-go by
-- exactly the distance traveled and leaves the signed side unchanged.
theorem line_translation (a b s t h : ℝ) (unit : s*s+t*t = 1) :
    (a+h*s)*t-(b+h*t)*s = a*t-b*s ∧
    -((a+h*s)*s+(b+h*t)*t) = -(a*s+b*t)-h := by
  constructor
  · ring
  · linarith only [congrArg (fun x => h*x) unit]

end Horizon
