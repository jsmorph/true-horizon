import rv32.glide.ClampFloat
open P4
namespace GlideRV.Bridge.Glue.Flow.FP32
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

-- All finite magnitudes in integer units of 2^-149. The extra value
-- at capacity is the virtual next power of two for overflow rounding.
def capacity : Nat := 0x7f800000
def units (k : Nat) :=
  let e := k / 2^23
  if e = 0 then k else (2^23 + k % 2^23) * 2^(e-1)

theorem units_lt {a b : Nat} (lt : a < b) : units a < units b := by
  let x := a / 2^23
  let y := b / 2^23
  have xy : x ≤ y := Nat.div_le_div_right (Nat.le_of_lt lt)
  by_cases small : y = 0
  · have h : x = 0 := by omega
    show (if x = 0 then a else _) < (if y = 0 then b else _)
    rw [ite_eq_left h,ite_eq_left small];exact lt
  have up : 2^23 * 2^(y-1) ≤ units b := by
    rw [units,ite_eq_right small]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  by_cases low : x = 0
  · rw [units,ite_eq_left low]
    have bound : a < 2^23 := by unfold x at low;omega
    exact Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos (by decide))) up)
  by_cases same : x = y
  · rw [units,units,ite_eq_right low,ite_eq_right small,show a/2^23 = b/2^23 from same]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
    unfold x y at same
    omega
  have exp : 2^x ≤ 2^(y-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have step : 2^x = 2^(x-1)*2 := by
    have l : x-1+1 = x := by omega
    exact (congrArg (fun n => 2^n) l.symm).trans (Nat.pow_succ _ _)
  have below : units a < 2^23 * 2^x := by
    rw [units,ite_eq_right low,step,←Nat.mul_assoc,Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le below (Nat.le_trans (Nat.mul_le_mul_left _ exp) up)


def grid (d k : Nat) := units k*d

theorem grid_lt {d a b : Nat} (positive : 0 < d) (lt : a < b) :
    grid d a < grid d b := Nat.mul_lt_mul_of_pos_right (units_lt lt) positive

end GlideRV.Bridge.Glue.Flow.FP32
