import rv32.glide.FP32Ops
namespace GlideRV.Bridge.Glue.Flow.FP32
set_option maxHeartbeats 6000000

theorem Lower {n d k b : Nat} (positive : 0 < d) (h : Rounded n d k)
    (bound : b ≤ capacity) (value : grid d b ≤ n) : b ≤ k := by
  by_cases good : b ≤ k
  · exact good
  have bad : k < b := by omega
  have lt := grid_lt positive bad
  have rule := (h.2 b bound).1
  unfold error at rule
  omega

theorem Upper {n d k b : Nat} (positive : 0 < d) (h : Rounded n d k)
    (bound : b ≤ capacity) (value : n ≤ grid d b) : k ≤ b := by
  by_cases good : k ≤ b
  · exact good
  have bad : b < k := by omega
  have lt := grid_lt positive bad
  have rule := (h.2 b bound).1
  unfold error at rule
  omega

theorem exactGrid {n d k b : Nat} (positive : 0 < d) (h : Rounded n d k)
    (bound : b ≤ capacity) (value : n = grid d b) : k = b := by
  exact Nat.le_antisymm (Upper positive h bound (by omega)) (Lower positive h bound (by omega))

-- All unsigned 32-bit conversions are finite and nonnegative.
theorem uint32_finite (n : Nat) (limit : n < 2^32) :
    key (fromNat n) ≤ 0x4f800000 ∧ negative (fromNat n) = false := by
  obtain ⟨rule,sign⟩ := integer n
  refine ⟨Upper (by decide) rule (by decide) ?_,sign⟩
  have exactVal : grid 1 0x4f800000 = 2^32*unit := by decide +kernel
  rw [exactVal]
  exact Nat.mul_le_mul_right _ (by omega)

-- Inputs in tenths of a knot have an exact threshold at 10.
theorem ground_speed (n : Nat) (bound : n < 2^32) :
    let converted := fromNat n
    let g := quotient converted 0x41200000
    key g ≤ 0x4f800000 ∧ negative g = false ∧
    (0x3f800000 < key g ↔ 10 < n) := by
  obtain ⟨conv,convSign⟩ := uint32_finite n bound
  have convFinite : finite (fromNat n) := by unfold finite capacity;omega
  have tenFinite : finite 0x41200000 := by unfold finite;decide +kernel
  have tenNZ : zero 0x41200000 = false := by decide +kernel
  have tenSign : negative 0x41200000 = false := by decide +kernel
  obtain ⟨rule,sign⟩ := div_correct (fromNat n) 0x41200000 convFinite tenFinite tenNZ
  have denPos : 0 < units (key 0x41200000) := by decide +kernel
  have limit : key (quotient (fromNat n) 0x41200000) ≤ 0x4f800000 := by
    apply Upper denPos rule (by decide)
    have le : units (key (fromNat n)) ≤ units 0x4f800000 := by
      rcases Nat.eq_or_lt_of_le conv with eq|lt
      · exact Nat.le_of_eq (congrArg units eq)
      · exact Nat.le_of_lt (units_lt lt)
    have numeric : units 0x4f800000 * unit ≤ grid (units (key 0x41200000)) 0x4f800000 := by decide +kernel
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) numeric
  simp only [convSign,tenSign] at sign
  refine ⟨limit,sign,?_⟩
  have small (h : n ≤ 10) : key (fromNat n) ≤ 0x41200000 := by
    apply Upper (by decide) (integer n).1 (by decide)
    have ten : grid 1 0x41200000 = 10*unit := by decide +kernel
    rw [ten]
    exact Nat.mul_le_mul_right _ h
  have large (h : 10 < n) : 0x41300000 ≤ key (fromNat n) := by
    apply Lower (by decide) (integer n).1 (by decide)
    have eleven : grid 1 0x41300000 = 11*unit := by decide +kernel
    rw [eleven]
    exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · intro high
    by_cases yes : 10 < n
    · exact yes
    have h : n ≤ 10 := by omega
    have le : units (key (fromNat n)) ≤ units 0x41200000 := by
      rcases Nat.eq_or_lt_of_le (small h) with eq|lt
      · exact Nat.le_of_eq (congrArg units eq)
      · exact Nat.le_of_lt (units_lt lt)
    have cap : key (quotient (fromNat n) 0x41200000) ≤ 0x3f800000 := by
      apply Upper denPos rule (by decide)
      have value : units 0x41200000*unit = grid (units (key 0x41200000)) 0x3f800000 := by decide +kernel
      rw [←value]
      exact Nat.mul_le_mul_right _ le
    omega
  · intro high
    have le : units 0x41300000 ≤ units (key (fromNat n)) := by
      rcases Nat.eq_or_lt_of_le (large high) with eq|lt
      · exact Nat.le_of_eq (congrArg units eq)
      · exact Nat.le_of_lt (units_lt lt)
    have gap : 0x3f800001 ≤ key (quotient (fromNat n) 0x41200000) := by
      apply Lower denPos rule (by decide)
      have value : grid (units (key 0x41200000)) 0x3f800001 ≤ units 0x41300000*unit := by decide +kernel
      exact Nat.le_trans value (Nat.mul_le_mul_right _ le)
    omega

end GlideRV.Bridge.Glue.Flow.FP32
