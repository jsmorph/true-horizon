import rv32.glide.GuardMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Clamp
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- FMIN.S/FMAX.S select a number when exactly one operand is NaN.
-- Break the zero tie using -0 below +0. Order all other non-NaN
-- encodings by the same signed-magnitude rank as FLT.S.
def signaling (x : W) : Bool := Guard.nan x && decide (Guard.mag x < 0x7fc00000)

def lower (x y : W) := Guard.ordered x < Guard.ordered y ∨
  (x = 0x80000000 ∧ y = 0)
instance (x y : W) : Decidable (lower x y) := by unfold lower;infer_instance

def pick (minimum : Bool) (x y : W) : W :=
  if Guard.nan x then (if Guard.nan y then 0x7fc00000 else y)
  else if Guard.nan y then x
  else if lower x y then (if minimum then x else y) else (if minimum then y else x)

theorem unordered (x : W) :
    Guard.nan x = true ↔ 0x7f800000 < x%0x80000000 := by
  rw [Guard.nan,decide_eq_true_eq,Guard.mag,UInt32.lt_iff_toNat_lt,UInt32.toNat_mod]
  rfl

theorem floor_zero (x : W) (ok : Guard.nan x = false) :
    pick false x 0 = if 0x80000000 ≤ x then 0 else x := by
  have ordered : lower x 0 ↔ 0x80000000 ≤ x := by
    simp only [lower,Guard.ordered,Guard.mag,UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,
      ←UInt32.toNat_inj,UInt32.reduceToNat]
    have bound := UInt32.toNat_lt x
    simp only [and_true]
    split <;> split <;> omega
  simp only [pick,ok,show Guard.nan 0 = false by decide +kernel,Bool.false_eq_true,↓reduceIte]
  by_cases sign : 0x80000000 ≤ x
  · rw [ite_eq_left (ordered.mpr sign),ite_eq_left sign]
  · rw [ite_eq_right (mt ordered.mp sign),ite_eq_right sign]

theorem below_limit (x : W) : lower x limit ↔ 0x80000000 ≤ x ∨ x < limit := by
  unfold limit
  simp only [lower,Guard.ordered,Guard.mag,UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,
    ←UInt32.toNat_inj,UInt32.reduceToNat]
  split <;> split <;> omega

theorem exact_clamp (x : W) : pick false (pick true x limit) 0 = clamp x := by
  have good : Guard.nan limit = false := by decide +kernel
  have cap : pick false limit 0 = limit := by decide +kernel
  by_cases nan : Guard.nan x = true
  · rw [clamp,ite_eq_left ((unordered x).mp nan)]
    simp only [pick,nan,good,Bool.false_eq_true,↓reduceIte];decide +kernel
  have ok : Guard.nan x = false := Bool.eq_false_iff.mpr nan
  rw [clamp,ite_eq_right (mt (unordered x).mpr nan)]
  have eq : pick true x limit = if lower x limit then x else limit := by
    simp only [pick,ok,good,Bool.false_eq_true,↓reduceIte]
  rw [eq]
  by_cases neg : 0x80000000 ≤ x
  · rw [ite_eq_left ((below_limit x).mpr (.inl neg)),floor_zero x ok,ite_eq_left neg,ite_eq_left neg]
  rw [ite_eq_right neg]
  by_cases lt : x < limit
  · rw [ite_eq_left ((below_limit x).mpr (.inr lt)),floor_zero x ok,ite_eq_right neg]
    change x = if x ≤ limit then x else limit
    rw [ite_eq_left (UInt32.le_of_lt lt)]
  · rw [ite_eq_right (mt (below_limit x).mp (fun h => h.elim neg lt)),cap]
    change limit = if x ≤ limit then x else limit
    split
    · rename_i le;exact UInt32.le_antisymm (UInt32.not_lt.mp lt) le
    · rfl

end GlideRV.Bridge.Glue.Flow.Clamp
