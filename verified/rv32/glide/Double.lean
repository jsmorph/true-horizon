import rv32.glide.Flow
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

-- A binary64 is passed in two consecutive integer registers, low word
-- first. All magnitudes below use units of 2^(-1074). No host Float.
structure Pair where
  lo : W
  hi : W
  deriving DecidableEq, Repr

def tolerance : Pair := ⟨0xeb1c432d,0x3f1a36e2⟩
def previous : Pair := ⟨0xeb1c432c,0x3f1a36e2⟩
def capacity : Nat := 0x7ff0000000000000
def Pair.key (a : Pair) := a.hi.toNat % 2^31 * 2^32 + a.lo.toNat
def Pair.positive (a : Pair) : Pair := ⟨a.lo,a.hi &&& 0x7fffffff⟩
def Pair.finite (a : Pair) := a.key < capacity
instance (a : Pair) : Decidable a.finite := by unfold Pair.finite;infer_instance
def units (k : Nat) :=
  let e := k / 2^52
  if e = 0 then k else (2^52 + k % 2^52) * 2^(e-1)
def Pair.value (a : Pair) : Int :=
  if a.hi < 0x80000000 then ↑(units a.key) else -↑(units a.key)
def distance (a b : Pair) := (a.value-b.value).natAbs
def error (n k : Nat) := n - units k + (units k - n)

-- Nearest representable magnitude, resolving exact ties toward the even
-- significand. Infinity after overflow is allowed above the largest
-- finite number. Subtracting a nonfinite operand never yields a finite result.
def Rounded (a b z : Pair) : Prop :=
  if a.finite ∧ b.finite then
    (¬z.finite → units (capacity-1) < distance a b) ∧
    (z.finite → ∀ k, k < capacity →
      error (distance a b) z.key ≤ error (distance a b) k ∧
      (error (distance a b) z.key = error (distance a b) k → z.key ≠ k → z.key % 2 = 0))
  else ¬z.finite

-- Geographical specification independent of the ROM result words.
-- The upper endpoint of this closed interval is exactly the midpoint
-- below the linked tolerance. The predecessor is even.
def Near (a b : Pair) : Prop :=
  a.finite ∧ b.finite ∧ 2 * distance a b ≤ units previous.key + units tolerance.key
instance (a b : Pair) : Decidable (Near a b) := by unfold Near;infer_instance

theorem positive_image (x : Pair) :
    x.positive.key = x.key ∧ x.positive.hi < 0x80000000 := by
  have hi : x.positive.hi.toNat = x.hi.toNat % 2^31 := by
    rw [Pair.positive,UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 31
  constructor
  · unfold Pair.key
    rw [hi,Nat.mod_mod];rfl
  · rw [UInt32.lt_iff_toNat_lt,hi];exact Nat.mod_lt _ (by decide)

theorem units_lt {a b : Nat} (lt : a < b) : units a < units b := by
  let x := a / 2^52
  let y := b / 2^52
  have xy : x ≤ y := Nat.div_le_div_right (Nat.le_of_lt lt)
  by_cases small : y = 0
  · have h : x = 0 := by omega
    show (if x = 0 then a else _) < (if y = 0 then b else _)
    rw [ite_eq_left h,ite_eq_left small];exact lt
  have up : 2^52 * 2^(y-1) ≤ units b := by
    rw [units,ite_eq_right small]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  by_cases low : x = 0
  · rw [units,ite_eq_left low]
    have bound : a < 2^52 := by unfold x at low;omega
    exact Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos (by decide))) up)
  by_cases same : x = y
  · rw [units,units,ite_eq_right low,ite_eq_right small,show a/2^52 = b/2^52 from same]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
    unfold x y at same
    omega
  have exp : 2^x ≤ 2^(y-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have step : 2^x = 2^(x-1)*2 := by
    have l : x-1+1 = x := by omega
    exact (congrArg (fun n => 2^n) l.symm).trans (Nat.pow_succ _ _)
  have below : units a < 2^52 * 2^x := by
    rw [units,ite_eq_right low,step,←Nat.mul_assoc,Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le below (Nat.le_trans (Nat.mul_le_mul_left _ exp) up)

theorem threshold :
    previous.key+1 = tolerance.key ∧ tolerance.key % 2 = 1 ∧ tolerance.key < capacity-1 ∧
    10000 * (units previous.key + units tolerance.key) < 2 * 2^1074 ∧
    2 * 2^1074 < 10000 * (units tolerance.key + units (tolerance.key+1)) := by
  decide +kernel

theorem midpoint {a b z : Pair} (round : Rounded a b z) :
    z.key < tolerance.key ↔ Near a b := by
  obtain ⟨next,odd,room,_⟩ := threshold
  have lo := units_lt (a:=previous.key) (b:=tolerance.key) (by omega)
  have hi := units_lt room
  unfold Rounded at round
  unfold Near
  split at round
  · rename_i ok
    have bound : tolerance.key < capacity := by omega
    by_cases finite : z.finite
    · have h := round.2 finite
      have below := h previous.key (by omega)
      have above := h tolerance.key bound
      unfold error at below above
      refine ⟨fun lt => ⟨ok.1,ok.2,?_⟩,?_⟩
      · have smaller : units z.key ≤ units previous.key := by
          rcases Nat.eq_or_lt_of_le (show z.key ≤ previous.key by omega) with e|e
          · rw [e];exact Nat.le_refl _
          · exact Nat.le_of_lt (units_lt e)
        omega
      · rintro ⟨_,_,close⟩
        apply Classical.byContradiction;intro notSmall
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt notSmall) with eq|gt
        · have hr := congrArg units eq
          have even := below.2 (by omega) (by omega)
          omega
        · have bigger := units_lt gt
          omega
    · have large := round.1 finite
      unfold Pair.finite at finite
      omega
  · rename_i bad
    unfold Pair.finite at round
    exact ⟨fun _ => False.elim (by omega),fun h => False.elim (bad ⟨h.1,h.2.1⟩)⟩

-- Both coordinates here are binary64 inputs, with no input-rounding
-- assumption. Their exact difference is under 1/10000 degree. Rounded
-- subtraction still fails the strict comparison in this build.
def smallOffset : Pair := ⟨0,0x3bb80000⟩
theorem decimal_edge :
    distance tolerance smallOffset * 10000 < 2^1074 ∧ ¬ Near tolerance smallOffset ∧
    Near tolerance ⟨0,0x3bc00000⟩ ∧ Near ⟨0,0x80000000⟩ ⟨0,0⟩ := by
  decide +kernel
end GlideRV.Bridge.Glue.Flow.Geo
