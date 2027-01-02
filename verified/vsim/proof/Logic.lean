import vsim.proof.Machine
open P4 GlideRV
namespace VSIM
-- The circuits use these word-level expressions. Their Boolean meanings
-- are proved here for all operands, including the 32-bit boundaries.
def eqw (x y : W) := bit (x ^^^ y) 1
def inv (x : W) := 1-x
def both (x y : W) := x &&& y
def either (x y : W) := x ||| y
def pick (b x y : W) := y + (x-y)*b

theorem eqw_flag (x y : W) : eqw x y = flag (x == y) := by
  have h : x ^^^ y < 1 ↔ x = y := by
    rw [show x ^^^ y < 1 ↔ x ^^^ y = 0 by
      simp only [UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj,UInt32.reduceToNat];omega]
    exact UInt32.xor_eq_zero_iff
  simp [eqw,bit,h,flag]
theorem bit_flag (x y : W) : bit x y = flag (decide (x < y)) := by simp [bit,flag]
theorem inv_flag (x : Bool) : inv (flag x) = flag (!x) := by cases x <;> rfl
theorem both_flag (x y : Bool) : both (flag x) (flag y) = flag (x && y) := by cases x <;> cases y <;> rfl
theorem either_flag (x y : Bool) : either (flag x) (flag y) = flag (x || y) := by cases x <;> cases y <;> rfl
theorem pick_flag (v : Bool) (x y : W) : pick (flag v) x y = (if v then x else y) := by
  cases v <;> simp [pick,flag]
  rw [UInt32.add_comm,UInt32.sub_add_cancel]

structure Time where
  lo : W
  hi : W
  deriving DecidableEq

def Time.us (t : Time) : Nat := t.hi.toNat * 4294967296 + t.lo.toNat
def Time.earlier (t u : Time) : Bool :=
  decide (t.hi < u.hi) || ((t.hi == u.hi) && decide (t.lo < u.lo))
def Time.plus (t : Time) (d : W) : Time :=
  ⟨t.lo+d,t.hi + flag (decide (t.lo+d < t.lo))⟩
theorem Time.lt_iff (t u : Time) : t.earlier u = true ↔ t.us < u.us := by
  simp [earlier,us,UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj]
  have := UInt32.toNat_lt t.lo
  have := UInt32.toNat_lt u.lo
  omega
theorem Time.plus_exact (t : Time) (d : W) :
    (t.plus d).us = (t.us + d.toNat) % 18446744073709551616 := by
  have L := UInt32.toNat_lt t.lo
  have H := UInt32.toNat_lt t.hi
  have D := UInt32.toNat_lt d
  simp only [plus,us,flag,decide_eq_true_eq,UInt32.lt_iff_toNat_lt,UInt32.toNat_add]
  split <;> simp only [UInt32.reduceToNat] <;> omega
theorem Time.safe (t : Time) (d : W) (ok : (t.plus d).earlier t = false) :
    (t.plus d).us = t.us + d.toNat := by
  rw [←Bool.not_eq_true,lt_iff,plus_exact] at ok
  have := UInt32.toNat_lt d
  rw [plus_exact,Nat.mod_eq_of_lt (by omega)]
end VSIM
