import rv32.glide.Wire
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

structure Row where
  airport : W
  score : W
  surface : W
  length : W

def Allowed (except : W) (x : Row) : Prop :=
  x.airport.toNat < 65535 ∧ x.airport ≠ except ∧
  1820000000 < x.score.toNat ∧ x.score.toNat ≤ 2400000000 ∧
  x.surface.toNat ≤ 2 ∧ x.length.toNat ≤ 3

instance (except : W) (x : Row) : Decidable (Allowed except x) := by
  unfold Allowed
  infer_instance

def gate (except : W) (x : Row) :=
  bit x.airport 65535 &&& bit 0 (x.airport-except) &&&
    bit (x.score-1820000001) 580000000 &&& bit x.surface 3 &&& bit x.length 4

private theorem conjunction (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : W) else 0) &&& (if q then 1 else 0)) = (if p ∧ q then 1 else 0) := by
  by_cases a : p <;> by_cases b : q <;> simp [a,b]

theorem subtract (x y : W) : 0 < x-y ↔ x ≠ y := by
  have h : ∀ z : W, 0 < z ↔ z ≠ 0 := by
    intro z
    simp only [ne_eq,UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj,UInt32.reduceToNat];omega
  rw [h,ne_eq,UInt32.sub_eq_iff_eq_add,UInt32.zero_add]

theorem gate_rule (except : W) (x : Row) : gate except x = if Allowed except x then 1 else 0 := by
  have range : x.score-1820000001 < 580000000 ↔
      1820000000 < x.score.toNat ∧ x.score.toNat ≤ 2400000000 := by
    have h := x.score.toNat_lt
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.reduceToNat];omega
  have id : x.airport < 65535 ↔ x.airport.toNat < 65535 := by simp [UInt32.lt_iff_toNat_lt]
  have surf : x.surface < 3 ↔ x.surface.toNat ≤ 2 := by simp [UInt32.lt_iff_toNat_lt];omega
  have len : x.length < 4 ↔ x.length.toNat ≤ 3 := by simp [UInt32.lt_iff_toNat_lt];omega
  simp only [gate,bit,conjunction,range,subtract,id,surf,len,Allowed,and_assoc]

def fav (w id : W) := bit (w-id) 1

theorem fav_rule (w id : W) : fav w id = if w = id then 1 else 0 := by
  have h : w-id < 1 ↔ w = id := by
    have z : ∀ x : W, x < 1 ↔ x = 0 := by
      intro x
      simp only [UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj,UInt32.reduceToNat];omega
    rw [z,UInt32.sub_eq_iff_eq_add,UInt32.zero_add]
  simp only [fav,bit,h]

theorem index_rule (old slot w id : W) :
    old+(slot-old)*fav w id = if w = id then slot else old := by
  rw [fav_rule]
  split
  · rw [UInt32.mul_one,UInt32.add_comm,UInt32.sub_add_cancel]
  · simp

def count (n : W) := n * bit n 13

theorem count_rule (n : W) : (count n).toNat = if n.toNat ≤ 12 then n.toNat else 0 := by
  simp only [count,bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
  split <;> simp <;> omega

def cursor (c : Context) (i : Nat) := regs c.entry 11 + UInt32.ofNat (40*i)

structure Packed (c : Context) (i : Nat) (x : Row) : Prop where
  id : Source c (cursor c i+4) x.airport
  score : Source c (cursor c i+28) x.score
  surface : Source c (cursor c i+36) x.surface
  length : Source c (cursor c i+40) x.length

-- Length and field inputs are read at the actual offsets of Result.
structure Published (c : Context) (n : W) (rows : List Row) : Prop where
  header : Source c (regs c.entry 11+0) n
  size : rows.length = if n.toNat ≤ 12 then n.toNat else 0
  fields : ∀ i x, rows[i]? = some x → Packed c i x

theorem Published.bound {c n rows} (h : Published c n rows) : rows.length ≤ 12 := by
  rw [h.size]
  split <;> omega

end GlideRV.Bridge.Fill
