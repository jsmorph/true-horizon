import rv32.Paths
import rv32.Memory

open LeanExe.RV32
namespace Dwell
set_option maxHeartbeats 800000
def Header (off : UInt32) : Prop := off.toNat ≤ 20 ∧ off.toNat % 4 = 0

theorem plus (x : UInt32) (h : Header x) :
    (B + x).toNat = B.toNat + x.toNat := by
  have f := fits
  unfold Fits at f
  unfold Header at h
  rw [UInt32.toNat_add]
  omega

theorem same (m : Mem) (o v : UInt32) : read (put m o v) o = v := load_same _ _ _

theorem other (m : Mem) (p q v : UInt32)
    (hp : Header p) (hq : Header q) (ne : p ≠ q) : read (put m p v) q = read m q := by
  have f := fits
  have a := plus p hp
  have b := plus q hq
  unfold Header at hp hq
  unfold Fits at f
  rw [ne_eq, ← UInt32.toNat_inj] at ne
  exact load_other (by omega) (by omega) (by omega) m v

theorem read_mark (m : Mem) (i q : UInt32) (hi : i.toNat < 65536) (hq : Header q) :
    read (mark m i) q = read m q := by
  have f := fits
  have a := cell_nat f hi
  have b := plus q hq
  unfold Header at hq
  unfold Fits at f
  unfold read mark
  rw [load_other (by omega) (by omega) (by omega)]

theorem seen_put (m : Mem) (j o v : UInt32) (hj : j.toNat < 65536) (ho : Header o) :
    Seen B (put m o v) j ↔ Seen B m j := by
  have f := fits
  have a := cell_nat f hj
  have b := plus o ho
  unfold Header at ho
  unfold Fits at f
  unfold Seen put
  rw [load_other (by omega) (by omega) (by omega)]

theorem seen_mark (m : Mem) (i j : UInt32) (hi : i.toNat < 65536) (hj : j.toNat < 65536) :
    Seen B (mark m i) j ↔ Seen B m j ∨ j = i := remembered fits hi m hj

-- All bytes outside the complete state object, including the caller's stack.
def Frame (m t : Mem) := ∀ x : UInt32,
    x.toNat < B.toNat ∨ B.toNat + 8216 ≤ x.toNat → t x = m x

theorem store_frame (m : Mem) (p v x : UInt32) (lower : B.toNat ≤ p.toNat)
    (upper : p.toNat + 4 ≤ B.toNat + 8216)
    (hx : x.toNat < B.toNat ∨ B.toNat + 8216 ≤ x.toNat) :
    store32 m p v x = m x := by
  have f := fits
  have u := x.toNat_lt
  unfold Fits at f
  unfold store32
  rw [ite_eq_right]
  simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub, UInt32.reduceToNat]
  omega

theorem put_frame (m : Mem) (o v x : UInt32) (ho : Header o)
    (hx : x.toNat < B.toNat ∨ B.toNat + 8216 ≤ x.toNat) : put m o v x = m x := by
  have h := plus o ho
  unfold Header at ho
  exact store_frame m (B + o) v x (by omega) (by omega) hx

theorem mark_frame (m : Mem) (i x : UInt32) (hi : i.toNat < 65536)
    (hx : x.toNat < B.toNat ∨ B.toNat + 8216 ≤ x.toNat) : mark m i x = m x := by
  have slot := inside fits hi
  exact store_frame m (cell B i) _ x slot.2.1 slot.2.2 hx

def Effect (m t : Mem) (p a e : UInt32) (announced : Bool) :=
  read t 0 = read m 0 ∧ read t 4 = read m 4 ∧ read t 12 = read m 4 ∧
  read t 16 = p ∧ read t 20 = a ∧ read t 8 = e ∧ Frame m t ∧
  ∀ j : UInt32, j.toNat < 65536 → (Seen B t j ↔ Seen B m j ∨ (announced = true ∧ j = candidate m))

macro "effects" m:ident : tactic => `(tactic| (
  have hi : (candidate $m).toNat < 65536 := key_bound _
  simp (disch := first | assumption | unfold Header; decide +kernel | decide +kernel)
    only [Effect, tick, notify, recorded, reset, same, other, read_mark, and_true, true_and]
  constructor
  · intro x hx
    simp (disch := first | assumption | unfold Header; decide +kernel)
      only [tick, notify, recorded, reset, put_frame, mark_frame]
  · intro j hj
    simp (disch := first | assumption | unfold Header; decide +kernel)
      only [tick, notify, recorded, reset, seen_put, seen_mark, Bool.false_eq_true,
        false_and, or_false, true_and]
))

theorem reset_effect (m : Mem) (p : UInt32) :
    Effect m (tick (reset m p)) p 0 (read m 8) false := by effects m

theorem wait_effect (m : Mem) :
    Effect m (tick (put m 20 (total m))) (read m 16) (total m) (read m 8) false := by effects m

theorem notify_effect (m : Mem) :
    Effect m (tick (notify m)) 0 0 3 true := by effects m

theorem record_effect (m : Mem) :
    Effect m (tick (recorded m (candidate m))) 0 0 (read m 8) true := by effects m

end Dwell
