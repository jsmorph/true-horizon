import rv32.Words
open LeanExe.RV32
namespace Dwell
set_option maxHeartbeats 1500000

theorem load_same (m : Mem) (addr value : UInt32) :
    load32 (store32 m addr value) addr = value := by
  have f (i : UInt32) : addr + i - addr = i := by rw [UInt32.add_comm, UInt32.add_sub_cancel]
  simp [load32, store32, f]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have cut (x : BitVec 32) {k : Nat} (hk : k < 32) :
      (x % 256#32)[k] = (decide (k < 8) && x[k]) := Nat.testBit_mod_two_pow x.toNat 8 k
  simp
  simp only [cut, BitVec.getElem_ushiftRight]
  by_cases a : i < 8
  · simp [a, show i < 16 by omega, show i < 24 by omega]
  by_cases b : i < 16
  · simp [a, b, show i < 24 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
  by_cases c : i < 24
  · simp [a, b, c, show ¬i - 8 < 8 by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
  simp [a, b, c, show ¬i - 8 < 8 by omega, show ¬i - 16 < 8 by omega,
    show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem load_other {p q : UInt32}
    (pfit : p.toNat + 4 ≤ 2^32) (qfit : q.toNat + 4 ≤ 2^32)
    (apart : p.toNat + 4 ≤ q.toNat ∨ q.toNat + 4 ≤ p.toNat)
    (m : Mem) (v : UInt32) :
    load32 (store32 m p v) q = load32 m q := by
  have read (i : UInt32) (hi : i < 4) : store32 m p v (q+i) = m (q+i) := by
    unfold store32
    rw [ite_eq_right]
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub, UInt32.toNat_add, UInt32.reduceToNat] at *
    omega
  have h : store32 m p v q = m q := by simpa using read 0 (by decide)
  unfold load32
  rw [h, read 1 (by decide), read 2 (by decide), read 3 (by decide)]

theorem or_mask (x i j : UInt32) :
    ((x ||| mask i) &&& mask j ≠ 0) ↔
    (x &&& mask j ≠ 0 ∨ i.toNat % 32 = j.toNat % 32) := by
  have bit (u : UInt32) {k : Nat} (hk : k < 32) :
      (mask u).toBitVec[k] = decide (k = u.toNat % 32) := by
    have eq : (mask u).toBitVec = 1#32 <<< (u.toNat % 32) := by
      simp [mask, BitVec.shiftLeft_eq']
    rw [eq, BitVec.getElem_shiftLeft, BitVec.getElem_one]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    omega
  have both : mask i &&& mask j ≠ 0 ↔ i.toNat % 32 = j.toNat % 32 := by
    constructor
    · intro ne
      apply Classical.byContradiction
      intro diff
      apply ne
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro k hk
      simp only [UInt32.toBitVec_and, BitVec.getElem_and, bit, UInt32.toBitVec_zero,
        BitVec.getElem_zero]
      by_cases e : k = i.toNat % 32
      · simp [e, diff]
      simp [e]
    · intro same eq
      have atbit := congrArg (fun v : UInt32 => v.toBitVec[i.toNat % 32]'(by omega)) eq
      simp only [UInt32.toBitVec_and, BitVec.getElem_and, bit, UInt32.toBitVec_zero,
        BitVec.getElem_zero] at atbit
      simp [same] at atbit
  rw [← both]
  simp only [ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt32.toBitVec_or,
    UInt32.toBitVec_zero, BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]
  grind

theorem remembered {base i : UInt32} (fit : Fits base) (hi : i.toNat < 65536)
    (m : Mem) {j : UInt32} (hj : j.toNat < 65536) :
    Seen base (store32 m (cell base i) (load32 m (cell base i) ||| mask i)) j ↔
    Seen base m j ∨ j = i := by
  have a := cell_nat fit hi
  have b := cell_nat fit hj
  unfold Seen
  by_cases h : cell base j = cell base i
  · rw [h, load_same, or_mask]
    rw [h] at b
    have hh : i.toNat % 32 = j.toNat % 32 ↔ j = i := by rw [← UInt32.toNat_inj]; omega
    rw [hh]
  · have hd : (cell base j).toNat ≠ (cell base i).toNat := mt UInt32.toNat_inj.mp h
    unfold Fits at fit
    rw [load_other (by omega) (by omega) (by omega)]
    simp [show j ≠ i from fun e => h (by rw [e])]
end Dwell
