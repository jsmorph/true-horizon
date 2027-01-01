import rv32.Correct
open LeanExe.RV32 Horizon
namespace Dwell

-- The abstract history is a list of keys already announced this declaration.
-- Each call preserves its representation for the next call.
def Represents (m : Mem) (xs : List UInt64) :=
  xs.Nodup ∧ ∀ j : UInt32, j.toNat < 65536 → (Seen B m j ↔ j.toUInt64 ∈ xs)

theorem empty_history (m : Mem)
    (zero : ∀ j : UInt32, j.toNat < 65536 → load32 m (cell B j) = 0) :
    Represents m [] := by
  refine ⟨by simp, ?_⟩
  intro j hj
  simp [Seen, zero j hj]

def HistoryStep (before m t : Mem) : Prop :=
  ∀ xs, Represents before xs →
  let i := (candidate m).toUInt64
  let p := (read before 16).toUInt64
  let a := (read before 20).toUInt64
  let dt := (elapsed m).toUInt64
  let sh := shortFlag m
  DwellRule p a dt i (if i ∈ xs then 1 else 0) sh (reference m) ∧
  Represents t (remember xs p a dt i sh)

theorem history {s t : State} {m : Mem} (h : Contract m t)
    (pre : read m 16 = read s.mem 16) (age : read m 20 = read s.mem 20)
    (same : ∀ j : UInt32, j.toNat < 65536 → (Seen B m j ↔ Seen B s.mem j)) :
    HistoryStep s.mem m t.mem := by
  intro xs rep
  dsimp only
  have rel (j : UInt32) (b : j.toNat < 65536) :
      Seen B m j ↔ j.toUInt64 ∈ xs := (same j b).trans (rep.2 j b)
  have flag : (if (candidate m).toUInt64 ∈ xs then (1 : UInt64) else 0) = seenFlag m := by
    have sameKey := rel (candidate m) (key_bound _)
    unfold Seen at sameKey
    simp only [seenFlag, sameKey]
  rw [← pre, ← age, flag]
  refine ⟨h.2.2.1, (remember_once xs _ _ _ _ _ rep.1).1, ?_⟩
  intro j hj
  have eff := h.2.2.2.1.2.2
  have bits := eff.2.2.2.2.2.2.2 j hj
  rw [bits, rel j hj]
  unfold remember
  rw [flag]
  change (_ ∨ (decide ((reference m).2.2 ≠ 0) = true ∧ _)) ↔
    _ ∈ (if (reference m).2.2 = 0 then xs else _ :: xs)
  split <;> simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, decide_false,
    decide_true, Bool.false_eq_true, false_and, true_and, false_or, List.mem_cons,
    UInt32.toUInt64_inj, or_comm]

end Dwell
