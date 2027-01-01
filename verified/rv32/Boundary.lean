import rv32.Entry
import rv32.History

open LeanExe.RV32
namespace Dwell
set_option maxHeartbeats 1200000

-- The stack saves cannot change a word of the persistent state.
theorem spill_preserves {P : Platform} {s : State} (h : Call P s) {a : UInt32}
    (slot : Slot B a) : load32 (spill s) a = load32 s.mem a := by
  have fs := fits
  have hs := h.stack
  have limit := (getR s 2).toNat_lt
  have eq : (sp s).toNat = (getR s 2).toNat - 16 := by
    rw [sp, UInt32.toNat_add, show (-16 : UInt32).toNat = 4294967280 by decide +kernel]
    omega
  have eq8 : (sp s + 8).toNat = (sp s).toNat + 8 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]
    omega
  have eq12 : (sp s + 12).toNat = (sp s).toNat + 12 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]
    omega
  unfold Slot at slot
  unfold Fits at fs
  unfold spill
  rw [load_other (by omega) (by omega) (by omega), load_other (by omega) (by omega) (by omega)]

-- The P4 calling convention supplies now in a1, the unsigned candidate
-- airport (or 65535) in a2 and the fallback Event in a3.
def Arguments (s : State) (m : Mem) : Prop :=
  read m 0 = getR s 12 ∧ read m 4 = getR s 11 ∧ read m 8 = getR s 13 ∧
  read m 12 = read s.mem 12 ∧ read m 16 = read s.mem 16 ∧ read m 20 = read s.mem 20 ∧
  ∀ j : UInt32, j.toNat < 65536 → (Seen B m j ↔ Seen B s.mem j)

theorem arguments {P : Platform} {s : State} (h : Call P s) : Arguments s (passed s) := by
  simp (disch := first | unfold Header; decide +kernel | decide +kernel)
    only [Arguments, passed, same, other, true_and]
  refine ⟨spill_preserves h (by unfold Slot; decide +kernel),
          spill_preserves h (by unfold Slot; decide +kernel),
          spill_preserves h (by unfold Slot; decide +kernel), ?_⟩
  intro j hj
  simp (disch := first | assumption | unfold Header; decide +kernel) only [seen_put]
  unfold Seen
  rw [spill_preserves h (inside fits hj)]

def Preserved (u t : State) : Prop :=
  (∀ r : Fin 31, r.val ≠ 0 → r.val ≠ 5 → r.val ≠ 6 → t.regs r = u.regs r) ∧
  t.trace = u.trace ∧ t.reads = u.reads

def Executes (setupWords : List UInt32) (program : Code) : Prop :=
  ∀ (P : Platform) (σ : Nat → UInt32) (s : State), Call P s →
    ∃ u n t,
      prepare P s (setupWords.mapM decodeSetup) = some u ∧
      u.pc = entry ∧ u.mem = passed s ∧ Arguments s u.mem ∧
      run P σ program n u = some t ∧ Contract u.mem t ∧ HistoryStep s.mem u.mem t.mem ∧
      Preserved u t ∧
      t.trace = s.trace ∧ t.reads = s.reads

theorem verified : Executes prologue code := by
  intro P σ s h
  obtain ⟨u, first, pc, ptr, mem, trace, reads⟩ := entered h
  have args : Arguments s u.mem := by rw [mem]; exact arguments h
  have inputs : Inputs u.mem := by
    unfold Inputs
    rw [args.1, args.2.2.1, args.2.2.2.2.2.1]
    exact ⟨h.raw, h.fallback, h.age⟩
  let c : Context := ⟨P, σ, u, B, ptr, h.state⟩
  obtain ⟨n, t, ran, result, frame, ht, hr⟩ := dispatch_correct c rfl pc inputs
  have hist := history (s := s) result args.2.2.2.2.1 args.2.2.2.2.2.1 args.2.2.2.2.2.2
  exact ⟨u, n, t, first, pc, mem, args, ran, result, hist,
    ⟨frame, ht, hr⟩, ht.trans trace, hr.trans reads⟩

end Dwell
