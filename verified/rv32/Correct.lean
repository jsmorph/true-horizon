import rv32.Effects

open LeanExe.RV32 Horizon
namespace Dwell
set_option maxHeartbeats 1500000

def seenFlag (m : Mem) : UInt64 :=
  if load32 m (cell B (candidate m)) &&& mask (candidate m) ≠ 0 then 1 else 0

def shortFlag (m : Mem) : UInt64 := if read m 8 = 2 then 1 else 0

abbrev Answer := UInt64 × UInt64 × UInt64
def reference (m : Mem) : Answer :=
  betterDwell (read m 16).toUInt64 (read m 20).toUInt64 (elapsed m).toUInt64
    (candidate m).toUInt64 (seenFlag m) (shortFlag m)

def Output (m t : Mem) (y : Answer) : Prop :=
  (read t 16).toUInt64 = y.1 ∧ (read t 20).toUInt64 = y.2.1 ∧
  Effect m t (read t 16) (read t 20) (if y.2.2 = 1 then 3 else read m 8) (decide (y.2.2 ≠ 0))

theorem output {m t : Mem} {p a : UInt32} (r : UInt64)
    (h : Effect m t p a (if r = 1 then 3 else read m 8) (decide (r ≠ 0))) :
    Output m t (p.toUInt64, a.toUInt64, r) := by
  have hp := h.2.2.2.1
  have ha := h.2.2.2.2.1
  unfold Output
  rw [hp, ha]
  exact ⟨rfl, rfl, h⟩

theorem sum64 (a d : UInt32) :
    (a.toUInt64 + d.toUInt64).toNat = a.toNat + d.toNat := by
  have ha := a.toNat_lt
  have hd := d.toNat_lt
  rw [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  omega

-- A wrapped 32-bit sum is already past the deadline. When it is below
-- the deadline it can be stored without any loss of precision.
theorem threshold (a d : UInt32) :
    (a.toUInt64 + d.toUInt64 ≥ 5000 ↔ d+a < a ∨ 5000 ≤ d+a) ∧
    (¬(d+a < a) → (d+a).toUInt64 = a.toUInt64 + d.toUInt64) := by
  have ha := a.toNat_lt
  have hd := d.toNat_lt
  simp only [ge_iff_le, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, sum64,
    UInt32.toNat_toUInt64, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    UInt32.toNat_add, UInt32.reduceToNat, UInt64.reduceToNat]
  omega

theorem implements (m : Mem) : Output m (tick (body m)) (reference m) := by
  have z : (candidate m).toUInt64 = 0 ↔ candidate m = 0 := UInt32.toUInt64_inj (b := 0)
  have big := threshold (read m 20) (elapsed m)
  have limit : (read m 20).toUInt64 + (elapsed m).toUInt64 ≥ 5000 ↔
      total m < read m 20 ∨ 5000 ≤ total m := big.1
  unfold body reference betterDwell
  simp only [Bool.or_eq_true, decide_eq_true_eq, z, limit]
  by_cases hz : candidate m = 0
  · simp only [hz, true_or, ↓reduceIte]
    exact output 0 (reset_effect m 0)
  simp only [hz, false_or, ↓reduceIte, seenFlag]
  split
  · simp only [↓reduceIte]
    exact output 0 (reset_effect m 0)
  simp only [show (0 : UInt64) ≠ 1 by decide, ↓reduceIte, shortFlag]
  split
  · simp only [↓reduceIte]
    exact output 2 (record_effect m)
  simp only [show (0 : UInt64) ≠ 1 by decide, ↓reduceIte, ne_eq, UInt32.toUInt64_inj]
  by_cases hp : read m 16 = candidate m
  · simp only [hp, not_true_eq_false, ↓reduceIte]
    by_cases hw : total m < read m 20
    · simp only [hw, true_or, ↓reduceIte]
      exact output 1 (notify_effect m)
    simp only [hw, false_or, ↓reduceIte]
    split
    · exact output 1 (notify_effect m)
    rw [← hp, ← big.2 hw]
    exact output 0 (wait_effect m)
  simp only [hp, Ne.symm hp, not_false_eq_true, ↓reduceIte]
  exact output 0 (reset_effect m _)

def Inputs (m : Mem) : Prop :=
  (read m 0).toNat ≤ 65535 ∧ (read m 8).toNat ≤ 2 ∧ (read m 20).toNat < 5000

def Contract (m : Mem) (t : State) : Prop :=
  let y := reference m
  let id := candidate m
  id.toNat = (if (read m 0).toNat = 65535 then 0 else (read m 0).toNat + 1) ∧
  (elapsed m).toNat = (2^32 - (read m 12).toNat + (read m 4).toNat) % 2^32 ∧
  DwellRule (read m 16).toUInt64 (read m 20).toUInt64 (elapsed m).toUInt64
    id.toUInt64 (seenFlag m) (shortFlag m) y ∧
  Output m t.mem y ∧ (read t.mem 20).toNat < 5000 ∧
  t.pc = (if y.2.2 = 1 then p56 else if read m 8 = 2 then p55
          else if read m 8 = 1 then p54 else p53)

theorem routes (m t : Mem) (h : Inputs m) (out : Output m t (reference m)) :
    destination (read t 8) =
      (if (reference m).2.2 = 1 then p56 else if read m 8 = 2 then p55
       else if read m 8 = 1 then p54 else p53) := by
  have evt := out.2.2.2.2.2.2.2.1
  rw [evt]
  have cases : read m 8 = 0 ∨ read m 8 = 1 ∨ read m 8 = 2 := by
    have small := h.2.1
    simp only [← UInt32.toNat_inj, UInt32.reduceToNat]
    omega
  split
  · rfl
  rcases cases with h0 | h1 | h2
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl

theorem dispatch_correct (c : Context) (hb : c.base = B) (pc : c.init.pc = entry)
    (h : Inputs c.init.mem) :
    ∃ n t, run c.P c.σ code n c.init = some t ∧ Contract c.init.mem t ∧
      (∀ r : Fin 31, r.val ≠ 0 → r.val ≠ 5 → r.val ≠ 6 → t.regs r = c.init.regs r) ∧
      t.trace = c.init.trace ∧ t.reads = c.init.reads := by
  let m := c.init.mem
  have hr := paths (a := c.init.x 1) (b := c.init.x 6) (d := c.init.x 7) (m := c.init.mem) hb
  unfold K Reaches at hr
  rw [start c p0 pc] at hr
  obtain ⟨n, t, ran, u, v, w, ht⟩ := hr
  subst t
  have out := implements m
  have spec := better_spec (read m 16).toUInt64 (read m 20).toUInt64 (elapsed m).toUInt64
    (candidate m).toUInt64 (seenFlag m) (shortFlag m)
    (by rw [UInt32.toNat_toUInt64]; exact h.2.2)
    (by rw [UInt32.toNat_toUInt64]; exact (elapsed m).toNat_lt)
  refine ⟨n, _, ran, ⟨key_spec _ h.1, UInt32.toNat_sub _ _, spec, out, ?_, routes m _ h out⟩,
    ?_, rfl, rfl⟩
  · change (read (tick (body m)) 20).toNat < 5000
    rw [← UInt32.toNat_toUInt64, out.2.1]
    exact spec.2.2.2.2.2.1
  · intro r h1 h6 h7
    simp only [snap, h1, h6, h7, ↓reduceIte]
end Dwell
