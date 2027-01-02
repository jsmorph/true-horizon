import vsim.integrity.proof.Reasons
open P4 GlideRV
namespace VSIM.Integrity
set_option maxHeartbeats 4000000

theorem replay_iff (x : Words) :
    replay x = true ↔ ok x = true ∧ sample x = true ∧ (x 30).toNat ≤ (x 11).toNat := by
  simp only [replay,fresh,UInt32.lt_iff_toNat_lt]
  cases ok x <;> cases sample x <;> simp

theorem gap_iff (x : Words) :
    gap x = true ↔ ok x = true ∧ sample x = true ∧ x 11 ≠ 0 ∧
      (x 11).toNat + 1 < (x 30).toNat := by
  simp only [gap,prior,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at a
    have ne := next_id _ _ a.2
    rw [← beq_iff_eq,ne,decide_eq_true_eq] at c
    refine ⟨a.1.1,a.1.2,b,?_⟩
    have := UInt32.lt_iff_toNat_lt.mp a.2
    omega
  · rintro ⟨a,b,c,d⟩
    have lt : x 11 < x 30 := UInt32.lt_iff_toNat_lt.mpr (by omega)
    refine ⟨⟨by simp [fresh,a,b,lt],c⟩,?_⟩
    rw [← beq_iff_eq,next_id _ _ lt,decide_eq_true_eq]
    omega

theorem silence_iff (x : Words) :
    expired x = true ↔ ok x = true ∧ x 11 ≠ 0 ∧
    (lastTime x).us + 50000 < (current x 0).us := by
  simp [expired,prior,past_iff,and_assoc]

theorem clip_iff (x : Words) (i : Axis) :
    clip x i = true ↔ ok x = true ∧ sample x = true ∧
      (raw x i = 0 ∨ raw x i = 65535) := by
  simp [clip,and_assoc]

theorem clean_iff (x : Words) :
    clean x = true ↔ fresh x = true ∧
      (∀ i : Axis, clip x i = false ∧ repeated x i = false) := by
  simp only [clean,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff]
  constructor
  · intro a
    refine ⟨a.1,fun i => ?_⟩
    rcases axis i with rfl|rfl|rfl <;> simp at * <;> grind
  · rintro ⟨a,b⟩
    have z := b 0
    have u := b 1
    have v := b 2
    simp at *
    grind

theorem output {x y} (r : StepRule x y) :
    y 0 = flag (ready x) ∧ y 20 = flag (seed x) ∧ y 3 = flag (lock x) :=
  ⟨field r 0 (by decide), field r 20 (by decide), field r 3 (by decide)⟩

theorem withholding {x y} (r : StepRule x y)
    (fault : lock x = true ∨ expired x = true ∨ gap x = true ∨
      (sample x = true ∧ clean x = false)) : y 0 = 0 := by
  have noTick (a : sample x = true) : hold x = false := by
    have v : x 22 = 1 := by simpa [sample] using a
    simp [hold,tick,v]
  rw [(output r).1]
  rcases fault with f|f|f|⟨s,c⟩
  · simp [ready,hold,contiguous,fresh,ok,f,flag]
  · simp [ready,hold,contiguous,f,flag]
  · have s := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1).1).1).2
    simp [ready,contiguous,noTick s,f,flag]
  · simp [ready,noTick s,c,flag]

theorem sample_law {x y} (r : StepRule x y) (a : sample x = true) :
    y 20 = flag (clean x) ∧ (y 0 = 1 ↔ clean x = true ∧ contiguous x = true ∧ x 20 = 1) := by
  have v : x 22 = 1 := by simpa [sample] using a
  have quiet : hold x = false := by simp [hold,tick,v]
  rw [(output r).1,(output r).2.1]
  simp [seed,ready,quiet,flag,and_assoc]

theorem tick_law {x y} (r : StepRule x y) (a : tick x = true) :
    (y 0 = 1 ↔ ok x = true ∧ expired x = false ∧ x 0 = 1) ∧
    (y 20 = 1 ↔ ok x = true ∧ expired x = false ∧ x 20 = 1) := by
  have v : x 22 = 2 := by simpa [tick] using a
  have c : clean x = false := by simp [clean,fresh,sample,v]
  rw [(output r).1,(output r).2.1]
  simp [seed,ready,c,hold,a,flag,and_assoc]

namespace Program
variable {p : Program}

theorem sticky {x xs y z} (bad : x 3 = 1) (rest : p.Runs x xs y) (run : p.call y z) :
    z 3 = 1 ∧ z 0 = 0 ∧ z 20 = 0 := by
  have was : y 3 = 1 := by
    clear run
    induction rest with
    | nil => exact bad
    | push _ step ih => simp [(output (refines step)).2.2,lock,ih,flag]
  have f : lock y = true := by simp [lock,was]
  have q := output (refines run)
  exact ⟨by simp [q.2.2,f,flag],withholding (refines run) (.inl f),
    by simp [q.2.1,seed,clean,fresh,hold,ok,f,flag]⟩

theorem recovery {x y z} (start : x 20 = 0) (a : p.call x y) (b : p.call y z)
    (first : clean x = true) (second : sample y = true) :
    y 0 = 0 ∧ (z 0 = 1 ↔ clean y = true ∧ contiguous y = true) := by
  have s := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp first).1).1).2
  have seedOK := (sample_law (refines a) s).1
  have v : x 22 = 1 := by simpa [sample] using s
  rw [(sample_law (refines b) second).2]
  simp [(output (refines a)).1,ready,hold,tick,v,start,seedOK,first,flag]
end Program
end VSIM.Integrity
