import vsim.integrity.proof.History

open P4 GlideRV
namespace VSIM.Integrity
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem flag_one (b : Bool) : (flag b == 1) = b := by cases b <;> decide
theorem flag_zero (b : Bool) : (flag b == 0) = !b := by cases b <;> decide
theorem flag_zero_iff (b : Bool) : flag b = 0 ↔ b = false := by cases b <;> decide

theorem next_id (a b : W) (inc : a < b) :
    (b == a+1) = decide (b.toNat = a.toNat+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← UInt32.toNat_inj,UInt32.toNat_add]
  have := UInt32.toNat_lt b
  rw [UInt32.lt_iff_toNat_lt] at inc
  simp only [UInt32.reduceToNat]
  omega

theorem bump_exact (a : W) : (bump a).toNat = min 100 (a.toNat+1) := by
  unfold bump
  split <;> simp only [decide_eq_true_eq,UInt32.lt_iff_toNat_lt,UInt32.toNat_add,
    UInt32.reduceToNat] at * <;> omega

namespace Models
variable {x : Words} {h : Log} (m : Models x h)
include m

theorem time_ok : Timely x ↔ h.clocks (capture x) = true := by
  have a : previous x 0 = h.prev 0 := m.priorTime 0
  have b : previous x 1 = h.prev 1 := m.priorTime 1
  have c : previous x 2 = h.prev 2 := m.priorTime 2
  simp only [Timely,duration,a,b,c,seen,m.clocks,flag_one,Log.clocks,capture]
  cases e : h.times.isEmpty <;> simp [Span,Log.span,and_assoc]

theorem accept_eq : ok x = h.accept x := by
  apply Bool.eq_iff_iff.mpr
  rw [usable,m.time_ok,m.frozen,flag_zero_iff]
  simp only [Log.accept,headerBad,m.session,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,and_assoc]

theorem fresh_eq : fresh x = h.newer x := by
  simp only [fresh,m.accept_eq,m.seq,UInt32.lt_iff_toNat_lt,Log.newer,frame]
  rfl

theorem hold_eq : hold x = h.keep x := by
  have e : past (lastTime x) (current x 0) 50000 =
      decide ((last h.frames).t.us + 50000 < (current x 0).us) := by
    apply Bool.eq_iff_iff.mpr
    rw [past_iff,m.time,decide_eq_true_eq]
    rfl
  simp only [hold,Log.keep,expired,prior,m.seq,m.accept_eq,e,late,frame,bne]
  cases h.accept x <;> simp <;> rfl

theorem follow_eq (a : fresh x = true) :
    contiguous x = follows (frame x) h.frames := by
  have e : past (lastTime x) (current x 0) 50000 =
      decide ((last h.frames).t.us + 50000 < (current x 0).us) := by
    apply Bool.eq_iff_iff.mpr
    rw [past_iff,m.time,decide_eq_true_eq]
    rfl
  have inc := (Bool.and_eq_true_iff.mp a).2
  have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1
  have nxt := next_id _ _ (of_decide_eq_true inc)
  rw [m.seq] at nxt
  simp only [contiguous,gap,expired,prior,nxt,a,yes,
    m.seq,e,follows,late,frame,bne]
  cases ((last h.frames).seq == 0) <;> simp <;> rfl

theorem count_exact (i : Axis) :
    (count x i).toNat = min 100 (equalTail i (h.advance x).frames) := by
  simp only [Log.advance,← m.fresh_eq]
  cases a : fresh x
  · simpa [count,a] using m.repeats i
  · simp only [count,same,a,m.follow_eq a,m.value i,equalTail,ite_true]
    change (if follows (frame x) h.frames && raw x i == (last h.frames).code i
      then bump (counter x i) else 0).toNat =
      min 100 (if follows (frame x) h.frames && raw x i == (last h.frames).code i
      then equalTail i h.frames + 1 else 0)
    split <;> simp [bump_exact,m.repeats] <;> omega

theorem repeat_exact (i : Axis) (a : fresh x = true) :
    repeated x i = suspect (frame x) h.frames i := by
  have k := m.count_exact i
  simp only [Log.advance,← m.fresh_eq,a,ite_true] at k
  apply Bool.eq_iff_iff.mpr
  simp only [repeated,a,Bool.true_and,beq_iff_eq,← UInt32.toNat_inj,k,suspect,
    decide_eq_true_eq,UInt32.reduceToNat]
  omega

theorem clean_eq : clean x = h.good x := by
  simp only [Log.good,← m.fresh_eq,clean]
  cases a : fresh x
  · rfl
  · have q := (Bool.and_eq_true_iff.mp a).1
    rw [show repeated x 0 = _ from m.repeat_exact 0 a,
        show repeated x 1 = _ from m.repeat_exact 1 a,
        show repeated x 2 = _ from m.repeat_exact 2 a]
    simp only [clip,q,Bool.true_and]
    rfl
end Models
end VSIM.Integrity
