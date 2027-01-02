import vsim.integrity.proof.Compare
import vsim.integrity.proof.Native

open P4 GlideRV
namespace VSIM.Integrity
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem field {y : Words} {l : List W} (h : outputs y = l) (i : Nat) (b : i < 21) :
    y i = l[i]! := by
  rw [← h,outputs]
  simp [getElem!_pos,b]

theorem axis (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem stamp_eq {a b c d : W} (h : a = c) (k : b = d) : Time.mk a b = Time.mk c d := by rw [h,k]

theorem initial_model {x y} (r : ResetRule x y) : Models y (Log.start (x 21)) := by
  have f := field r
  constructor
  · exact f 0 (by decide)
  · exact f 2 (by decide)
  · exact f 3 (by decide)
  · exact f 4 (by decide)
  · intro i
    rcases axis i with rfl|rfl|rfl
    · exact stamp_eq (f 5 (by decide)) (f 6 (by decide))
    · exact stamp_eq (f 7 (by decide)) (f 8 (by decide))
    · exact stamp_eq (f 9 (by decide)) (f 10 (by decide))
  · exact f 11 (by decide)
  · exact stamp_eq (f 12 (by decide)) (f 13 (by decide))
  · intro i
    rcases axis i with rfl|rfl|rfl
    · exact f 14 (by decide)
    · exact f 15 (by decide)
    · exact f 16 (by decide)
  · intro i
    rcases axis i with rfl|rfl|rfl
    · exact congrArg UInt32.toNat (f 17 (by decide))
    · exact congrArg UInt32.toNat (f 18 (by decide))
    · exact congrArg UInt32.toNat (f 19 (by decide))
  · exact f 20 (by decide)

theorem saved_clock {x y} (r : StepRule x y) (i : Axis) :
    previous y i = if ok x then current x i else previous x i := by
  have f := field r
  have eq : previous y i = ⟨save x (2*i.val), save x (2*i.val+1)⟩ := by
    rcases axis i with rfl|rfl|rfl
    · exact stamp_eq (f 5 (by decide)) (f 6 (by decide))
    · exact stamp_eq (f 7 (by decide)) (f 8 (by decide))
    · exact stamp_eq (f 9 (by decide)) (f 10 (by decide))
  rw [eq]
  cases a : ok x <;> simp [save,a,current,previous,stamp,Nat.add_assoc]

theorem saved_code {x y} (r : StepRule x y) (i : Axis) :
    lastRaw y i = if fresh x then raw x i else lastRaw x i := by
  rcases axis i with rfl|rfl|rfl
  · exact field r 14 (by decide)
  · exact field r 15 (by decide)
  · exact field r 16 (by decide)

theorem saved_count {x y} (r : StepRule x y) (i : Axis) : counter y i = count x i := by
  rcases axis i with rfl|rfl|rfl
  · exact field r 17 (by decide)
  · exact field r 18 (by decide)
  · exact field r 19 (by decide)

theorem saved_time {x y} (r : StepRule x y) :
    lastTime y = if fresh x then current x 0 else lastTime x := by
  have eq : lastTime y = ⟨takeNew x (x 24) (x 12),takeNew x (x 25) (x 13)⟩ :=
    stamp_eq (field r 12 (by decide)) (field r 13 (by decide))
  rw [eq]
  cases a : fresh x <;> simp [takeNew,a,current,lastTime,stamp]

theorem hold_exclusive {x} (a : hold x = true) : clean x = false := by
  have t : x 22 = 2 := by simp [hold,tick] at a; exact a.1.2
  simp [clean,fresh,sample,t]

theorem run_length {h x} (m : Models x h) :
    (h.advance x).run.length =
      if hold x then h.run.length else
      if clean x then (if contiguous x then h.run.length + 1 else 1) else 0 := by
  simp only [Log.advance,← m.hold_eq,← m.clean_eq]
  cases u : hold x
  · cases a : clean x
    · rfl
    · have f := (Bool.and_eq_true_iff.mp a).1
      rw [m.follow_eq f]
      cases follows (frame x) h.frames <;> rfl
  · rfl

theorem next_model {x y h} (m : Models x h) (r : StepRule x y) : Models y (h.advance x) := by
  have f := field r
  constructor
  · have ret : y 0 = flag (ready x) := f 0 (by decide)
    rw [ret,ready,m.status,m.started,flag_one,flag_one,run_length m]
    cases t : hold x
    · cases clean x <;> cases contiguous x <;> simp
    · simp [hold_exclusive t]
  · exact (show y 2 = x 2 from f 2 (by decide)).trans m.session
  · have fault : y 3 = flag (lock x) := f 3 (by decide)
    simp only [fault,Log.advance,← m.accept_eq,ok,Bool.not_not]
  · have eq : y 4 = if ok x then 1 else x 4 := f 4 (by decide)
    simp only [eq,Log.advance,← m.accept_eq,m.clocks]
    cases ok x <;> rfl
  · intro i
    rw [saved_clock r,m.priorTime i]
    simp only [Log.advance,Log.prev,← m.accept_eq]
    cases ok x <;> rfl
  · have eq : y 11 = if fresh x then x 30 else x 11 := f 11 (by decide)
    simp only [eq,m.seq,Log.advance,← m.fresh_eq]
    cases fresh x <;> rfl
  · rw [saved_time r,m.time]
    simp only [Log.advance,← m.fresh_eq]
    cases fresh x <;> rfl
  · intro i
    rw [saved_code r,m.value i]
    simp only [Log.advance,← m.fresh_eq]
    cases fresh x <;> rfl
  · intro i
    rw [saved_count r]
    exact m.count_exact i
  · have eq : y 20 = flag (seed x) := f 20 (by decide)
    rw [eq,seed,m.started,flag_one,run_length m]
    cases t : hold x
    · cases clean x <;> cases contiguous x <;> simp
    · simp [hold_exclusive t]

namespace Program
variable {p : Program}
theorem history {b start xs x} (reset : p.init b start) (path : p.Runs start xs x) :
    Models x (Log.replayLog (b 21) xs) := by
  induction path with
  | nil => exact initial_model (initialized reset)
  | push _ run ih =>
    unfold Log.replayLog
    rw [List.foldl_append]
    exact next_model ih (refines run)
end Program
end VSIM.Integrity
