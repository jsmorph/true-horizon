import vsim.pair.proof.Decisions
open P4 GlideRV
namespace VSIM.Pair
open Imu.Deadline (observation observation_key observation_append_late)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

theorem watermark_step {x y} (step : StepRule x y) (marked : seen x = true) :
    seen y = true ∧ (time x 10).us ≤ (time y 10).us := by
  rw [seen,(fields step).marked,(fields step).through]
  cases a : advanceMark x
  · exact ⟨marked,Nat.le_refl _⟩
  · obtain ⟨o,m⟩ := Bool.and_eq_true_iff.mp a
    have h := (safe o).2.2.1
    simp [regress,marked,m] at h
    rw [← Bool.not_eq_true,Time.lt_iff,Nat.not_lt] at h
    exact ⟨rfl,h⟩

theorem output_mask {x y} (h : StepRule x y) :
    y 0 = flag (finish x .a && accepted (readSlot x .a).bag) |||
      flag (finish x .b && accepted (readSlot x .b).bag) * 2 := by
  rw [(fields h).mask,(pulse h .a).2,(pulse h .b).2]

theorem independent (e : Imu.Deadline.Epoch) (rs more : List Packet) (due : e.t + e.delay ≤ e.through)
    (h : ∀ r ∈ more, r.key = e.key → e.through < r.arrival) :
    observation e (rs ++ more) = observation e rs := by
  have future : ∀ r ∈ more.filter (fun r => decide (r.key = e.key)), e.t + e.delay < r.arrival := by
    intro r hr
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hr
    exact Nat.lt_of_le_of_lt due (h r mem (of_decide_eq_true yes))
  have l := observation_key e (rs ++ more)
  rw [List.filter_append] at l
  exact l.symm.trans ((observation_append_late e _ _ future).trans (observation_key e rs))

namespace Program
variable {m : Program}

theorem separate (n : Names) {b start xs x y} (reset : m.init b start)
    (path : m.Runs start xs x) (run : m.call x y)
    (a : (readSlot y .a).closed = 1) (c : (readSlot y .b).closed = 1) :
    (readSlot y .a).key ≠ (readSlot y .b).key := by
  have step := refines run
  have f := (finishes step).mp a
  have g := (finishes step).mp c
  have o := (end_ok f).1
  have zero : x 36 = 0 := by simp [ok,lock] at o;exact o.2.1
  have inv := invariant n (initialized reset) (history path) zero
  rw [(closed_slot step f).2.1,(closed_slot step g).2.1]
  exact inv.distinct (end_ok f).2.2.1 (end_ok g).2.2.1

theorem sticky {x xs y z} (bad : x 36 = 1) (p : m.Runs x xs y) (h : m.call y z) :
    z 36 = 1 ∧ z 0 = 0 ∧ ∀ s, (readSlot z s).closed = 0 := by
  have locked : y 36 = 1 := by
    clear h
    induction p with
    | nil => exact bad
    | push _ st ih => exact (quarantine (refines st) (by simp [lock,ih])).1
  obtain ⟨a,b,c⟩ := quarantine (refines h) (by simp [lock,locked])
  exact ⟨a,b,fun s => (c s).1⟩

-- A trace with no contract fault after closure cannot add an in-window
-- occurrence of the same key, even across any number of slot reuses.
theorem promised {x xs y} (n : Names) (path : m.Runs x xs y) (wm : seen x = true)
    (healthy : y 36 = 0) (k : Key) :
    seen y = true ∧ (time x 10).us ≤ (time y 10).us ∧ named n y k = named n x k ∧
      ∀ r ∈ packets n xs, r.key = named n x k → (time x 10).us < r.arrival := by
  induction path with
  | nil => exact ⟨wm,Nat.le_refl _,rfl,by simp [packets]⟩
  | @push xs a b _ h ih =>
    have step := refines h
    obtain ⟨l,z⟩ := prior step healthy
    obtain ⟨m,t,id,rs⟩ := ih z
    obtain ⟨v,u⟩ := watermark_step step m
    refine ⟨v,Nat.le_trans t u,(binding step k).trans id,?_⟩
    intro r mem eq
    rw [packet_log,List.mem_append] at mem
    rcases mem with old|new
    · exact rs r old eq
    · split at new
      · rename_i partA
        simp only [List.mem_singleton] at new
        subst r
        rw [← id,key_eq] at eq
        have after : (time a 10).us < (now a).us := by
          apply Nat.lt_of_not_le
          intro nope
          have fault := broken_promise eq.1 partA m nope
          rw [l] at fault
          exact Bool.false_ne_true fault
        exact Nat.lt_of_le_of_lt t after
      · simp at new

theorem stable (n : Names) {b start xs x y s more q}
    (reset : m.init b start) (path : m.Runs start xs x) (run : m.call x y)
    (closed : (readSlot y s).closed = 1) (rest : m.Runs y more q) (healthy : q 36 = 0) :
    decision (readSlot y s) =
      project (observation (epoch n x s (now x).us) (packets n xs ++ packets n more)) := by
  have step := refines run
  have f := (finishes step).mp closed
  have m := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1).1
  have wm : seen y = true := by simp [seen,(fields step).marked,m]
  have wmTime : time y 10 = now x := by simp [(fields step).through,m,chooseT]
  have h := (promised n rest wm healthy (readSlot x s).key).2.2.2
  rw [wmTime,binding step] at h
  obtain ⟨_,_,due,base⟩ := closure n reset path run closed
  have eq := independent (epoch n x s (now x).us) (packets n xs) (packets n more) due h
  exact base.trans (congrArg project eq).symm
end Program
end VSIM.Pair
