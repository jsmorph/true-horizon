import vsim.pair.proof.History
open P4 GlideRV
namespace VSIM.Pair
set_option maxHeartbeats 2000000

theorem corresponding {x s n xs t} (b : busy x s = true)
    (sound : Sound n xs x s) (l : lock x = false) (p : part x = true) :
    record x s = decide ((packet n x).key = (epoch n x s t).key ∧
      (packet n x).arrival ≤ (epoch n x s t).t + (epoch n x s t).delay) := by
  apply Bool.eq_iff_iff.mpr
  simp only [record,ok,l,p,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,same_key b]
  have d : late x s = false ↔ (now x).us ≤ (readSlot x s).t.us + 250000 := by
    rw [late,← Bool.not_eq_true,Time.lt_iff,sound.exactTime,Nat.not_lt]
  simp only [d,packet,epoch,and_true,and_assoc]

theorem bag_more {x s n xs} (b : busy x s = true)
    (sound : Sound n xs x s) (l : lock x = false) (t : Nat) :
    nextBag x s = summaryOf (epoch n x s t) (packets n (xs ++ [x])) := by
  rw [packet_log]
  split
  · rename_i p
    rw [extend, nextBag,corresponding b sound l p (t:=t),sound.data t]
    have a : (now x).earlier (readSlot x s).t =
        decide ((packet n x).arrival < (epoch n x s t).t) := by
      apply Bool.eq_iff_iff.mpr
      rw [Time.lt_iff,decide_eq_true_eq]
      rfl
    have k : (x 39 == 2) = decide ((packet n x).kind = .pvt) := by
      unfold packet
      cases h : x 39 == 2 <;> rfl
    rw [a,k]
    rfl
  · rename_i h
    simp [nextBag,record,h,no_record,sound.data t]

theorem stays_pending {x y s n xs} (step : StepRule x y)
    (sound : Sound n xs x s) (b : busy x s = true) (f : finish x s = false)
    (z : (readSlot y s).t = (readSlot x s).t) (w : seen y = true) :
    (time y 10).us < (readSlot y s).t.us + 250000 := by
  rw [z,(fields step).through]
  cases m : advanceMark x
  · have v : seen x = true := by simpa [seen,(fields step).marked,m] using w
    exact sound.pending v
  · simp [finish,m,b,Time.lt_iff,sound.exactTime] at f
    exact f

theorem live_sound {x y n xs} (inv : Inv n xs x) (step : StepRule x y)
    (l : lock x = false) (s : Side) (b : busy y s = true) : Sound n (xs ++ [x]) y s := by
  cases a : alloc x s
  · obtain ⟨active,wait⟩ := live_next step a b
    have old := inv.slots s active
    have k : (readSlot y s).key = (readSlot x s).key := by
      rw [slot_step step,update];simp [a,chooseK]
    have t : (readSlot y s).t = (readSlot x s).t := by
      rw [slot_step step,update];simp [a,chooseT]
    refine ⟨k.symm ▸ advance step _ old.known,by rw [t];exact old.exactTime,
      stays_pending step old active wait t,?_⟩
    intro u
    have eq : epoch n y s u = epoch n x s u := by simp [epoch,k,t,binding step]
    rw [eq,← bag_more active old l,slot_step step,update]
    simp [a,chooseBag]
  · have o := alloc_open a
    have k : (readSlot y s).key = key x := by rw [slot_step step,update];simp [a,chooseK]
    have t : (readSlot y s).t = now x := by rw [slot_step step,update];simp [a,chooseT]
    have m : advanceMark x = false := by
      have j : x 39 = 1 := by simpa [arm] using (Bool.and_eq_true_iff.mp o).2
      simp [advanceMark,mark,j]
    refine ⟨by rw [k];exact open_high step o,by rw [t];exact (arm_ok o).2.1,?_,?_⟩
    · intro w
      have p := (arm_ok o).2.2.2 (by simpa [seen,(fields step).marked,m] using w)
      rw [t,(fields step).through,m]
      exact Nat.lt_of_lt_of_le p (Nat.le_add_right _ _)
    · intro u
      have eq : epoch n y s u = ⟨named n x (key x),(now x).us,250000,u⟩ := by
        simp [epoch,k,t,binding step]
      rw [eq,summary_new inv o,slot_step step,update]
      simp [a,chooseBag,empty]

theorem distinct_step {x y n xs} (inv : Inv n xs x) (step : StepRule x y)
    (a : busy y .a = true) (b : busy y .b = true) :
    (readSlot y .a).key ≠ (readSlot y .b).key := by
  have k (s : Side) : (readSlot y s).key =
      if alloc x s then key x else (readSlot x s).key := by
    rw [slot_step step,update]
    cases v : alloc x s <;> simp [chooseK]
  rw [k,k]
  cases u : alloc x .a <;> cases v : alloc x .b
  · exact inv.distinct (live_next step u a).1 (live_next step v b).1
  · have z := future_new (alloc_open v) (inv.slots _ (live_next step u a).1).known
    exact fun h => Nat.ne_of_lt z (congrArg rank h)
  · have z := future_new (alloc_open u) (inv.slots _ (live_next step v b).1).known
    exact fun h => Nat.ne_of_lt z (congrArg rank (Eq.symm h))
  · simp [alloc] at u v
    grind

inductive Trace (start : Words) : List Words → Words → Prop
  | nil : Trace start [] start
  | push {xs x y} : Trace start xs x → StepRule x y → Trace start (xs ++ [x]) y

theorem invariant {b start xs x} (n : Names) (reset : ResetRule b start)
    (path : Trace start xs x) (clean : x 36 = 0) : Inv n xs x := by
  induction path with
  | nil =>
    have idle (s : Side) : busy start s = false := by simp [busy,slot_reset reset,vacant]
    exact ⟨by simp [NoFuture,packets],by simp [idle],by simp [idle]⟩
  | push _ step ih =>
    obtain ⟨l,c⟩ := prior step clean
    exact ⟨range_step (ih c) step l,live_sound (ih c) step l,distinct_step (ih c) step⟩
end VSIM.Pair
