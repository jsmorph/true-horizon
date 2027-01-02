import vsim.pair.proof.Spec
open P4 GlideRV
namespace VSIM.Pair
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem slot_step {x y} (h : StepRule x y) (s : Side) : readSlot y s = update x s := by
  cases s
  · exact congrArg (fun l : List W => readSlot (fun i => l[i]!) .a) h
  · exact congrArg (fun l : List W => readSlot (fun i => l[i]!) .b) h
theorem slot_reset {x y} (h : ResetRule x y) (s : Side) : readSlot y s = vacant := by
  cases s
  · exact congrArg (fun l : List W => readSlot (fun i => l[i]!) .a) h
  · exact congrArg (fun l : List W => readSlot (fun i => l[i]!) .b) h

structure Fields (x y : Words) : Prop where
  mask : y 0 = (readSlot y .a).deliver ||| (readSlot y .b).deliver * 2
  reason : y 1 = reasons x
  rx : y 2 = x 2
  boot : y 3 = x 3
  armed : y 4 = if opened x then 1 else x 4
  latest : high y = chooseK (opened x) (key x) (high x)
  marked : y 9 = if advanceMark x then 1 else x 9
  through : time y 10 = chooseT (advanceMark x) (now x) (time x 10)
  fault : y 36 = flag (lock x)

theorem fields {x y} (h : StepRule x y) : Fields x y := by
  constructor
  · rw [slot_step h,slot_step h]
    exact congrArg (fun l : List W => l[0]!) h
  · exact congrArg (fun l : List W => l[1]!) h
  · exact congrArg (fun l : List W => l[2]!) h
  · exact congrArg (fun l : List W => l[3]!) h
  · exact congrArg (fun l : List W => l[4]!) h
  · exact congrArg (fun l : List W => high (fun i => l[i]!)) h
  · exact congrArg (fun l : List W => l[9]!) h
  · exact congrArg (fun l : List W => time (fun i => l[i]!) 10) h
  · exact congrArg (fun l : List W => l[36]!) h

theorem prior {x y} (h : StepRule x y) (ok : y 36 = 0) : lock x = false ∧ x 36 = 0 := by
  rw [(fields h).fault] at ok
  cases k : lock x
  · simp [lock] at k
    exact ⟨rfl,k.1⟩
  · simp [k,flag] at ok

theorem safe {x} (h : ok x = true) :
    overflow x = false ∧ order x = false ∧ regress x = false ∧ breach x = false ∧
    unarmed x = false ∧ invalid x = false := by
  simp [ok,lock] at h
  grind

theorem arm_ok {x} (h : opened x = true) :
    future x = true ∧ ((now x).plus 250000).us = (now x).us + 250000 ∧
    (x 41 < 604800000) ∧ (seen x = true → (time x 10).us < (now x).us) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,o,_,_,_,i⟩ := safe a
  simp [order,b] at o
  simp [invalid,b] at i
  refine ⟨o.1.1.1,Time.safe _ _ o.2,i,?_⟩
  intro k
  have j := o.1.2
  simpa [stale,k,Time.lt_iff] using j

theorem alloc_open {x s} (a : alloc x s = true) : opened x = true :=
  (Bool.and_eq_true_iff.mp a).1
theorem alloc_free {x s} (a : alloc x s = true) : busy x s = false := by
  have h := alloc_open a
  have no := (safe (Bool.and_eq_true_iff.mp h).1).1
  have b := (Bool.and_eq_true_iff.mp h).2
  cases s <;> simp [alloc] at a <;> simp [overflow,b] at no <;> grind

theorem end_ok {x s} (f : finish x s = true) :
    ok x = true ∧ mark x = true ∧ busy x s = true ∧
    ((readSlot x s).t.plus 250000).us ≤ (now x).us := by
  simp only [finish,advanceMark,Bool.and_eq_true,Bool.not_eq_true'] at f
  have k := f.2
  rw [← Bool.not_eq_true,Time.lt_iff] at k
  exact ⟨f.1.1.1,f.1.1.2,f.1.2,Nat.le_of_not_lt k⟩

theorem no_alloc {x s} (h : busy x s = true) : alloc x s = false := by
  rw [← Bool.not_eq_true]
  exact fun a => by rw [alloc_free a] at h; contradiction

theorem live_next {x y s} (h : StepRule x y) (a : alloc x s = false)
    (b : busy y s = true) : busy x s = true ∧ finish x s = false := by
  unfold busy at b
  rw [slot_step h,update] at b
  cases f : finish x s <;> simp [a,f] at b
  exact ⟨by simpa [busy] using b,rfl⟩

theorem pulse {x y} (h : StepRule x y) (s : Side) :
    (readSlot y s).closed = flag (finish x s) ∧
    (readSlot y s).deliver = flag (finish x s && accepted (readSlot x s).bag) := by
  rw [slot_step h]
  simp [update,accepted,Bool.and_assoc]

theorem quarantine {x y} (h : StepRule x y) (bad : lock x = true) :
    y 36 = 1 ∧ y 0 = 0 ∧ ∀ s, (readSlot y s).closed = 0 ∧
      (readSlot y s).bag = (readSlot x s).bag ∧ (readSlot y s).key = (readSlot x s).key := by
  have o : ok x = false := by simp [ok,bad]
  refine ⟨by simp [(fields h).fault,bad,flag],?_,?_⟩
  · simp [(fields h).mask,(pulse h _).2,finish,advanceMark,o,flag]
  · intro s
    rw [slot_step h]
    simp [update,alloc,opened,finish,advanceMark,nextBag,record,o,chooseK,chooseBag,ingest,flag]

theorem full {x} (a : mine x = true) (b : arm x = true)
    (u : busy x .a = true) (v : busy x .b = true) : lock x = true := by
  simp [lock,a,overflow,b,u,v]
theorem broken_promise {x} (a : mine x = true) (p : part x = true) (m : seen x = true)
    (t : (now x).us ≤ (time x 10).us) : lock x = true := by
  have b : (time x 10).earlier (now x) = false := by
    rw [← Bool.not_eq_true,Time.lt_iff]; exact Nat.not_lt.mpr t
  simp [lock,a,breach,p,stale,m,b]
end VSIM.Pair
