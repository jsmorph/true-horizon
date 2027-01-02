import vsim.pair.proof.Native
open P4 GlideRV
namespace VSIM.Pair
open Imu.Deadline (observation observation_pending_iff observation_extend)
set_option maxHeartbeats 2500000

def decision (z : Slot) : Option (W × W) :=
  if z.deliver == 1 then some (z.bag.pvt,z.bag.cov) else none

theorem finishes {x y s} (step : StepRule x y) :
    (readSlot y s).closed = 1 ↔ finish x s = true := by
  rw [(pulse step s).1];cases finish x s <;> decide

theorem closed_slot {x y s} (step : StepRule x y) (f : finish x s = true) :
    busy y s = false ∧ (readSlot y s).key = (readSlot x s).key ∧
    (readSlot y s).t = (readSlot x s).t ∧
    (readSlot y s).bag = (readSlot x s).bag ∧
    decision (readSlot y s) = ids (readSlot x s).bag := by
  obtain ⟨_,m,b,_⟩ := end_ok f
  have a := no_alloc b
  have h : x 39 = 4 := by simpa [mark] using m
  have r : record x s = false := by simp [record,part,h]
  have bag : (readSlot y s).bag = (readSlot x s).bag := by
    rw [slot_step step,update]
    simp [a,chooseBag,nextBag,r,no_record]
  refine ⟨?_,?_,?_,bag,?_⟩
  · simp [busy,slot_step step,update,a,f]
  · simp [slot_step step,update,a,chooseK]
  · simp [slot_step step,update,a,chooseT]
  · rw [decision,bag,(pulse step s).2,f,ids]
    cases accepted (readSlot x s).bag <;> simp [flag]

theorem mark_closes {x y n xs s} (inv : Inv n xs x) (step : StepRule x y)
    (b : busy x s = true) (m : advanceMark x = true) :
    (readSlot y s).closed = 1 ↔ (readSlot x s).t.us + 250000 ≤ (now x).us := by
  rw [finishes step,finish,m,b]
  simp only [Bool.true_and,Bool.not_eq_true',← Bool.not_eq_true,Time.lt_iff,
    (inv.slots s b).exactTime,Nat.not_lt]

theorem isolation {x y s} (step : StepRule x y) (p : part x = true)
    (other : mine x = false ∨ hit x s = false ∨ late x s = true) :
    (readSlot y s).bag = (readSlot x s).bag ∧
    (readSlot y s).t = (readSlot x s).t ∧ (readSlot y s).key = (readSlot x s).key ∧
    (readSlot y s).live = (readSlot x s).live ∧ (readSlot y s).closed = 0 := by
  have j : arm x = false ∧ mark x = false := by
    simp [part] at p;rcases p with h|h <;> simp [arm,mark,h]
  have a : alloc x s = false := by simp [alloc,opened,j.1]
  have f : finish x s = false := by simp [finish,advanceMark,j.2]
  have r : record x s = false := by rcases other with h|h|h <;> simp [record,ok,h]
  simp [slot_step step,update,a,f,nextBag,r,no_record,chooseT,chooseK,chooseBag,flag]

def retired (x : Words) (k : Key) :=
  past x k ∧ ∀ s, busy x s = true → (readSlot x s).key ≠ k

theorem retire {x y n xs s} (inv : Inv n xs x) (step : StepRule x y)
    (f : finish x s = true) : retired y (readSlot x s).key := by
  obtain ⟨_,m,b,_⟩ := end_ok f
  have h : x 39 = 4 := by simpa [mark] using m
  refine ⟨advance step _ (inv.slots s b).known,?_⟩
  intro u live
  have a : alloc x u = false := by simp [alloc,opened,arm,h]
  have old := (live_next step a live).1
  have eq : (readSlot y u).key = (readSlot x u).key := by simp [slot_step step,update,a,chooseK]
  rw [eq]
  by_cases same : s = u
  · subst u;rw [(closed_slot step f).1] at live;exact False.elim (Bool.false_ne_true live)
  cases s <;> cases u
  · exact False.elim (same rfl)
  · exact Ne.symm (inv.distinct b old)
  · exact inv.distinct old b
  · exact False.elim (same rfl)

theorem remains {x y k} (step : StepRule x y) (pastKey : retired x k) : retired y k := by
  refine ⟨advance step k pastKey.1,?_⟩
  intro s live
  cases a : alloc x s
  · have neq := pastKey.2 s (live_next step a live).1
    have eq : (readSlot y s).key = (readSlot x s).key := by simp [slot_step step,update,a,chooseK]
    exact eq ▸ neq
  · have fresh := future_new (alloc_open a) pastKey.1
    have eq : (readSlot y s).key = key x := by simp [slot_step step,update,a,chooseK]
    rw [eq]
    exact fun h => Nat.ne_of_lt fresh (congrArg rank h.symm)

namespace Program
variable {m : Program}

theorem closure (n : Names) {b start xs x y s}
    (reset : m.init b start) (path : m.Runs start xs x) (run : m.call x y)
    (closed : (readSlot y s).closed = 1) :
    (readSlot y s).key = (readSlot x s).key ∧
    (readSlot y s).t = (readSlot x s).t ∧
    (readSlot x s).t.us + 250000 ≤ (now x).us ∧
    decision (readSlot y s) =
      project (observation (epoch n x s (now x).us) (packets n xs)) := by
  have step := refines run
  have f := (finishes step).mp closed
  obtain ⟨a,_,busyX,t⟩ := end_ok f
  have z : x 36 = 0 := by simp [ok,lock] at a; exact a.2.1
  have inv := invariant n (initialized reset) (history path) z
  have sound := inv.slots s busyX
  rw [sound.exactTime] at t
  obtain ⟨_,k,d,_,idsEq⟩ := closed_slot step f
  refine ⟨k,d,t,?_⟩
  rw [idsEq,sound.data (now x).us]
  exact summary_exact _ t _

theorem pending (n : Names) {b start xs x y s}
    (reset : m.init b start) (path : m.Runs start xs x) (run : m.call x y)
    (busyX : busy x s = true) (markOK : advanceMark x = true) :
    (readSlot y s).closed ≠ 1 ↔
    observation (epoch n x s (now x).us) (packets n xs) = .pending := by
  have z : x 36 = 0 := by simp [advanceMark,ok,lock] at markOK;exact markOK.1.2.1
  have inv := invariant n (initialized reset) (history path) z
  rw [observation_pending_iff,Ne,mark_closes inv (refines run) busyX markOK,Nat.not_le]
  rfl

theorem no_double (n : Names) {b start xs x y s more q z u}
    (reset : m.init b start) (path : m.Runs start xs x) (run : m.call x y)
    (closed : (readSlot y s).closed = 1) (rest : m.Runs y more q)
    (next : m.call q z) (again : (readSlot z u).closed = 1) :
    (readSlot z u).key ≠ (readSlot y s).key := by
  have f := (finishes (refines run)).mp closed
  have g := (finishes (refines next)).mp again
  have a := (end_ok f).1
  have zero : x 36 = 0 := by simp [ok,lock] at a;exact a.2.1
  have inv := invariant n (initialized reset) (history path) zero
  have stays : ∀ {events q}, m.Runs y events q → retired q (readSlot x s).key := by
    intro events q p
    induction p with
    | nil => exact retire inv (refines run) f
    | push _ r ih => exact remains (refines r) ih
  rw [(closed_slot (refines next) g).2.1,(closed_slot (refines run) f).2.1]
  exact (stays rest).2 u (end_ok g).2.2.1

theorem late_append (n : Names) {b start xs x y s}
    (reset : m.init b start) (path : m.Runs start xs x) (run : m.call x y)
    (closed : (readSlot y s).closed = 1) (more : List Packet) (t : Nat)
    (later : (now x).us ≤ t) (promise : ∀ r ∈ more, (now x).us < r.arrival) :
    decision (readSlot y s) =
      project (observation (epoch n x s t) (packets n xs ++ more)) := by
  obtain ⟨_,_,due,h⟩ := closure n reset path run closed
  exact h.trans (congrArg project (observation_extend (e:=epoch n x s (now x).us)
    (packets n xs) more due later promise)).symm
end Program
end VSIM.Pair
