import vsim.selection.proof.Native
import vsim.selection.proof.Bounds
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem field {y : Words} {l : List W} (h : outputs y = l) (i : Nat) (b : i < 25) :
    y i = l[i]! := by
  rw [← h,outputs]
  simp [getElem!_pos,b]

def chosenFields (y : Words) := (y 0,y 2,y 3,y 4)
def fromLane (x : Words) (i : Nat) :=
  (UInt32.ofNat (i+1),bundle x i,epoch x i,mode x i)

theorem together {x y} (s : StepRule x y) :
    chosenFields y = if chooseA x then fromLane x 0 else
      if chooseB x then fromLane x 1 else (0,0,0,0) := by
  have src : y 0 = flag (chooseA x) ||| flag (chooseB x)*2 := field s 0 (by decide)
  have id : y 2 = chosen x bundle := field s 2 (by decide)
  have gen : y 3 = chosen x epoch := field s 3 (by decide)
  have obs : y 4 = chosen x mode := field s 4 (by decide)
  cases ha : chooseA x
  · cases hb : chooseB x <;> simp [chosenFields,src,id,gen,obs,fromLane,chosen,ha,hb,flag]
  · have hb : chooseB x = false := by simp [chooseB,ha]
    simp [chosenFields,src,id,gen,obs,fromLane,chosen,ha,hb,flag]

theorem selected {x y} (s : StepRule x y) {i} (lane : i < 2)
    (sel : y 0 = UInt32.ofNat (i+1)) :
    usable x i = true ∧ unresolved x = false ∧ chosenFields y = fromLane x i := by
  have h := together s
  have src := congrArg Prod.fst h
  change y 0 = _ at src
  rw [sel] at src
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    split at h <;> rename_i a <;> simp only [a, ite_true, Bool.false_eq_true, ite_false] at src
  · simp only [chooseA,Bool.and_eq_true,Bool.not_eq_true'] at a
    exact ⟨a.1.1,a.1.2,h⟩
  · split at src <;> simp [fromLane] at src
  · simp [fromLane] at src
  · split at h <;> rename_i b
    · simp only [chooseB,Bool.and_eq_true,Bool.not_eq_true'] at b
      exact ⟨b.1.1,b.1.2,h⟩
    · simp [b] at src

theorem qualified {x i} (u : usable x i = true) :
    lock x = false ∧ isolated x i = false ∧ aligned x i = true ∧
    dep x (3*i) = true ∧ dep x (3*i+1) = true ∧ (mode x i = 2 → dep x (3*i+2) = true) ∧
    mode x i < 3 ∧ bundle x i ≠ 0 ∧ narrow x i = true := by
  simp only [usable,trained,receipts,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,and_assoc] at u
  exact ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,
    fun h => u.2.2.2.2.2.1.resolve_left (fun ne => ne h),u.2.2.2.2.2.2⟩

theorem prediction {x i} (rejected : mode x i = 1) :
    bundle x i = x (base i+2) ∧
    (receipts x i = true ↔ dep x (3*i) = true ∧ dep x (3*i+1) = true) := by
  simp [bundle,receipts,rejected]

theorem withhold {x y} (s : StepRule x y)
    (no : unresolved x = true ∨ (usable x 0 = false ∧ usable x 1 = false)) :
    chosenFields y = (0,0,0,0) := by
  rw [together s]
  rcases no with h|⟨a,b⟩
  · simp [chooseA,chooseB,h]
  · simp [chooseA,chooseB,a,b]

theorem conflict {x y} (s : StepRule x y) (both : dual x = true) (bad : agrees x = false) :
    y 20 = 1 ∧ chosenFields y = (0,0,0,0) := by
  have u : unresolved x = true := by cases e : far x <;> simp [unresolved,uncertain,both,bad,e]
  have f : y 20 = flag (unresolved x) := field s 20 (by decide)
  exact ⟨by rw [f,u]; rfl,withhold s (.inl u)⟩

theorem failover {x y} (s : StepRule x y) (clear : unresolved x = false) :
    (usable x 0 = true → usable x 1 = false → chosenFields y = fromLane x 0) ∧
    (usable x 1 = true → usable x 0 = false → chosenFields y = fromLane x 1) := by
  rw [together s]
  constructor
  · intro a b
    have w : waiting x = false := by simp [waiting,comparing,agrees,dual,b]
    simp [chooseA,w,clear,a]
  · intro b a
    simp [chooseB,chooseA,a,b,clear]

theorem isolation {x y} (s : StepRule x y) :
    (basis x = 2 → usable x 1 = true → chosenFields y = fromLane x 1) ∧
    (basis x = 3 → usable x 0 = true → chosenFields y = fromLane x 0) := by
  constructor
  · intro iso b
    have a : usable x 0 = false := by simp [usable,trained,isolated,iso]
    exact (failover s (by simp [unresolved,far,uncertain,dual,a,iso])).2 b a
  · intro iso a
    have b : usable x 1 = false := by simp [usable,trained,isolated,iso]
    exact (failover s (by simp [unresolved,far,uncertain,dual,b,iso])).1 a b

theorem preference {x y} (s : StepRule x y) (ok : agrees x = true) :
    chosenFields y = if waiting x then fromLane x 1 else fromLane x 0 := by
  have h : dual x = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  have u : unresolved x = false := by simp [unresolved,uncertain,exclusive ok,ok]
  rw [together s]
  cases w : waiting x <;> simp [chooseB,chooseA,u,a,b,w]

end VSIM.Selection
