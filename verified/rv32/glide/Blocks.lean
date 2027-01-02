import rv32.glide.Stream
import rv32.glide.FileCore
open P4
namespace GlideRV.Stream
set_option maxHeartbeats 2000000

def follows : W → body → W
  | pc, [] => pc
  | pc, _ :: xs => follows (pc+4) xs

def placed (c : Code) : W → body → Bool
  | _, [] => true
  | pc, i :: xs => caller (i.dst%32) && decide ((c pc).bind decode = some i.instr) &&
      placed c (pc+4) xs

def clean (xs : body) : Bool := xs.all fun i => i.dst%32 != 16 && i.dst%32 != 17
theorem eval_append (a b : body) (r : Regs) :
    evaluate (a++b) r = evaluate b (evaluate a r) := by
  induction a generalizing r <;> simp_all [evaluate]

theorem clean_eval (xs : body) (r : Regs) (h : clean xs = true) :
    evaluate xs r 16 = r 16 ∧ evaluate xs r 17 = r 17 := by
  induction xs generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    simp [clean] at h
    obtain ⟨a,b⟩ := ih (i.write r) (by simpa [clean] using h.2)
    simp only [evaluate,a,b,Op.write]
    have u : 16 ≠ i.dst%32 := Ne.symm h.1.1
    have v : 17 ≠ i.dst%32 := Ne.symm h.1.2
    simp [u,v]

theorem keep {s u t : State} (a : Same s u) (b : Same u t) : Same s t :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,
    fun n h => (a.2.2.2 n h).trans (b.2.2.2 n h)⟩

theorem combine {p σ c n m s u t}
    (h : run p σ c n s = some u) (g : run p σ c m u = some t) :
    run p σ c (n+m) s = some t := by
  induction n generalizing s with
  | zero => simp [run] at h; subst s; simpa using g
  | succ n ih =>
    rw [Nat.succ_add,run]
    rw [run] at h
    cases e : step p σ c s <;> simp [e] at h ⊢
    exact ih h

theorem loadInstr {part full : Code} (ext : Includes part full) {pc i}
    (h : (part pc).bind decode = some i) : (full pc).bind decode = some i := by
  cases e : part pc with
  | none => rw [e] at h; contradiction
  | some w => rw [ext pc w e,← e]; exact h

variable {part full : Code} {p : Platform} {σ : Nat → W}

theorem block (p : Platform) (σ : Nat → W) (ext : Includes part full)
    (s : State) (ops : body) (h : placed part s.pc ops = true) :
    ∃ t, run p σ full ops.length s = some t ∧ t.pc = follows s.pc ops ∧
      Same s t ∧ regs t = evaluate ops (regs s) := by
  induction ops generalizing s with
  | nil => exact ⟨s,rfl,rfl,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl⟩
  | cons i ops ih =>
    simp only [placed,Bool.and_eq_true,decide_eq_true_eq] at h
    have first : step p σ full s = some (applyOp i s) :=
      (one (loadInstr ext h.1.2)).trans (instr_exec i p σ s)
    obtain ⟨t,a,b,c,d⟩ := ih (applyOp i s) h.2
    exact ⟨t,by rw [List.length_cons,run,first];exact a,b,keep (writes s i h.1.1) c,
      by rw [d,regs_apply,evaluate]⟩

def Readable (p : Platform) (a : W) :=
  a % 4 = 0 ∧ p.device a = false ∧ p.mapped a 4 = true
def ArrayAt (p : Platform) (m : W → UInt8) : W → List W → Prop
  | _, [] => True
  | a, x::xs => Readable p a ∧ load32 m a = x ∧ ArrayAt p m (a+4) xs

theorem readOne (p : Platform) (σ : Nat → W) (ext : Includes part full)
    (s : State) (h : (part s.pc).bind decode = some get)
    (ok : Readable p (regs s 17)) :
    ∃ t, run p σ full 1 s = some t ∧ t.pc = s.pc+4 ∧ Same s t ∧
        regs t = input (regs s) (load32 s.mem (regs s 17)) := by
  let v := load32 s.mem (regs s 17)
  let t : State := {s.setX 31 v with pc := s.pc+4}
  have h1 : step p σ full s = some t := by
    rw [one (loadInstr ext h)]
    change (loadWord p σ s (regs s 17 + 0)).map _ = _
    rw [UInt32.add_zero]
    simp only [loadWord,ok.1,ok.2.1,ok.2.2,ne_eq,not_true_eq_false,↓reduceIte]
    rfl
  have hr : regs t = input (regs s) v := by
    funext j
    simp only [regs, t, State.x, State.setX, reg, field, input]
    by_cases hz : j % 32 = 0
    · simp [hz]
    · simp [hz,Nat.sub_add_cancel (show 1 ≤ j%32 by omega)]; rfl
  refine ⟨t,by rw [run,h1];rfl,rfl,⟨rfl,rfl,rfl,?_⟩,hr⟩
  intro n c
  rw [hr,input,ite_eq_right]
  intro bad
  rw [bad] at c
  contradiction

def dest (pc : W) (i : Instr) : W :=
  match i with
  | .bne _ _ a b c d | .beq _ _ a b c d => pc + bOffset a b c d
  | _ => 0

def toPC (s : State) (pc : W) := {s with pc}
theorem pcSame (s : State) (pc : W) : Same s (toPC s pc) :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem branchStep (p : Platform) (σ : Nat → W) (ext : Includes part full)
    (s : State) (back : Bool) (delta : Nat) (target : W)
    (h : (part s.pc).bind decode = some (branch back delta))
    (d : dest s.pc (branch back delta) = target) (align : target%2=0) :
    run p σ full 1 s = some (toPC s (if regs s 16 = 0 then
      (if back then s.pc+4 else target) else (if back then target else s.pc+4))) := by
  rw [run,one (loadInstr ext h)]
  have z : s.x 0 = 0 := rfl
  have r : s.x 16 = regs s 16 := rfl
  cases back <;> simp only [branch, dest, Bool.false_eq_true, ↓reduceIte] at d ⊢ <;>
    simp only [exec, z,r,jump,d,align,↓reduceIte,ne_eq] <;> split <;> simp_all [toPC,run]
end GlideRV.Stream
