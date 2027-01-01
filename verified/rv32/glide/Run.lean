import rv32.glide.Machine
import Std
open P4
namespace GlideRV

set_option maxHeartbeats 2000000
abbrev W := UInt32
abbrev Regs := Nat → W
abbrev Code := W → Option W
def reg (x : Nat) := field 32 x
def bit (x y : W) := if x < y then (1 : W) else 0
def quotient (x y : W) := if y = 0 then (0xffffffff : W) else x / y
def remainder (x y : W) := if y = 0 then x else x % y

-- Only register operations in the leaf bodies. All operands are physical
-- register numbers, with immediates kept in their encoded unsigned fields.
inductive Kind where
  | add | sub | mul | div | rem | lt | shl | addi | lui

structure Op where
  kind : Kind
  dst : Nat
  l : Nat
  r : Nat

def Op.instr (i : Op) : Instr :=
  let d := reg i.dst
  let a := reg i.l
  let b := reg i.r
  match i.kind with
  | .add => .add d a b
  | .sub => .sub d a b
  | .mul => .mul d a b
  | .div => .divu d a b
  | .rem => .remu d a b
  | .lt => .sltu d a b
  | .shl => .sll d a b
  | .addi => .addi d a (field 4096 i.r)
  | .lui => .lui d (field 1048576 i.l)

def Op.result (i : Op) (x : Regs) : W :=
  let a := x (i.l % 32)
  let b := x (i.r % 32)
  match i.kind with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => quotient a b
  | .rem => remainder a b
  | .lt => bit a b
  | .shl => a <<< (b % 32)
  | .addi => a + sext 12 (i.r % 4096)
  | .lui => UInt32.ofNat (i.l % 1048576 * 4096)

def Op.write (i : Op) (x : Regs) : Regs :=
  fun j => if j % 32 = i.dst % 32 ∧ i.dst % 32 ≠ 0 then i.result x else x j

def evaluate : List Op → Regs → Regs
  | [], x => x
  | i :: ops, x => evaluate ops (i.write x)

def regs (s : State) : Regs := fun j => s.x (reg j)

def applyOp (i : Op) (s : State) : State :=
  { s.setX (reg i.dst) (i.result (regs s)) with pc := s.pc + 4 }

theorem instr_exec (i : Op) (p : Platform) (σ : Nat → W) (s : State) :
    exec p σ i.instr s = some (applyOp i s) := by
  have rd (n : Nat) : regs s (n%32) = s.x (reg n) := by
    unfold regs reg field
    simp
  cases i with
  | mk k d a b =>
    cases k <;> simp only [Op.instr, exec, applyOp, Op.result, rd, quotient, remainder, flag,
      decide_eq_true_eq, bit] <;> rfl

theorem regs_apply (i : Op) (s : State) : regs (applyOp i s) = i.write (regs s) := by
  funext j
  simp only [regs, Op.write, applyOp, State.x, State.setX, reg, field]
  by_cases dj : j % 32 = 0
  · by_cases di : i.dst % 32 = 0 <;> simp [di, dj] <;> grind
  by_cases di : i.dst % 32 = 0
  · simp [di, dj]
  simp only [dj, di, ↓reduceDIte, ↓reduceIte, Nat.sub_add_cancel (show 1 ≤ j % 32 by omega)]
  simp [di]

def caller (j : Nat) : Bool :=
  (5 ≤ j && j ≤ 7) || (10 ≤ j && j ≤ 17) || (28 ≤ j && j ≤ 31)

deriving instance DecidableEq for Instr

def ret : Instr := .jalr 0 1 0

-- Check every fetched instruction, including the final return. The PC used
-- for each lookup is the PC advanced by the machine.
def installed (code : Code) : W → List Op → Bool
  | pc, [] => decide ((code pc).bind decode = some ret)
  | pc, i :: ops => caller (i.dst%32) && decide ((code pc).bind decode = some i.instr) &&
      installed code (pc+4) ops

theorem one {p : Platform} {σ : Nat → W} {s : State} {code : Code} {i : Instr}
    (h : (code s.pc).bind decode = some i) : step p σ code s = exec p σ i s := by
  change ((code s.pc).bind fun w => (decode w).bind (fun j => exec p σ j s)) = _
  rw [← Option.bind_assoc, h]
  rfl

def Same (s t : State) : Prop :=
  s.mem = t.mem ∧ s.trace = t.trace ∧ s.reads = t.reads ∧
  ∀ n, caller (n%32) = false → regs s n = regs t n

theorem writes (s : State) (i : Op) (ok : caller (i.dst%32) = true) :
    Same s (applyOp i s) := by
  have parts : s.mem = (applyOp i s).mem ∧ s.trace = (applyOp i s).trace ∧
      s.reads = (applyOp i s).reads := by
    simp only [applyOp, State.setX]
    split <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨parts.1, parts.2.1, parts.2.2, ?_⟩
  intro n h
  rw [regs_apply, Op.write, ite_eq_right]
  intro bad
  rw [bad.1, ok] at h
  contradiction

def Address (s : State) : Prop :=
  s.x 1 &&& 0xfffffffe = s.x 1 ∧ s.x 1 % 2 = 0

theorem runs (p : Platform) (σ : Nat → W) (code : Code) (ops : List Op) (s : State)
    (found : installed code s.pc ops = true) (aligned : Address s) :
    ∃ t, run p σ code (ops.length+1) s = some t ∧ t.pc = s.x 1 ∧
         Same s t ∧ regs t = evaluate ops (regs s) := by
  induction ops generalizing s with
  | nil =>
    simp only [installed, decide_eq_true_eq] at found
    have endStep : step p σ code s = some {s with pc := s.x 1} := by
      rw [one found]
      simp only [ret, exec, jump, show sext 12 (0 : Fin 4096).val = 0 from rfl,
        UInt32.add_zero, aligned.1, aligned.2, ↓reduceIte]
      rfl
    exact ⟨{s with pc := s.x 1}, by rw [List.length_nil, run, endStep]; rfl, rfl,
      ⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl⟩
  | cons i ops ih =>
    simp only [installed, Bool.and_eq_true, decide_eq_true_eq] at found
    have step1 : step p σ code s = some (applyOp i s) := (one found.1.2).trans (instr_exec i p σ s)
    have keep := writes s i found.1.1
    have ra : s.x 1 = (applyOp i s).x 1 := keep.2.2.2 1 (by decide)
    obtain ⟨t, ran, pc, same, hr⟩ := ih (applyOp i s) found.2 (by unfold Address; rw [← ra]; exact aligned)
    refine ⟨t, ?_, pc.trans ra.symm, ⟨keep.1.trans same.1, keep.2.1.trans same.2.1,
      keep.2.2.1.trans same.2.2.1, fun n h => (keep.2.2.2 n h).trans (same.2.2.2 n h)⟩, ?_⟩
    · rw [List.length_cons, run, step1]; exact ran
    · rw [hr, regs_apply, evaluate]
end GlideRV
