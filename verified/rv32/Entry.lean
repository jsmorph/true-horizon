import rv32.Correct
open LeanExe.RV32
namespace Dwell
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

-- The compiler uses x8 and x10–x15 in its argument setup. LeanExe's decoder
-- restricts register fields to x0–x7. For this straight-line prefix only,
-- decode the three RV32I forms with full five-bit register fields. Reuse
-- LeanExe State, sign extension and little-endian stores. Require aligned ordinary RAM.
inductive Setup where
  | lui (dst : Nat) (v : UInt32)
  | addi (dst src : Nat) (v : UInt32)
  | sw (value addr : Nat) (off : UInt32)
  deriving DecidableEq

def decodeSetup (w : UInt32) : Option Setup :=
  let x := w.toNat
  let dst := x / 128 % 32
  let src := x / 32768 % 32
  let arg := x / 1048576 % 32
  let f := (x / 4096) % 8
  if x % 128 = 0x37 then some (.lui dst (UInt32.ofNat (x / 4096 * 4096)))
  else if x % 128 = 0x13 ∧ f = 0 then some (.addi dst src (sext 12 (x / 1048576)))
  else if x % 128 = 0x23 ∧ f = 2 then
    some (.sw arg src (sext 12 (x / 33554432 * 32 + dst)))
  else none

def getR (s : State) (r : Nat) : UInt32 :=
  if h : 0 < r ∧ r ≤ 31 then s.regs ⟨r - 1, by omega⟩ else 0

def Writable (P : Platform) (addr : UInt32) : Prop :=
  addr % 4 = 0 ∧ P.device addr = false ∧ P.mapped addr 4 = true

instance (P : Platform) (addr : UInt32) : Decidable (Writable P addr) := by
  unfold Writable
  infer_instance

abbrev Registers := Nat → UInt32

def setR (regs : Registers) (r : Nat) (v : UInt32) : Registers :=
  fun j => if r ≠ 0 ∧ j = r then v else regs j

-- There are no jumps. Accumulate the instruction count once at exit.
def setupRun (P : Platform) : List Setup → Registers → Mem → Option (Registers × Mem)
  | [], r, m => some (r, m)
  | .lui dst v :: ops, r, m => setupRun P ops (setR r dst v) m
  | .addi dst src v :: ops, r, m => setupRun P ops (setR r dst (r src + v)) m
  | .sw val addr off :: ops, r, m =>
    if Writable P (r addr + off) then
      setupRun P ops r (store32 m (r addr + off) (r val))
    else none

def resume (s : State) (n : Nat) (result : Option (Registers × Mem)) : Option State :=
  result.map fun (regs, mem) =>
    {s with regs := fun j => regs (j.val+1), mem, pc := s.pc + UInt32.ofNat (4 * n)}

def prepare (P : Platform) (s : State) (ops : Option (List Setup)) :=
  ops.bind fun xs => resume s xs.length (setupRun P xs (getR s) s.mem)

def setupFrom (prefixWords : List UInt32) (P : Platform) (s : State) : Option State :=
  prepare P s (prefixWords.mapM decodeSetup)

def high : UInt32 := UInt32.ofNat ((B.toNat + 2048) / 4096 * 4096)
def low : UInt32 := B - high
def instructions (upper lower : UInt32) : List Setup := [
  .addi 2 2 (-16), .lui 5 upper, .sw 8 2 8, .addi 14 5 lower, .sw 1 2 12,
  .addi 15 11 0, .addi 11 12 0, .addi 8 10 0, .addi 12 13 0,
  .sw 11 14 0, .sw 15 14 4, .sw 13 14 8, .addi 5 5 lower]

theorem setup_bytes : prologue.mapM decodeSetup = some (instructions high low) := by decide +kernel

def sp (s : State) := getR s 2 + (-16)
def spill (s : State) : Mem :=
  store32 (store32 s.mem (sp s + 8) (getR s 8)) (sp s + 12) (getR s 1)
def passed (s : State) : Mem :=
  put (put (put (spill s) 0 (getR s 12)) 4 (getR s 11)) 8 (getR s 13)

structure Call (P : Platform) (s : State) : Prop where
  pc : s.pc = functionPC
  raw : (getR s 12).toNat ≤ 65535
  fallback : (getR s 13).toNat ≤ 2
  age : (read s.mem 20).toNat < 5000
  state : ∀ addr, Slot B addr → P.device addr = false ∧ P.mapped addr 4 = true
  stack : 16 ≤ (getR s 2).toNat ∧
    ((getR s 2).toNat ≤ B.toNat ∨ B.toNat + 8216 ≤ (getR s 2).toNat - 16)
  saveFP : Writable P (sp s + 8)
  saveRA : Writable P (sp s + 12)

theorem init_run {P : Platform} {s : State} (h : Call P s) (high low : UInt32) (hl : high + low = B) :
    ∃ regs, setupRun P (instructions high low) (getR s) s.mem = some (regs, passed s) ∧ regs 5 = B := by
  have w0 : Writable P B := ⟨by decide +kernel, h.state _ (by unfold Slot; decide +kernel)⟩
  have w4 : Writable P (B + 4) := ⟨by decide +kernel, h.state _ (by unfold Slot; decide +kernel)⟩
  have w8 : Writable P (B + 8) := ⟨by decide +kernel, h.state _ (by unfold Slot; decide +kernel)⟩
  have fp := h.saveFP
  have ra := h.saveRA
  unfold sp at fp ra
  simp [instructions, setupRun, setR, hl, w0, w4, w8, fp, ra, passed, put, spill, sp]

theorem setup_eq (P : Platform) (s : State) :
    prepare P s (prologue.mapM decodeSetup) = prepare P s (some (instructions high low)) :=
  congrArg (a₁ := prologue.mapM decodeSetup) (a₂ := some (instructions high low)) (prepare P s) setup_bytes

theorem finish {P : Platform} {s : State} (h : Call P s) (ops : List Setup)
    (len : ops.length = 13) (r : Registers)
    (run : setupRun P ops (getR s) s.mem = some (r, passed s)) (base : r 5 = B) :
    ∃ u, prepare P s (some ops) = some u ∧ u.pc = entry ∧ u.x 5 = B ∧ u.mem = passed s ∧
      u.trace = s.trace ∧ u.reads = s.reads := by
  unfold prepare
  rw [Option.bind_some, run, len]
  unfold resume
  rw [Option.map_some]
  refine ⟨_, rfl, ?_, base, rfl, rfl, rfl⟩
  change s.pc + UInt32.ofNat (4*13) = entry
  rw [h.pc]
  decide +kernel

theorem entered {P : Platform} {s : State} (h : Call P s) :
    ∃ u, prepare P s (prologue.mapM decodeSetup) = some u ∧ u.pc = entry ∧ u.x 5 = B ∧ u.mem = passed s ∧
      u.trace = s.trace ∧ u.reads = s.reads := by
  obtain ⟨r, run, base⟩ := init_run h high low (by decide +kernel)
  rw [setup_eq]
  exact finish h _ rfl r run base

end Dwell
