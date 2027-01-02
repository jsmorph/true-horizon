import rv32.glide.WorkerScoreMachine
import rv32.glide.SpanRegs
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

variable {p : Platform} {code : Code} {m : M}

def score (m : M) := load32 m.cpu.mem (m.cpu.x 2+104)
def along (m : M) := load32 m.cpu.mem (m.cpu.x 2+108)

def fetchedScore (m : M) := WorkerTime.set m 8 (score m) 2

theorem begin (inst : Installed code) (pc : m.cpu.pc = entry)
    (mapped : Span.normal p (m.cpu.x 2+104) 4 = true) :
    Steps p code m (fetchedScore m) 1 := by
  apply fetched (pc:=entry) (w:=0x5426) (op:=.ordinary (.ordinary (.assign 8 (.read 2 104 4))))
    inst pc (by decide +kernel) (by decide +kernel)
  change (if Span.normal p (m.cpu.x 2+104) 4 then _ else none) = _
  rw [mapped]
  rfl

theorem test (inst : Installed code) (pc : m.cpu.pc = 0x40104dc4) :
    Steps p code m (WorkerTime.jump m (if m.cpu.x 8 = 0 then 0x40104e06 else 0x40104dc6)) 1 := by
  apply fetched (pc:=0x40104dc4) (w:=0xc029)
    (op:=.ordinary (.ordinary (.branch .eq 8 0 0x40104e06))) inst pc (by decide +kernel) (by decide +kernel)
  change some (⟨{m.cpu with pc := if m.cpu.x 8 == m.cpu.x 0 then 0x40104e06 else m.cpu.pc+2},m.fp⟩ : M) = _
  rw [show m.cpu.x 0 = 0 by rfl,pc]
  by_cases z : m.cpu.x 8 = 0 <;> simp [z,WorkerTime.jump,beq_iff_eq] <;> decide +kernel

def stage1 (m : M) := WorkerTime.set m 10 0x88ca7000 4
def stage2 (m : M) := WorkerTime.set (stage1 m) 10 0x88ca6c00 4
def stage3 (m : M) := WorkerTime.set (stage2 m) 10 (ScoreABI.low (m.cpu.x 8)) 2
def stage4 (m : M) := WorkerTime.set (stage3 m) 11 (P4.flag (decide (ScoreABI.low (m.cpu.x 8) < m.cpu.x 8))) 4
def stage5 (m : M) := WorkerTime.set (stage4 m) 18 (along m) 2
def stage6 (m : M) := WorkerTime.set (stage5 m) 11 ((stage5 m).cpu.x 11+0xffffffff) 2
def stage7 (m : M) := WorkerTime.set (stage6 m) 1 ((stage6 m).cpu.pc+0x0fafc000) 4
def stage8 (m : M) := WorkerTime.jump (WorkerTime.set (stage7 m) 1 ((stage7 m).cpu.pc+4) 4)
    (((stage7 m).cpu.x 1+0xfffff9e8) &&& 0xfffffffe)
def argStates := stage8

theorem carry_word (x : W) :
    P4.flag (decide (ScoreABI.low x < x))+0xffffffff = ScoreABI.high x := by
  unfold ScoreABI.high P4.flag
  by_cases cmp : ScoreABI.low x < x
  · rw [ite_eq_left cmp,decide_eq_true cmp];decide +kernel
  · rw [ite_eq_right cmp,decide_eq_false cmp];decide +kernel

theorem argumentStep1 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code m (stage1 m) 1 := by
  let a := (stage1 m)
  change Steps p code m a 1
  apply fetched (pc:=0x40104dc6) (w:=0x88ca7537) (op:=.ordinary (.ordinary (.assign 10 (.inc 0 0x88ca7000))))
    inst pc (by decide +kernel) (by decide +kernel)
  exact WorkerTime.loadConstant p m _ _ _ (by decide +kernel)

theorem argumentStep2 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code (stage1 m) (stage2 m) 1 := by
  let a := (stage1 m)
  let b := (stage2 m)
  change Steps p code a b 1
  apply fetched (pc:=0x40104dca) (w:=0xc0050513) (op:=.ordinary (.ordinary (.assign 10 (.inc 10 0xfffffc00))))
    inst (by change m.cpu.pc+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  change some (WorkerTime.set a 10 ((0x88ca7000 : W)+0xfffffc00) 4) = some b
  have constant : (0x88ca7000 : W)+0xfffffc00 = 0x88ca6c00 := by decide +kernel
  rw [constant]
  rfl

theorem argumentStep3 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code (stage2 m) (stage3 m) 1 := by
  let b := (stage2 m)
  let c := (stage3 m)
  change Steps p code b c 1
  apply fetched (pc:=0x40104dce) (w:=0x9522) (op:=.ordinary (.ordinary (.assign 10 (.add 10 8))))
    inst (by change m.cpu.pc+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  change some (WorkerTime.set b 10 ((0x88ca6c00 : W)+m.cpu.x 8) 2) = some c
  have word : (0x88ca6c00 : W)+m.cpu.x 8 = ScoreABI.low (m.cpu.x 8) := UInt32.add_comm _ _
  rw [word]
  rfl

theorem argumentStep4 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code (stage3 m) (stage4 m) 1 := by
  let c := (stage3 m)
  let d := (stage4 m)
  change Steps p code c d 1
  apply fetched (pc:=0x40104dd0) (w:=0x008535b3) (op:=.ordinary (.ordinary (.assign 11 (.sltu 10 8))))
    inst (by change m.cpu.pc+4+4+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  rfl

theorem argumentStep5 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6)
    (mapped : Span.normal p (m.cpu.x 2+108) 4 = true) :
    Steps p code (stage4 m) (stage5 m) 1 := by
  let d := (stage4 m)
  let e := (stage5 m)
  change Steps p code d e 1
  apply fetched (pc:=0x40104dd4) (w:=0x5936) (op:=.ordinary (.ordinary (.assign 18 (.read 2 108 4))))
    inst (by change m.cpu.pc+4+4+2+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  change (if Span.normal p (m.cpu.x 2+108) 4 then _ else none) = _
  rw [mapped]
  rfl

theorem highEffect (p : Platform) (m : M) (x : W)
    (val : m.cpu.x 11 = P4.flag (decide (ScoreABI.low x < x))) :
    effect p m 0x15fd (.ordinary (.ordinary (.assign 11 (.inc 11 0xffffffff)))) =
        some (WorkerTime.set m 11 (ScoreABI.high x) 2) := by
  change some (WorkerTime.set m 11 (m.cpu.x 11+0xffffffff) 2) = _
  rw [val,carry_word]

theorem argumentStep6 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code (stage5 m) (stage6 m) 1 := by
  apply fetched (pc:=0x40104dd6) (w:=0x15fd) (op:=.ordinary (.ordinary (.assign 11 (.inc 11 0xffffffff))))
    inst (by change m.cpu.pc+4+4+2+4+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  rfl

theorem argumentStep7 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code (stage6 m) (stage7 m) 1 := by
  let f := (stage6 m)
  let g := (stage7 m)
  change Steps p code f g 1
  apply fetched (pc:=0x40104dd8) (w:=0x0fafc097) (op:=.auipc 1 0x0fafc000)
    inst (by change m.cpu.pc+4+4+2+4+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  rfl

theorem argumentStep8 (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6) :
    Steps p code (stage7 m) (stage8 m) 1 := by
  let g := (stage7 m)
  let t := (stage8 m)
  change Steps p code g t 1
  apply fetched (pc:=0x40104ddc) (w:=0x9e8080e7) (op:=.jalr 1 1 0xfffff9e8)
    inst (by change m.cpu.pc+4+4+2+4+2+2+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  rfl

theorem args (inst : Installed code) (pc : m.cpu.pc = 0x40104dc6)
    (mapped : Span.normal p (m.cpu.x 2+108) 4 = true) :
    Steps p code m (argStates m) 8 := by
  exact (((((((argumentStep1 inst pc).join (argumentStep2 inst pc)).join (argumentStep3 inst pc)).join
    (argumentStep4 inst pc)).join (argumentStep5 inst pc mapped)).join (argumentStep6 inst pc)).join
    (argumentStep7 inst pc)).join (argumentStep8 inst pc)

structure Args (m t : M) : Prop where
  pc : t.cpu.pc = rom
  link : t.cpu.x 1 = returnPC
  word : t.cpu.x 8 = m.cpu.x 8
  owner : t.cpu.x 9 = m.cpu.x 9
  stack : t.cpu.x 2 = m.cpu.x 2
  base : t.cpu.x 20 = m.cpu.x 20
  range : t.cpu.x 18 = along m
  signedArg : ScoreABI.signedPair (t.cpu.x 10) (t.cpu.x 11) = (m.cpu.x 8).toNat - (2000000000 : Int)
  mem : t.cpu.mem = m.cpu.mem

theorem arg_low (m : M) : (argStates m).cpu.x 10 = ScoreABI.low (m.cpu.x 8) := rfl
theorem arg_high_raw (m : M) : (argStates m).cpu.x 11 = (stage5 m).cpu.x 11+0xffffffff := rfl
theorem readWritten (m : M) (r : R) (v k : W) (nz : r.val ≠ 0) :
    (WorkerTime.set m r v k).cpu.x r = v := by
  change (m.cpu.setX r v).x r = v
  simp only [State.setX,State.x,nz,↓reduceIte,↓reduceDIte]
  rw [Nat.sub_add_cancel (by omega)]
  simp

theorem arg_test (m : M) :
    (stage5 m).cpu.x 11 = P4.flag (decide (ScoreABI.low (m.cpu.x 8) < m.cpu.x 8)) := by
  have keep : (stage5 m).cpu.x 11 = (stage4 m).cpu.x 11 :=
    Span.write (stage4 m).cpu 18 11 (along m) (by decide +kernel)
  have written : (stage4 m).cpu.x 11 = P4.flag (decide (ScoreABI.low (m.cpu.x 8) < m.cpu.x 8)) :=
    readWritten (stage3 m) 11 _ 4 (by decide +kernel)
  exact keep.trans written

theorem arg_high (m : M) : (argStates m).cpu.x 11 = ScoreABI.high (m.cpu.x 8) :=
  (arg_high_raw m).trans ((congrArg (·+0xffffffff) (arg_test m)).trans (carry_word _))

theorem signed_argument (m : M) :
    ScoreABI.signedPair ((argStates m).cpu.x 10) ((argStates m).cpu.x 11) = (m.cpu.x 8).toNat - (2000000000 : Int) :=
  (congrArg (fun w => ScoreABI.signedPair w ((argStates m).cpu.x 11)) (arg_low m)).trans
    ((congrArg (ScoreABI.signedPair (ScoreABI.low (m.cpu.x 8))) (arg_high m)).trans (ScoreABI.subtract_bias _))

theorem arguments (m : M) (pc : m.cpu.pc = 0x40104dc6) : Args m (argStates m) := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  · change ((m.cpu.pc+4+4+2+4+2+2+0x0fafc000+0xfffff9e8) &&& 0xfffffffe) = _
    rw [pc]
    decide +kernel
  · change m.cpu.pc+4+4+2+4+2+2+4+4 = _
    rw [pc]
    decide +kernel
  · exact signed_argument m

end GlideRV.Bridge.Glue.Flow.WorkerScore
