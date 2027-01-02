import rv32.glide.WorkerTimeProof
import rv32.glide.FP32Bounds
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerTime
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {p : Platform} {code : Code} {m : M}

def ground (m : M) := load32 m.cpu.mem (m.cpu.x 2+72)

theorem prepared_pc (m : M) (pc : m.cpu.pc = entry) : (initial m).cpu.pc = 0x40104ffe := by
  change m.cpu.pc+2+4+4+4+4+4+4+4 = _
  rw [pc]
  decide +kernel

theorem test_register (m : M) :
    (test m 15 14 15).cpu.x 15 = (if Guard.lt32 (m.fp.reg 14) (m.fp.reg 15) then 1 else 0) := by
  generalize e : (if Guard.lt32 (m.fp.reg 14) (m.fp.reg 15) then (1:W) else 0) = v
  change (next m.cpu 15 (if Guard.lt32 (m.fp.reg 14) (m.fp.reg 15) then 1 else 0)).x 15 = _
  rw [e]
  rfl

def beforeTest (m : M) :=
  let a := set m 15 (load32 m.cpu.mem (m.cpu.x 2+72)) 2
  let b := set a 14 0x401e1000 4
  let c := flw b 13 0x41200000
  let d := cvt c 15 15
  let e := set d 15 0x401e1000 4
  let f := flw e 14 0x3f800000
  div f 15 15 13

theorem testOperands (m : M) :
    (beforeTest m).fp.reg 14 = 0x3f800000 ∧ (beforeTest m).fp.reg 15 = speedValue (ground m) := by
  constructor
  · simp only [beforeTest,div,arithmetic,Clamp.put,flw,Fin.reduceEq,↓reduceIte]
  · simp only [beforeTest,div,arithmetic,Clamp.put,flw,cvt,set,State.x,State.setX,
      speedValue,ground,Fin.reduceEq,Fin.isValue,↓reduceIte]
    try rfl

theorem prepared_test (m : M) :
    (initial m).cpu.x 15 = (if Guard.lt32 0x3f800000 (speedValue (ground m)) then 1 else 0) := by
  change (test (beforeTest m) 15 14 15).cpu.x 15 = _
  rw [test_register,(testOperands m).1,(testOperands m).2]

theorem prepared_speed (m : M) : (initial m).fp.reg 15 = speedValue (ground m) := by
  change (beforeTest m).fp.reg 15 = _
  exact (testOperands m).2

theorem prepared_distance (m : M) : (initial m).fp.reg 8 = m.fp.reg 8 := rfl

theorem prepared_stack (m : M) : (initial m).cpu.x 2 = m.cpu.x 2 := rfl

theorem prepared_field (m : M) : (initial m).cpu.x 8 = m.cpu.x 8 := rfl

theorem prepared_mem (m : M) : (initial m).cpu.mem = m.cpu.mem := rfl

theorem prepared (m : M) (pc : m.cpu.pc = entry) :
    let q := initial m
    q.cpu.pc = 0x40104ffe ∧ q.cpu.x 15 = (if Guard.lt32 0x3f800000 (speedValue (ground m)) then 1 else 0) ∧
    q.fp.reg 15 = speedValue (ground m) ∧ q.fp.reg 8 = m.fp.reg 8 ∧
    q.cpu.x 2 = m.cpu.x 2 ∧ q.cpu.x 8 = m.cpu.x 8 ∧ q.cpu.mem = m.cpu.mem :=
  ⟨prepared_pc m pc,prepared_test m,prepared_speed m,prepared_distance m,prepared_stack m,prepared_field m,prepared_mem m⟩

theorem branch (inst : Installed code) (pc : m.cpu.pc = 0x40104ffe) :
    Steps p code m (jump m (if m.cpu.x 15 = 0 then 0x4010504e else 0x40105000)) 1 := by
  apply fetched (pc:=0x40104ffe) (w:=0xcba1)
    (op:=.ordinary (.branch .eq 15 0 0x4010504e)) inst pc (by decide +kernel) (by decide +kernel)
  change some (jump m (if (m.cpu.x 15 == 0) then 0x4010504e else m.cpu.pc+2)) = _
  rw [pc,show (0x40104ffe : W)+2 = 0x40105000 by decide +kernel]
  simp only [beq_iff_eq]

def finiteTail (m : M) :=
  let a := div m 15 8 15
  let b := set a 15 0x401e1000 4
  let c := flw b 14 0x45610000
  mul c 15 15 14

theorem finite_run (inst : Installed code) (pc : m.cpu.pc = 0x40105000)
    (map : Span.normal p hour.pc 4 = true) (val : load32 m.cpu.mem hour.pc = 0x45610000) :
    Steps p code m (finiteTail m) 4 := by
  let a := div m 15 8 15
  let b := set a 15 0x401e1000 4
  let c := flw b 14 0x45610000
  have h1 : Steps p code m a 1 := by
    apply fetched (pc:=0x40105000) (w:=0x18f477d3) (op:=.divide 15 8 15) inst pc
      (by decide +kernel) (by decide +kernel)
    rfl
  have h2 : Steps p code a b 1 := by
    apply fetched (pc:=0x40105004) (w:=0x401e17b7) (op:=.ordinary (.assign 15 (.inc 0 0x401e1000))) inst
      (by change m.cpu.pc+4 = _;rw [pc];decide +kernel) (by decide +kernel) (by decide +kernel)
    exact loadConstant p a 0x401e17b7 15 0x401e1000 (by decide +kernel)
  have h3 : Steps p code b c 1 := by
    apply fetched (pc:=0x40105008) (w:=0xcd47a707) (op:=.ordinary (.flw 14 15 0xfffffcd4)) inst
      (by change m.cpu.pc+4+4 = _;rw [pc];decide +kernel) (by decide +kernel) (by decide +kernel)
    exact loadFloat p b 0xcd47a707 14 15 0xfffffcd4 0x45610000 hour.pc
      (by change (0x401e1000 : W)+0xfffffcd4 = hour.pc;decide +kernel) (by decide +kernel) map val
  have h4 : Steps p code c (mul c 15 15 14) 1 := by
    apply fetched (pc:=0x4010500c) (w:=0x10e7f7d3) (op:=.multiply 15 15 14) inst
      (by change m.cpu.pc+4+4+4 = _;rw [pc];decide +kernel)
      (by decide +kernel) (by decide +kernel)
    rfl
  exact ((h1.join h2).join h3).join h4

def infiniteTail (m : M) :=
  let a := set m 15 0x401e1000 4
  let b := flw a 15 0x7f800000
  jump b merge

theorem infinite_run (inst : Installed code) (pc : m.cpu.pc = 0x4010504e)
    (map : Span.normal p infinity.pc 4 = true) (val : load32 m.cpu.mem infinity.pc = 0x7f800000) :
    Steps p code m (infiniteTail m) 3 := by
  let a := set m 15 0x401e1000 4
  let b := flw a 15 0x7f800000
  have h1 : Steps p code m a 1 := by
    apply fetched (pc:=0x4010504e) (w:=0x401e17b7) (op:=.ordinary (.assign 15 (.inc 0 0x401e1000))) inst pc
      (by decide +kernel) (by decide +kernel)
    exact loadConstant p m 0x401e17b7 15 0x401e1000 (by decide +kernel)
  have h2 : Steps p code a b 1 := by
    apply fetched (pc:=0x40105052) (w:=0x9287a787) (op:=.ordinary (.flw 15 15 0xfffff928)) inst
      (by change m.cpu.pc+4 = _;rw [pc];decide +kernel) (by decide +kernel) (by decide +kernel)
    exact loadFloat p a 0x9287a787 15 15 0xfffff928 0x7f800000 infinity.pc
      (by change (0x401e1000 : W)+0xfffff928 = infinity.pc;decide +kernel) (by decide +kernel) map val
  have h3 : Steps p code b (jump b merge) 1 := by
    apply fetched (pc:=0x40105056) (w:=0xbf6d) (op:=.ordinary (.jump merge)) inst
      (by change m.cpu.pc+4+4 = _;rw [pc];decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl
  exact (h1.join h2).join h3

def stored (m : M) :=
  let a := set m 1 (load32 m.cpu.mem (m.cpu.x 2+204)) 2
  write a 15 8 28

theorem store_run (inst : Installed code) (pc : m.cpu.pc = merge)
    (read : Span.normal p (m.cpu.x 2+204) 4 = true)
    (writeable : Span.normal p (m.cpu.x 8+28) 4 = true) :
    Steps p code m (stored m) 2 := by
  let a := set m 1 (load32 m.cpu.mem (m.cpu.x 2+204)) 2
  have h1 : Steps p code m a 1 := by
    apply fetched (pc:=merge) (w:=0x40be) (op:=.ordinary (.assign 1 (.read 2 204 4))) inst pc
      (by decide +kernel) (by decide +kernel)
    change (if Span.normal p (m.cpu.x 2+204) 4 then _ else none) = _
    rw [read]
    rfl
  have h2 : Steps p code a (write a 15 8 28) 1 := by
    apply fetched (pc:=0x40105012) (w:=0xec5c) (op:=.fsw 15 8 28) inst
      (by change m.cpu.pc+2 = _;rw [pc];decide +kernel) (by decide +kernel) (by decide +kernel)
    change (if Span.normal p (m.cpu.x 8+28) 4 then _ else none) = _
    rw [writeable]
    rfl
  exact h1.join h2

theorem speed_gate (g : W) :
    Guard.lt32 0x3f800000 (speedValue g) = decide (10 < g.toNat) := by
  obtain ⟨limit,sign,condition⟩ := FP32.ground_speed g.toNat (by have := UInt32.toNat_lt g;omega)
  change FP32.key (speedValue g) ≤ 0x4f800000 at limit
  change FP32.negative (speedValue g) = false at sign
  change (0x3f800000 < FP32.key (speedValue g) ↔ 10 < g.toNat) at condition
  have pos : speedValue g < 0x80000000 := by
    rw [FP32.negative,decide_eq_false_iff_not] at sign
    rw [UInt32.le_iff_toNat_le] at sign
    rw [UInt32.lt_iff_toNat_lt]
    omega
  have nonNan : Guard.nan (speedValue g) = false := by
    simp only [Guard.nan,Guard.mag,FP32.key] at limit ⊢
    exact decide_eq_false (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [Guard.lt32,show Guard.nan 0x3f800000 = false by decide +kernel,nonNan]
  simp only [Bool.not_false,Bool.true_and,decide_eq_true_eq,Guard.ordered,pos,↓reduceIte,
    show (0x3f800000 : W) < 0x80000000 by decide +kernel,Guard.mag,FP32.key,UInt32.reduceToNat] at *
  omega

end GlideRV.Bridge.Glue.Flow.WorkerTime
