import rv32.glide.WorkerTimeResult
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerTime
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

variable {p : Platform} {code : Code} {m : M}

-- The state passed to the epilogue includes the loaded return link
-- and exact new memory. No result word is asserted as a precondition.
structure Done (m t : M) : Prop where
  pc : t.cpu.pc = exit
  stack : t.cpu.x 2 = m.cpu.x 2
  field : t.cpu.x 8 = m.cpu.x 8
  link : t.cpu.x 1 = load32 m.cpu.mem (m.cpu.x 2+204)
  memory : t.cpu.mem = store32 m.cpu.mem (m.cpu.x 8+28) (seconds (m.fp.reg 8) (ground m))
  value : t.fp.reg 15 = seconds (m.fp.reg 8) (ground m)

theorem finite_values (m : M) (p : m.cpu.pc = 0x40105000) :
    let t := finiteTail m
    t.cpu.pc = merge ∧ t.cpu.x 2 = m.cpu.x 2 ∧ t.cpu.x 8 = m.cpu.x 8 ∧
    t.cpu.mem = m.cpu.mem ∧ t.fp.reg 15 = FP32.product (FP32.quotient (m.fp.reg 8) (m.fp.reg 15)) 0x45610000 := by
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · change m.cpu.pc+4+4+4+4 = _
    rw [p]
    decide +kernel
  · simp only [finiteTail,mul,div,flw,set,arithmetic,Clamp.put,Fin.reduceEq,↓reduceIte]

theorem infinite_values (m : M) :
    let t := infiniteTail m
    t.cpu.pc = merge ∧ t.cpu.x 2 = m.cpu.x 2 ∧ t.cpu.x 8 = m.cpu.x 8 ∧
    t.cpu.mem = m.cpu.mem ∧ t.fp.reg 15 = 0x7f800000 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem completed (m q : M) (position : q.cpu.pc = merge)
    (stack : q.cpu.x 2 = m.cpu.x 2) (field : q.cpu.x 8 = m.cpu.x 8)
    (memory : q.cpu.mem = m.cpu.mem) (value : q.fp.reg 15 = seconds (m.fp.reg 8) (ground m)) :
    Done m (stored q) := by
  refine ⟨?_,stack,field,?_,?_,value⟩
  · change q.cpu.pc+2+2 = _
    rw [position]
    decide +kernel
  · change load32 q.cpu.mem (q.cpu.x 2+204) = _
    rw [memory,stack]
  · change store32 q.cpu.mem (q.cpu.x 8+28) (q.fp.reg 15) = _
    rw [memory,field,value]

theorem complete (inst : Installed code) (pc : m.cpu.pc = entry) (ok : Access p m.cpu) :
    ∃ t n, Steps p code m t n ∧
      n = (if 10 < (ground m).toNat then 15 else 14) ∧ Done m t := by
  let q := initial m
  have begin : Steps p code m q 8 := first inst pc ok
  have prep := prepared m pc
  change q.cpu.pc = _ ∧ _ at prep
  obtain ⟨position,condition,speed,distance,stack,field,mem⟩ := prep
  change q.cpu.x 15 = _ at condition
  change q.fp.reg 15 = _ at speed
  change q.fp.reg 8 = _ at distance
  change q.cpu.x 2 = _ at stack
  change q.cpu.x 8 = _ at field
  change q.cpu.mem = _ at mem
  have test := branch (p:=p) (m:=q) inst position
  by_cases enough : 10 < (ground m).toNat
  · have good : Guard.lt32 0x3f800000 (speedValue (ground m)) = true := by rw [speed_gate];exact decide_eq_true enough
    rw [good] at condition
    have ne : q.cpu.x 15 ≠ 0 := by rw [condition];decide +kernel
    rw [ite_eq_right ne] at test
    let a := jump q 0x40105000
    let b := finiteTail a
    have mid : Steps p code a b 4 :=
      finite_run inst rfl ok.hour (by change load32 q.cpu.mem hour.pc = _;rw [mem];exact ok.hourBits)
    obtain ⟨pos,sp,ptr,mm,value⟩ := finite_values a rfl
    have liveSp : b.cpu.x 2 = m.cpu.x 2 := sp.trans stack
    have liveField : b.cpu.x 8 = m.cpu.x 8 := ptr.trans field
    have liveMem : b.cpu.mem = m.cpu.mem := mm.trans mem
    have answer : b.fp.reg 15 = seconds (m.fp.reg 8) (ground m) := by
      rw [value]
      change FP32.product (FP32.quotient (q.fp.reg 8) (q.fp.reg 15)) 0x45610000 = _
      rw [distance,speed,seconds,good]
      simp only [↓reduceIte]
    have final : Steps p code b (stored b) 2 := store_run inst pos
      (by rw [liveSp];exact ok.link) (by rw [liveField];exact ok.result)
    exact ⟨stored b,15,((begin.join test).join mid).join final,
      by rw [ite_eq_left enough],completed m b pos liveSp liveField liveMem answer⟩
  · have bad : Guard.lt32 0x3f800000 (speedValue (ground m)) = false := by rw [speed_gate];exact decide_eq_false enough
    rw [bad] at condition
    have zero : q.cpu.x 15 = 0 := condition
    rw [ite_eq_left zero] at test
    let a := jump q 0x4010504e
    let b := infiniteTail a
    have mid : Steps p code a b 3 :=
      infinite_run inst rfl ok.infinity (by change load32 q.cpu.mem infinity.pc = _;rw [mem];exact ok.infinityBits)
    obtain ⟨pos,sp,ptr,mm,value⟩ := infinite_values a
    have liveSp : b.cpu.x 2 = m.cpu.x 2 := sp.trans stack
    have liveField : b.cpu.x 8 = m.cpu.x 8 := ptr.trans field
    have liveMem : b.cpu.mem = m.cpu.mem := mm.trans mem
    have answer : b.fp.reg 15 = seconds (m.fp.reg 8) (ground m) := by rw [value,seconds,bad];rfl
    have final : Steps p code b (stored b) 2 := store_run inst pos
      (by rw [liveSp];exact ok.link) (by rw [liveField];exact ok.result)
    exact ⟨stored b,14,((begin.join test).join mid).join final,
      by rw [ite_eq_right enough],completed m b pos liveSp liveField liveMem answer⟩

end GlideRV.Bridge.Glue.Flow.WorkerTime
