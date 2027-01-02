import rv32.glide.FiniteNumbers
open P4
namespace GlideRV.Bridge.Glue.Flow.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

def s1 (m : M) := execute m (.abs 10 10)
def s2 (m : M) := execute (s1 m) (.readFlags 15)
def s3 (m : M) := execute (s2 m) (.lui 14 0x401e1000)
def s4 (m : M) := execute (s3 m) (.flw 15 14 0xfffff8ac)
def s5 (m : M) := execute (s4 m) (.le 10 10 15)
def s6 (m : M) := execute (s5 m) (.writeFlags 15)
def endState (m : M) := execute (s6 m) (.ret 1)

theorem tick1 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) :
    tick p code m = some (s1 m) := by
  apply fetched (loc:=entry) (op:=.abs 10 10) inst
  · exact loc
  · decide +kernel
  · rfl
theorem tick2 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) :
    tick p code (s1 m) = some (s2 m) := by
  apply fetched (loc:=0x4000b20c) (op:=.readFlags 15) inst
  · change m.base.cpu.pc+4 = _
    rw [loc];rfl
  · decide +kernel
  · rfl
theorem tick3 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) :
    tick p code (s2 m) = some (s3 m) := by
  apply fetched (loc:=0x4000b210) (op:=.lui 14 0x401e1000) inst
  · change m.base.cpu.pc+4+4 = _
    rw [loc];rfl
  · decide +kernel
  · rfl
theorem tick4 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) (mapped : Span.normal p limit.pc 4 = true) :
    tick p code (s3 m) = some (s4 m) := by
  apply fetched (loc:=0x4000b214) (op:=.flw 15 14 0xfffff8ac) inst
  · change m.base.cpu.pc+4+4+4 = _
    rw [loc];rfl
  · decide +kernel
  · change Span.normal p (0x401e1000+0xfffff8ac) 4 = true
    rw [show (0x401e1000 : W)+0xfffff8ac = limit.pc by decide +kernel]
    exact mapped
theorem tick5 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) :
    tick p code (s4 m) = some (s5 m) := by
  apply fetched (loc:=0x4000b218) (op:=.le 10 10 15) inst
  · change m.base.cpu.pc+4+4+4+4 = _
    rw [loc];rfl
  · decide +kernel
  · rfl
theorem tick6 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) :
    tick p code (s5 m) = some (s6 m) := by
  apply fetched (loc:=0x4000b21c) (op:=.writeFlags 15) inst
  · change m.base.cpu.pc+4+4+4+4+4 = _
    rw [loc];rfl
  · decide +kernel
  · rfl
theorem tick7 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) :
    tick p code (s6 m) = some (endState m) := by
  apply fetched (loc:=0x4000b220) (op:=.ret 1) inst
  · change m.base.cpu.pc+4+4+4+4+4+4 = _
    rw [loc];rfl
  · decide +kernel
  · rfl
theorem run7 {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : m.base.cpu.pc = entry) (mapped : Span.normal p limit.pc 4 = true) :
    run p code 7 m = some (endState m) := by
  simp only [run,tick1 inst loc,Option.bind,tick2 inst loc,tick3 inst loc,tick4 inst loc mapped,
    tick5 inst loc,tick6 inst loc,tick7 inst loc]

end GlideRV.Bridge.Glue.Flow.Finite
