import rv32.glide.FiniteRun
open P4
namespace GlideRV.Bridge.Glue.Flow.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

theorem load_address : (0x401e1000 : W)+0xfffff8ac = limit.pc := by decide +kernel

structure Result (m t : M) : Prop where
  pc : pc t = m.base.cpu.x 1 &&& 0xfffffffe
  result : t.base.cpu.x 10 = P4.flag (finite (m.base.fp.reg 10))
  abs : t.base.fp.reg 10 = m.base.fp.reg 10 &&& 0x7fffffff
  maximum : t.base.fp.reg 15 = 0x7f7fffff
  stack : t.base.cpu.x 2 = m.base.cpu.x 2
  otherRegs : ∀ r, r ≠ 10 → r ≠ 14 → r ≠ 15 → t.base.cpu.x r = m.base.cpu.x r
  otherFP : ∀ r, r ≠ 10 → r ≠ 15 → t.base.fp.reg r = m.base.fp.reg r
  flags : t.base.fp.invalid = m.base.fp.invalid ∧ t.low = m.low
  memory : t.base.cpu.mem = m.base.cpu.mem
  reads : t.base.cpu.reads = m.base.cpu.reads
  events : t.base.cpu.trace = m.base.cpu.trace

theorem result (m : M) (low : m.low < 16) (bits : load32 m.base.cpu.mem limit.pc = 0x7f7fffff) :
    Result m (endState m) := by
  refine ⟨rfl,?_,rfl,?_,rfl,?_,?_,?_,rfl,rfl,rfl⟩
  · change PacketTail.leWord (m.base.fp.reg 10 &&& 0x7fffffff) (load32 m.base.cpu.mem (0x401e1000+0xfffff8ac)) = _
    rw [load_address,bits,compare]
  · change load32 m.base.cpu.mem (0x401e1000+0xfffff8ac) = _
    rw [load_address,bits]
  · intro r h10 h14 h15
    let x := PacketTail.leWord (m.base.fp.reg 10 &&& 0x7fffffff) (load32 m.base.cpu.mem (0x401e1000+0xfffff8ac))
    change (((m.base.cpu.setX 15 (flags m)).setX 14 0x401e1000).setX 10 x).x r = m.base.cpu.x r
    rw [Span.write _ _ _ _ h10,Span.write _ _ _ _ h14,Span.write _ _ _ _ h15]
  · intro r h10 h15
    change (Clamp.put (Clamp.put m.base.fp 10 (m.base.fp.reg 10 &&& 0x7fffffff)) 15 (load32 m.base.cpu.mem (0x401e1000+0xfffff8ac))).reg r = m.base.fp.reg r
    simp [Clamp.put,h10,h15]
  · constructor
    · exact flags_invalid _ low
    · exact flags_low _ low

theorem complete {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (loc : pc m = entry) (mapped : Span.normal p limit.pc 4 = true)
    (low : m.low < 16) (bits : load32 m.base.cpu.mem limit.pc = 0x7f7fffff) :
    ∃ t, run p code 7 m = some t ∧ Result m t := by
  exact ⟨endState m,run7 inst loc mapped,result m low bits⟩

end GlideRV.Bridge.Glue.Flow.Finite
