import rv32.glide.SpareReturnMachine
import rv32.glide.WorkerPathCall
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

structure Mapped (p : Platform) (m : M) : Prop where
  stack : ∀ k : W, k ∈ ([156,152,140,124,120,116,148] : List W) →
    Span.normal p (m.cpu.x 2+k) 4 = true
  feet : Span.normal p (m.cpu.x 9) 4 = true
  along : Span.normal p (m.cpu.x 9+4) 4 = true
  ground : Span.normal p (m.cpu.x 9+8) 1 = true

theorem ready (p : Platform) (m : M) (pc : m.cpu.pc = entry) (ok : Mapped p m) :
    Ready p m schedule := by
  refine ⟨pc,ok.stack 156 (by decide),?_⟩
  refine ⟨?_,ok.stack 152 (by decide),?_⟩
  · change m.cpu.pc+2 = 0x40104bd0
    rw [pc] <;> decide +kernel
  refine ⟨?_,(by change Span.normal p (m.cpu.x 9+0) 4 = true;rw [UInt32.add_zero];exact ok.feet),?_⟩
  · change m.cpu.pc+2+2 = 0x40104bd2
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.along,?_⟩
  · change m.cpu.pc+2+2+2 = 0x40104bd4
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.ground,?_⟩
  · change m.cpu.pc+2+2+2+2 = 0x40104bd6
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.stack 140 (by decide),?_⟩
  · change m.cpu.pc+2+2+2+2+4 = 0x40104bda
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.stack 124 (by decide),?_⟩
  · change m.cpu.pc+2+2+2+2+4+2 = 0x40104bdc
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.stack 120 (by decide),?_⟩
  · change m.cpu.pc+2+2+2+2+4+2+2 = 0x40104bde
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.stack 116 (by decide),?_⟩
  · change m.cpu.pc+2+2+2+2+4+2+2+2 = 0x40104be0
    rw [pc] <;> decide +kernel
  refine ⟨?_,rfl,?_⟩
  · change m.cpu.pc+2+2+2+2+4+2+2+2+2 = 0x40104be2
    rw [pc] <;> decide +kernel
  refine ⟨?_,ok.stack 148 (by decide),?_⟩
  · change m.cpu.pc+2+2+2+2+4+2+2+2+2+2 = 0x40104be4
    rw [pc] <;> decide +kernel
  refine ⟨?_,rfl,?_⟩
  · change m.cpu.pc+2+2+2+2+4+2+2+2+2+2+2 = 0x40104be6
    rw [pc] <;> decide +kernel
  refine ⟨?_,rfl,?_⟩
  · change m.cpu.pc+2+2+2+2+4+2+2+2+2+2+2+2 = 0x40104be8
    rw [pc] <;> decide +kernel
  trivial

end GlideRV.Bridge.Glue.Flow.SpareReturn
