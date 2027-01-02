import rv32.glide.ClampArgs
open P4
namespace GlideRV.Bridge.Glue.Flow.Clamp
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def before (z : State) (n : Bytes) := {z with pc := stop,mem := n}

-- Start from an arbitrary integer register file and floating state at the
-- first LUI. The ten setup instructions feed the JAL and linked quantizer.
theorem complete (σ : Nat → W) (f : Guard.FP) (inst : Installed code)
    (q : QuantCode code) (pc : s.pc = stop) (read : Access p s) :
    ∃ w, Steps p σ code ⟨s,f⟩ ⟨called s,output f (source s)⟩ 10 ∧
      P4.run p σ code (quant.length+2) (called s) = some w ∧
      w.pc = forward.watch.pc-6 ∧ w.mem = s.mem ∧
      regs w 27 = regs s 27 ∧ regs w 2 = regs s 2 ∧ regs w 20 = regs s 20 ∧
      regs w 21 = regs s 27+1144 ∧ Ceiling (source s) (regs w 11) := by
  obtain ⟨w,result⟩ := arrival_image p σ q s s.mem
  exact ⟨w,setup σ f inst pc read,result.executed,result.atWatch,result.stable,
    result.panel,result.sp,result.target,result.watch,result.time⟩

end GlideRV.Bridge.Glue.Flow.Clamp
