import rv32.glide.CommitTimer
open P4
namespace GlideRV.Bridge.Glue.Flow.Commit
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def cost (s : State) (f : Bool) := if cmd s f = 0 then 6 else if cmd s f = 2 then 10 else 8

def pairResult (s : State) (f : Bool) :=
  patch (keep s f) (regs s 27+(record f+2))
    (if cmd s f = 0 then 0xffffffff else load32 (keep s f) (regs s 27+(packet f+140))) 2

def result (s : State) (f : Bool) :=
  if cmd s f = 2 then store32 (pairResult s f) (regs s 27+(record f+4)) (regs s 9)
  else pairResult s f

variable {f : Bool}

theorem run_save (σ : Nat → W) (inst : Installed f code) (pc : s.pc = entry f)
    (map : Access p f (regs s 27)) :
    ∃ t, Steps p σ code s t (cost s f) ∧ Fixed s t ∧ t.pc = stopPC f ∧ t.mem = result s f := by
  obtain ⟨a,steps,keepA,mem,command,whereA⟩ := begin_save σ inst pc map
  have ok : Access p f (regs a 27) := by rw [keepA.pane];exact map
  by_cases z : cmd s f = 0
  · rw [ite_eq_left z] at whereA
    obtain ⟨b,rest,fix,loc,saved⟩ := reset σ inst whereA ok
    rw [cost,ite_eq_left z]
    refine ⟨b,steps.join rest,keepA.join fix,loc,?_⟩
    rw [saved,mem,keepA.pane,result,pairResult,z,ite_eq_left rfl,ite_eq_right (by decide)]
  · rw [ite_eq_right z] at whereA
    obtain ⟨b,rest,fix,saved,loc⟩ := rival σ inst whereA ok
    rw [cost,ite_eq_right z]
    rw [command] at loc
    have both := keepA.join fix
    have pair : b.mem = pairResult s f := by
      rw [saved,pairSaved,runner,mem,keepA.pane,pairResult,ite_eq_right z]
    by_cases timer : cmd s f = 2
    · rw [ite_eq_left timer] at loc
      obtain ⟨c,last,endFix,stop,stamp⟩ := write_time σ inst loc (by rw [both.pane];exact map)
      rw [ite_eq_left timer]
      refine ⟨c,(steps.join rest).join last,both.join endFix,stop,?_⟩
      rw [stamp,pair,both.pane,both.clock,result,ite_eq_left timer]
    · rw [ite_eq_right timer] at loc
      rw [ite_eq_right timer]
      exact ⟨b,steps.join rest,both,loc,by rw [result,ite_eq_right timer,pair]⟩

theorem corresponds (f : Bool) (s : State) (pc : s.pc = (gate f).vote.pc+4) :
    applySave f s = some (stopPC f,result s f) := by
  rw [applySave,ite_eq_left pc,timer_code,Option.map_some,save]
  dsimp only [result,pairResult,keep,winner,cmd]
  by_cases z : load32 s.mem (regs s 27 + (packet f + 132)) = 0 <;>
    simp only [z,↓reduceIte]

theorem refinement (σ : Nat → W) (inst : Installed f code)
    (pc : s.pc = (gate f).vote.pc+4) (map : Access p f (regs s 27)) :
    ∃ t, Steps p σ code s t (cost s f) ∧ Fixed s t ∧ t.pc = stopPC f ∧
      applySave f s = some (t.pc,t.mem) := by
  obtain ⟨t,steps,fix,pos,mem⟩ := run_save σ inst (pc.trans (linked f).2.2.1.symm) map
  exact ⟨t,steps,fix,pos,by rw [mem,pos,corresponds f s pc]⟩

end GlideRV.Bridge.Glue.Flow.Commit
