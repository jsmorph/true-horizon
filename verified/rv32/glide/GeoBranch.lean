import rv32.glide.GeoAxis
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def flagged (s : State) :=
  {(next s 15 (view s 896).toUInt32) with pc := if (view s 896) = 0 then searchBlock.pc else front false}

theorem presence (σ : Nat → W) (lib : ROM) (loaded : Loaded code)
    (pc : s.pc = absentFork.pc) (h : Map p s) : Steps p σ code lib s (flagged s) 2 := by
  let a := next s 15 (view s 896).toUInt32
  have one : Steps p σ code lib s a 1 := by
    apply atPC (i:=.lbu 15 18 896) loaded pc (by decide +kernel)
    have valid : p.normal (s.x 18+896) = true := h.valid
    have ram : p.device (s.x 18+896) = false := h.ram
    simp only [executeI,valid,ram,Bool.not_false,Bool.and_self,↓reduceIte];rfl
  have two : Steps p σ code lib a (flagged s) 1 := by
    apply atPC (i:=.full (.beq 15 0 0 22 3 0)) (a:=0x40104068) loaded
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel)
    have cond : (a.x 15 = a.x 0) ↔ view s 896 = 0 := by
      change (view s 896).toUInt32 = 0 ↔ _
      rw [←UInt32.toNat_inj,←UInt8.toNat_inj,UInt8.toNat_toUInt32];rfl
    have pa : a.pc = 0x40104068 := by change s.pc+4 = _;rw [pc];rfl
    simp only [executeI,exec,cond,pa,flagged]
    split <;> rfl
  exact one.join two

def fork (s : State) :=
  {s with pc := if regs s 10 < 0x80000000 then searchBlock.pc else s.pc+4}

theorem sign_branch (p : Platform) (σ : Nat → W) (lib : ROM) (east : Bool)
    (loaded : Loaded code) (pc : s.pc = branch east) :
    Steps p σ code lib s (fork s) 1 := by
  have cond : (sint (s.x 0) ≤ sint (s.x 10)) ↔ regs s 10 < 0x80000000 := signed _
  cases east
  · apply atPC (i:=.full (.bge 10 0 0 20 0 0)) loaded pc (by decide +kernel)
    simp only [executeI,exec,cond,fork,pc]
    split <;> rfl
  · apply atPC (i:=.full (.bge 10 0 0 18 6 0)) loaded pc (by decide +kernel)
    simp only [executeI,exec,cond,fork,pc]
    split <;> rfl

theorem hit (p : Platform) (σ : Nat → W) (lib : ROM)
    (loaded : Loaded code) (pc : s.pc = branch true) (yes : 0x80000000 ≤ regs s 10) :
    ∃ t, Steps p σ code lib s t 2 ∧ t.pc = judgeGate.pc ∧ Fixed s t ∧ t.mem = s.mem ∧
      regs t 20 = regs s 18+920 := by
  have loc : (fork s).pc = 0x401040e6 := by
    rw [fork,ite_eq_right (UInt32.not_lt.mpr yes),pc];rfl
  let t := next (fork s) 20 (regs s 18+920)
  have two : Steps p σ code lib (fork s) t 1 :=
    atPC (i:=.full (.addi 20 18 920)) loaded loc (by decide +kernel) rfl
  refine ⟨t,(sign_branch p σ lib true loaded pc).join two,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  change (fork s).pc+4 = _
  rw [loc];rfl

end GlideRV.Bridge.Glue.Flow.Geo
