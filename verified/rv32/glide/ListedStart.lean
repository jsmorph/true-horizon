import rv32.glide.ListedMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Listed
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def selected (s : State) := half (panelAt s) 896
def count (s : State) := sizeWord (view s)
def atRow (base : W) (i : Nat) := base+UInt32.ofNat (416+40*i)

theorem value (s : State) (k : W) : load32 s.mem (regs s 18+k) = load32 (view s) k := by
  simp only [view,load32,UInt32.add_assoc]

theorem start (σ : Nat → W) (inst : Installed code) (pc : s.pc = searchBlock.pc)
    (map : Access p s) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧ regs t 12 = selected s ∧
      t.pc = if selected s = 65535 then noTarget.pc else 0x4010433a := by
  let a := next s 12 (selected s)
  let b := Short.eval (.lui 15 16) a
  let c := Short.eval (.addi 15 63) b
  let d := {c with pc := if selected s = 65535 then noTarget.pc else 0x4010433a}
  have one : Walk p σ code s a := by
    apply step (i:=.unsigned 12 27 896) inst pc (by decide +kernel)
    have read : readHalf p (s.x 27+896) := map.id
    have id : half s.mem (s.x 27+896) = selected s := by
      change half s.mem (regs s 27+896) = _
      simp only [selected,half,panelAt,UInt32.add_assoc]
    simp only [effect,ite_eq_left read,id];rfl
  have two : Walk p σ code a b :=
    step (i:=.regular (.half (.lui 15 16))) (pc:=0x40104332) inst
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have three : Walk p σ code b c :=
    step (i:=.regular (.half (.addi 15 63))) (pc:=0x40104334) inst
      (by change s.pc+4+2 = _;rw [pc];rfl) (by decide +kernel) rfl
  have here : c.pc = 0x40104336 := by change s.pc+4+2+2 = _;rw [pc];rfl
  have four : Walk p σ code c d := by
    apply step (i:=.regular (.full (.beq 12 15 0 5 1 0))) inst here (by decide +kernel)
    have id : c.x 12 = selected s := rfl
    have stop : c.x 15 = 65535 := by
      change (sext 6 16 <<< 12)+sext 6 63 = (65535 : W)
      decide +kernel
    simp only [effect,Geo.executeI,exec,here,id,stop,d]
    split <;> rfl
  exact ⟨d,((one.join two).join three).join four,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

theorem size (σ : Nat → W) (inst : Installed code) (pc : s.pc = 0x4010433a)
    (map : Access p s) (cap : (count s).toNat ≤ 12) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧ regs t 12 = regs s 12 ∧ regs t 11 = count s ∧
      t.pc = if (count s).toNat = 0 then noTarget.pc else 0x40104342 := by
  let a := next s 11 (count s)
  let b := {a with pc := if (count s).toNat = 0 then noTarget.pc else 0x40104342}
  have one : Walk p σ code s a := by
    apply step (i:=.regular (.full (.lw 11 18 412))) inst pc (by decide +kernel)
    have addr : s.x 18+sext 12 (412 : Fin 4096).val = regs s 18+412 := rfl
    have read := map.size
    rw [effect,Geo.executeI,exec,addr]
    simp [loadWord,read.1,read.2.1,read.2.2,value,a,count,sizeWord,next]
  have here : a.pc = 0x4010433e := by change s.pc+4 = _;rw [pc];rfl
  have two : Walk p σ code a b := by
    apply step (i:=.regular (.full (.bge 0 11 0 4 13 0))) inst here (by decide +kernel)
    have cond : (sint (a.x 11) ≤ sint (a.x 0)) ↔ (count s).toNat = 0 := by
      change (sint (count s) ≤ sint 0) ↔ _
      rw [sint,sint,ite_eq_left (by omega)]
      simp only [UInt32.reduceToNat]
      split <;> omega
    simp only [effect,Geo.executeI,exec,here,cond,b]
    split <;> rfl
  exact ⟨b,one.join two,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩

structure Cursor (s : State) (i : Nat) : Prop where
  pc : s.pc = 0x40104354
  remaining : i < (count s).toNat
  size : regs s 11 = count s
  id : regs s 12 = selected s
  ptr : regs s 14 = atRow (regs s 18) i
  index : regs s 15 = UInt32.ofNat i

theorem begin_rows (p : Platform) (σ : Nat → W) (inst : Installed code) (pc : s.pc = 0x40104342)
    (id : regs s 12 = selected s) (n : regs s 11 = count s) (pos : 0 < (count s).toNat) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧ Cursor t 0 := by
  let a := next s 14 (regs s 18+416)
  let b := Short.eval (.li 15 0) a
  let c := {b with pc := 0x40104354}
  have one : Walk p σ code s a :=
    step (i:=.regular (.full (.addi 14 18 416))) inst pc (by decide +kernel) rfl
  have two : Walk p σ code a b :=
    step (i:=.regular (.half (.li 15 0))) (pc:=0x40104346) inst
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have here : b.pc = 0x40104348 := by change s.pc+4+2 = _;rw [pc];rfl
  have three : Walk p σ code b c := by
    apply step (i:=.relative 12) inst here (by decide +kernel)
    rw [effect,here];rfl
  exact ⟨c,(one.join two).join three,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,pos,n,id,rfl,rfl⟩

end GlideRV.Bridge.Glue.Flow.Listed
