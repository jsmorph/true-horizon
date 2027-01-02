import rv32.glide.GuardImage
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {d a : Fin 32} {f : FP} {k pc loc : W}

def fetched (s : State) (f : FP) (d : Fin 32) (v : W) :=
  Machine.mk {s with pc := s.pc+4} {f with reg := fun i => if i = d then v else f.reg i}

theorem flw (inst : Installed code) (pos : s.pc = pc)
    (op : (pc,Op'.flw d a k) ∈ schedule) (addr : s.x a+k = loc) (read : Stream.Readable p loc)
    {v : W} (bits : load32 s.mem loc = v) :
    Steps p σ code ⟨s,f⟩ (fetched s f d v) 1 := by
  apply step inst pos op
  rw [effect,addr,loadWord,ite_eq_right (fun ne => ne read.1),ite_eq_right
    (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2,bits]
  rfl

def raw (s : State) := load32 s.mem (regs s 20+12)
def report (f : FP) (v : W) : FP :=
  {reg := fun i => if i = 14 then v else if i = 15 then 0xc7afc800 else f.reg i,
   invalid := f.invalid || nan v}

theorem test (σ : Nat → W) (f : FP) (inst : Installed code) (pc : s.pc = judgeGate.pc)
    (read : Stream.Readable p boundary.pc) (bits : some (load32 s.mem boundary.pc) = boundary.word)
    (word : Stream.Readable p (regs s 20+12)) :
    ∃ t, Steps p σ code ⟨s,f⟩ ⟨t,report f (raw s)⟩ 5 ∧ Listed.Stable s t ∧
      regs t 20 = regs s 20 ∧
      t.pc = if visibleHeight (raw s) then 0x401040fe else noTarget.pc := by
  let a := next s 15 0x401e1000
  let b := fetched a f 15 0xc7afc800
  let c := fetched b.cpu b.fp 14 (raw s)
  let x := next c.cpu 15 (if visibleHeight (raw s) then 1 else 0)
  let y := {x with pc := if visibleHeight (raw s) then 0x401040fe else noTarget.pc}
  have one : Steps p σ code ⟨s,f⟩ ⟨a,f⟩ 1 :=
    step (i:=.plain (.full (.lui 15 0x401e1))) inst pc (by decide +kernel) rfl
  have two : Steps p σ code ⟨a,f⟩ b 1 :=
    flw (pc:=0x401040ee) (d:=15) (a:=15) (k:=sext 12 0xd0c) inst
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel)
      (by change (0x401e1000:W)+sext 12 0xd0c = _;decide +kernel)
      read (Option.some.inj (bits.trans linked.2.2.2.1))
  have three : Steps p σ code b c 1 :=
    flw (s:=b.cpu) (f:=b.fp) (pc:=0x401040f2) (d:=14) (a:=20) (k:=12) inst
      (by change s.pc+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl word rfl
  have four : Steps p σ code c ⟨x,report f (raw s)⟩ 1 := by
    apply step (i:=.less 15 15 14) (pc:=0x401040f6) inst
      (by change s.pc+4+4+4 = _;rw [pc];rfl) (by decide +kernel)
    change some (Machine.mk (next c.cpu 15 (if lt32 0xc7afc800 (raw s) then 1 else 0))
      {c.fp with invalid := f.invalid || nan 0xc7afc800 || nan (raw s)}) = _
    rw [threshold,show nan 0xc7afc800 = false by decide +kernel,Bool.or_false];rfl
  have here : x.pc = 0x401040fa := by change s.pc+4+4+4+4 = _;rw [pc];rfl
  have five : Steps p σ code ⟨x,report f (raw s)⟩ ⟨y,report f (raw s)⟩ 1 := by
    apply step (i:=.plain (.full (.beq 15 0 0 22 15 0))) inst here (by decide +kernel)
    have cond : x.x 15 = if visibleHeight (raw s) then 1 else 0 := rfl
    have z : x.x 0 = 0 := rfl
    simp only [effect,Geo.executeI,exec,cond,z,here,y]
    split <;> rfl
  exact ⟨y,(((one.join two).join three).join four).join five,
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

end GlideRV.Bridge.Glue.Flow.Guard
