import rv32.glide.CommitMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Commit
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {f : Bool} {pc : W} {d : Fin 32}

def halfStore (s : State) (k : W) (d : Fin 32) :=
  {s with pc := s.pc+4,mem := patch s.mem (s.x 27+k) (s.x d) 2}

theorem sh {k : W} (inst : Installed f code) (pos : s.pc = pc)
    (op : (pc,Inst.sh d 27 k) ∈ schedule f)
    (write : Listed.readHalf p (s.x 27+k)) :
    Steps p σ code s (halfStore s k d) 1 := by
  apply step inst pos op
  rw [effect,ite_eq_left write];rfl

theorem lw {k : Nat} (inst : Installed f code) (pos : s.pc = pc)
    (op : (pc,Inst.base (.regular (.full (.lw d 27 (atWord f k))))) ∈ schedule f)
    (off : sext 12 (atWord f k).val = packet f+UInt32.ofNat k)
    (read : Stream.Readable p (s.x 27+(packet f+UInt32.ofNat k))) :
    Steps p σ code s (next s d (load32 s.mem (s.x 27+(packet f+UInt32.ofNat k)))) 1 := by
  apply step inst pos op
  rw [effect,Listed.effect,Geo.executeI,exec,off,loadWord,ite_eq_right (fun ne => ne read.1),
    ite_eq_right (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2]
  rfl

def cmd (s : State) (f : Bool) := load32 s.mem (regs s 27+(packet f+132))
def winner (s : State) (f : Bool) := load32 s.mem (regs s 27+(packet f+136))
def keep (s : State) (f : Bool) := patch s.mem (regs s 27+record f) (winner s f) 2

structure Fixed (s t : State) : Prop extends Geo.Fixed s t where
  target : regs t 20 = regs s 20

theorem Fixed.join (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨a.toFixed.join b.toFixed,b.target.trans a.target⟩

theorem begin_save (σ : Nat → W) (inst : Installed f code) (pc : s.pc = entry f)
    (map : Access p f (regs s 27)) :
    ∃ t, Steps p σ code s t 4 ∧ Fixed s t ∧ t.mem = keep s f ∧ regs t 15 = cmd s f ∧
      t.pc = if cmd s f = 0 then entry f+16 else other f := by
  let a := next s 14 (winner s f)
  let b := next a 15 (cmd s f)
  let c := halfStore b (record f) 14
  let d := {c with pc := if cmd s f = 0 then entry f+16 else other f}
  have one : Steps p σ code s a 1 :=
    lw (d:=14) (k:=136) inst pc (by cases f <;> decide +kernel)
      (by cases f <;> decide +kernel) (map.words 136 (by decide))
  have two : Steps p σ code a b 1 :=
    lw (d:=15) (k:=132) (pc:=entry f+4) inst (congrArg (·+4) pc)
      (by cases f <;> decide +kernel) (by cases f <;> decide +kernel) (map.words 132 (by decide))
  have three : Steps p σ code b c 1 :=
    sh (d:=14) (k:=record f) (pc:=entry f+8) inst
      (by change s.pc+4+4 = _;rw [pc];cases f <;> rfl)
      (by cases f <;> decide +kernel) (map.ids _ (.inl rfl))
  have here : c.pc = entry f+12 := by change s.pc+4+4+4 = _;rw [pc];cases f <;> rfl
  have four : Steps p σ code c d 1 := by
    apply step (i:=.base (.regular (.full (branch1 f)))) inst here (by cases f <;> decide +kernel)
    have cond : (c.x 15 ≠ c.x 0) ↔ cmd s f ≠ 0 := Iff.rfl
    by_cases z : cmd s f = 0
    · have no := mt cond.mp (fun bad => bad z)
      simp only [d,ite_eq_left z]
      cases f <;> simp only [effect,Listed.effect,Geo.executeI,branch1,Bool.false_eq_true,
        ↓reduceIte,exec,no,here] <;> rfl
    · have yes := cond.mpr z
      simp only [d,ite_eq_right z]
      cases f <;> simp only [effect,Listed.effect,Geo.executeI,branch1,Bool.false_eq_true,
        ↓reduceIte,exec,here] <;> rw [ite_eq_left yes] <;> rfl
  exact ⟨d,((one.join two).join three).join four,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩

theorem reset (σ : Nat → W) (inst : Installed f code) (pc : s.pc = entry f+16)
    (map : Access p f (regs s 27)) :
    ∃ t, Steps p σ code s t 2 ∧ Fixed s t ∧ t.pc = stopPC f ∧
      t.mem = patch s.mem (regs s 27+(record f+2)) 0xffffffff 2 := by
  let a := Short.eval (.li 15 63) s
  let b := halfStore a (record f+2) 15
  have one : Steps p σ code s a 1 :=
    step (i:=.base (.regular (.half (.li 15 63)))) inst pc (by cases f <;> decide +kernel) rfl
  have two : Steps p σ code a b 1 :=
    sh (d:=15) (k:=record f+2) (pc:=entry f+18) inst
      (by change s.pc+2 = _;rw [pc];cases f <;> rfl)
      (by cases f <;> decide +kernel) (map.ids _ (.inr rfl))
  refine ⟨b,one.join two,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,?_,?_⟩
  · change s.pc+2+4 = _
    rw [pc];cases f <;> rfl
  · change patch s.mem (regs s 27+(record f+2)) (sext 6 63) 2 = _
    rw [show sext 6 63 = 0xffffffff by decide +kernel]

end GlideRV.Bridge.Glue.Flow.Commit
