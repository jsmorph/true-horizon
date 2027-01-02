import rv32.glide.GeoLoad
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def Ready (s : State) := regs s 20 = tolerance.lo ∧ regs s 21 = tolerance.hi
def Carry (s : State) (east : Bool) := regs s 25 = 0x7fffffff ∧ (east = true → Ready s)

theorem prepare (σ : Nat → W) (lib : ROM) (east : Bool) (loaded : Loaded code)
    (pc : s.pc = front east) (h : Inputs p s east) (prior : east = true → Carry s true) :
    ∃ a, Steps p σ code lib s a (if east then 4 else 6) ∧ a.pc = atSub east ∧
      Fixed s a ∧ a.mem = s.mem ∧ fromRegs a 10 = sample s east ∧
      fromRegs a 12 = active s east ∧ Carry a east := by
  obtain ⟨a,steps,atA,f,m,x,y,mask,l,r⟩ := load_args σ lib east loaded pc h
  cases east
  · obtain ⟨b,run,atB,g,n,j,k,bm⟩ := mask_reg p σ lib loaded atA
    exact ⟨b,steps.join run,atB,f.join g,n.trans m,j.trans x,k.trans y,bm,by simp⟩
  · have old := prior rfl
    have ready := old.2 rfl
    exact ⟨a,steps,atA,f,m,x,y,mask.trans old.1,fun _ => ⟨l.trans ready.1,r.trans ready.2⟩⟩

theorem subtract (p : Platform) (σ : Nat → W) (lib : ROM) (east : Bool)
    (loaded : Loaded code) (pc : s.pc = atSub east) (carry : Carry s east) :
    ∃ t, Steps p σ code lib s t 3 ∧ t.pc = atSub east+8 ∧
      Fixed s t ∧ t.mem = s.mem ∧
      fromRegs t 10 = lib.sub (fromRegs s 10) (fromRegs s 12) ∧ Carry t east := by
  obtain ⟨u,steps,atU,ra,f,m,x,y,mask,l,r⟩ :=
    long_call (p:=p) (σ:=σ) (lib:=lib) (hi:=if east then 0xfafc else 0xfafd)
      (lo:=if east then 0x7ea else 0x82a) (target:=subAddress) loaded pc
      (by cases east <;> decide +kernel) (by cases east <;> decide +kernel)
      (by cases east <;> decide +kernel) (by decide +kernel)
  refine ⟨difference lib u,steps.join (sub_return atU),ra,
    f.join ⟨rfl,rfl,rfl,rfl,rfl⟩,m,?_,mask.trans carry.1,?_⟩
  · change lib.sub (fromRegs u 10) (fromRegs u 12) = _
    rw [x,y]
  · intro e
    exact ⟨l.trans (carry.2 e).1,r.trans (carry.2 e).2⟩

theorem magnitude (σ : Nat → W) (lib : ROM) (east : Bool)
    (loaded : Loaded code) (pc : s.pc = atSub east+8) (carry : Carry s east)
    (access : Read2 p constant) (init : east = false → readPair s.mem constant = tolerance) :
    ∃ t, Steps p σ code lib s t (if east then 1 else 4) ∧ t.pc = atStore east ∧
      Fixed s t ∧ t.mem = s.mem ∧ fromRegs t 10 = (fromRegs s 10).positive ∧ Carry t true := by
  have mag : (⟨regs s 10,regs s 11 &&& regs s 25⟩ : Pair) = (fromRegs s 10).positive := by
    rw [carry.1];rfl
  cases east
  · let a := next s 15 0x401e0000
    let b := next a 11 (regs s 11 &&& regs s 25)
    let c := next b 20 (load32 s.mem constant)
    let d := next c 21 (load32 s.mem (constant+4))
    have one : Steps p σ code lib s a 1 :=
      atPC (i:=.full (.lui 15 0x401e0)) loaded pc (by decide +kernel) rfl
    have two : Steps p σ code lib a b 1 :=
      atPC (a:=0x4010408e) (i:=.full (.and 11 11 25)) loaded
        (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel) rfl
    have three : Steps p σ code lib b c 1 :=
      lw (pc:=0x40104092) (d:=20) (a:=15) (k:=624) loaded
        (by change s.pc+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl access.1
    have four : Steps p σ code lib c d 1 :=
      lw (pc:=0x40104096) (d:=21) (a:=15) (k:=628) loaded
        (by change s.pc+4+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl access.2
    refine ⟨d,((one.join two).join three).join four,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,mag,
      carry.1,fun _ => ⟨congrArg Pair.lo (init rfl),congrArg Pair.hi (init rfl)⟩⟩
    change s.pc+4+4+4+4 = _
    rw [pc];rfl
  · let a := next s 11 (regs s 11 &&& regs s 25)
    have one : Steps p σ code lib s a 1 :=
      atPC (i:=.full (.and 11 11 25)) loaded pc (by decide +kernel) rfl
    refine ⟨a,one,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,mag,carry.1,fun _ => ⟨(carry.2 rfl).1,(carry.2 rfl).2⟩⟩
    change s.pc+4 = _
    rw [pc];rfl

end GlideRV.Bridge.Glue.Flow.Geo
