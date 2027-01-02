import rv32.glide.GeoSub
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

theorem restore (σ : Nat → W) (lib : ROM) (east : Bool)
    (loaded : Loaded code) (pc : s.pc = atStore east) (carry : Carry s true)
    (access : Inputs p s east) :
    ∃ t, Steps p σ code lib s t 6 ∧ t.pc = atLess east ∧ Fixed s t ∧
      t.mem = spill s.mem (regs s 2) (slotAt east) (fromRegs s 10) ∧
      fromRegs t 10 = fromRegs s 10 ∧ fromRegs t 12 = tolerance ∧ Carry t true := by
  let k := slotAt east
  let a := saveAt s 10 k
  let b := saveAt a 11 (k+4)
  let c := halfReg b 10 (regs s 10)
  let d := halfReg c 11 (regs s 11)
  let e := Short.eval (.mv 12 20) d
  let f := Short.eval (.mv 13 21) e
  have hi : Stream.Readable p (regs s 2+(k+4)) := by
    rw [←UInt32.add_assoc];exact access.stack.2
  have stores := spilled s.mem (regs s 2) k (fromRegs s 10)
  have one : Steps p σ code lib s a 1 :=
    swsp (d:=10) (k:=k) loaded pc (by unfold k;cases east <;> decide +kernel) access.stack.1
  have two : Steps p σ code lib a b 1 :=
    swsp (d:=11) (k:=k+4) loaded (pc:=atStore east+2) (congrArg (·+2) pc)
      (by unfold k;cases east <;> decide +kernel) hi
  have three : Steps p σ code lib b c 1 :=
    lwsp (d:=10) (k:=k) loaded (pc:=atStore east+4)
      (by change s.pc+2+2 = _;rw [pc];cases east <;> rfl)
      (by unfold k;cases east <;> decide +kernel) access.stack.1 stores.1
  have four : Steps p σ code lib c d 1 :=
    lwsp (d:=11) (k:=k+4) loaded (pc:=atStore east+6)
      (by change s.pc+2+2+2 = _;rw [pc];cases east <;> rfl)
      (by unfold k;cases east <;> decide +kernel) hi stores.2
  have five : Steps p σ code lib d e 1 :=
    atPC (i:=.half (.mv 12 20)) loaded (a:=atStore east+8)
      (by change s.pc+2+2+2+2 = _;rw [pc];cases east <;> rfl)
      (by cases east <;> decide +kernel) rfl
  have six : Steps p σ code lib e f 1 :=
    atPC (i:=.half (.mv 13 21)) loaded (a:=atStore east+10)
      (by change s.pc+2+2+2+2+2 = _;rw [pc];cases east <;> rfl)
      (by cases east <;> decide +kernel) rfl
  refine ⟨f,((((one.join two).join three).join four).join five).join six,?_,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,carry.1,fun _ => ⟨(carry.2 rfl).1,(carry.2 rfl).2⟩⟩
  · change s.pc+2+2+2+2+2+2 = _
    rw [pc];cases east <;> rfl
  · change (⟨regs s 20,regs s 21⟩ : Pair) = tolerance
    rw [(carry.2 rfl).1,(carry.2 rfl).2]

theorem compare_call (p : Platform) (σ : Nat → W) (lib : ROM) (east : Bool)
    (loaded : Loaded code) (pc : s.pc = atLess east) (carry : Carry s true) :
    ∃ t, Steps p σ code lib s t 3 ∧ t.pc = branch east ∧ Fixed s t ∧ t.mem = s.mem ∧
      regs t 10 = lib.compare (fromRegs s 10) (fromRegs s 12) ∧ Carry t true := by
  obtain ⟨u,steps,atU,ra,f,m,x,y,mask,l,r⟩ :=
    long_call (p:=p) (σ:=σ) (lib:=lib) (hi:=0xfafc)
      (lo:=if east then 0x7c6 else 0x7fa) (target:=lessAddress) loaded pc
      (by cases east <;> decide +kernel) (by cases east <;> decide +kernel)
      (by cases east <;> decide +kernel) (by decide +kernel)
  refine ⟨compareReturn lib u,steps.join (less_return atU),?_,
    f.join ⟨rfl,rfl,rfl,rfl,rfl⟩,m,?_,mask.trans carry.1,fun _ =>
      ⟨l.trans (carry.2 rfl).1,r.trans (carry.2 rfl).2⟩⟩
  · change u.x 1 = _
    rw [ra];cases east <;> rfl
  · change lib.compare (fromRegs u 10) (fromRegs u 12) = _
    rw [x,y]

end GlideRV.Bridge.Glue.Flow.Geo
