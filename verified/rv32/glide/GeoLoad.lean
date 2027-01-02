import rv32.glide.GeoOps
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

-- False for the first (latitude) comparison and true for longitude.
def front (east : Bool) : W := if east then 0x401040b2 else 0x4010406c
def object (east : Bool) : W := if east then 912 else 904
def requested (east : Bool) : W := if east then 880 else 872
def slotAt (east : Bool) : W := if east then 72 else 64
def atSub (east : Bool) : W := if east then 0x401040c2 else 0x40104082
def atStore (east : Bool) : W := if east then 0x401040ce else 0x4010409a
def atLess (east : Bool) : W := if east then 0x401040da else 0x401040a6
def branch (east : Bool) : W := if east then targetFork.pc else latitudeFork.pc

def sample (s : State) (east : Bool) := readPair s.mem (regs s 18+object east)
def active (s : State) (east : Bool) := readPair s.mem (regs s 27+requested east)

def Read2 (p : Platform) (a : W) := Stream.Readable p a ∧ Stream.Readable p (a+4)
structure Inputs (p : Platform) (s : State) (east : Bool) : Prop where
  source : Read2 p (regs s 18+object east)
  panel : Read2 p (regs s 27+requested east)
  stack : Read2 p (regs s 2+slotAt east)

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t : State}

theorem Inputs.move {east} (h : Inputs p s east) (fixed : Fixed s t) : Inputs p t east := by
  refine ⟨?_,?_,?_⟩
  · rw [fixed.data];exact h.source
  · rw [fixed.pane];exact h.panel
  · rw [fixed.sp];exact h.stack

theorem load_args (σ : Nat → W) (lib : ROM) (east : Bool) (loaded : Loaded code)
    (pc : s.pc = front east) (h : Inputs p s east) :
    ∃ a, Steps p σ code lib s a 4 ∧ a.pc = front east+16 ∧ Fixed s a ∧ a.mem = s.mem ∧
      fromRegs a 10 = sample s east ∧ fromRegs a 12 = active s east ∧
      regs a 25 = regs s 25 ∧ regs a 20 = regs s 20 ∧ regs a 21 = regs s 21 := by
  let x := sample s east
  let y := active s east
  let a := next s 12 y.lo
  let b := next a 13 y.hi
  let c := next b 10 x.lo
  let d := next c 11 x.hi
  have pa : Steps p σ code lib s a 1 :=
    lw (d:=12) (a:=27) (k:=if east then 880 else 872) loaded pc
      (by cases east <;> decide +kernel) (by cases east <;> rfl) h.panel.1
  have pb : Steps p σ code lib a b 1 :=
    lw (pc:=front east+4) (d:=13) (a:=27) (k:=if east then 884 else 876) loaded
      (congrArg (·+4) pc) (by cases east <;> decide +kernel)
      (by change regs s 27+_ = _;rw [UInt32.add_assoc];cases east <;> rfl) h.panel.2
  have pc' : Steps p σ code lib b c 1 :=
    lw (pc:=front east+8) (d:=10) (a:=18) (k:=if east then 912 else 904) loaded
      (by change s.pc+4+4 = _;rw [pc,UInt32.add_assoc];rfl) (by cases east <;> decide +kernel)
      (by cases east <;> rfl) h.source.1
  have pd : Steps p σ code lib c d 1 :=
    lw (pc:=front east+12) (d:=11) (a:=18) (k:=if east then 916 else 908) loaded
      (by change s.pc+4+4+4 = _;rw [pc,UInt32.add_assoc,UInt32.add_assoc];rfl)
      (by cases east <;> decide +kernel)
      (by change regs s 18+_ = _;rw [UInt32.add_assoc];cases east <;> rfl) h.source.2
  refine ⟨d,((pa.join pb).join pc').join pd,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change s.pc+4+4+4+4 = _
  rw [pc];cases east <;> rfl

-- x25 is set once, then kept across both library calls.
theorem mask_reg (p : Platform) (σ : Nat → W) (lib : ROM) (loaded : Loaded code)
    (pc : s.pc = front false + 16) :
    ∃ a, Steps p σ code lib s a 2 ∧ a.pc = atSub false ∧ Fixed s a ∧ a.mem = s.mem ∧
      fromRegs a 10 = fromRegs s 10 ∧ fromRegs a 12 = fromRegs s 12 ∧
      regs a 25 = 0x7fffffff := by
  let a := next s 25 0x80000000
  let b := Short.eval (.addi 25 63) a
  have one : Steps p σ code lib s a 1 :=
    atPC (i:=.full (.lui 25 0x80000)) loaded pc (by decide +kernel) rfl
  have two : Steps p σ code lib a b 1 :=
    atPC (i:=.half (.addi 25 63)) loaded (a:=0x40104080)
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  refine ⟨b,one.join two,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  · change s.pc+4+2 = _
    rw [pc];rfl
  · change (0x80000000:W)+sext 6 63 = 0x7fffffff
    decide +kernel

end GlideRV.Bridge.Glue.Flow.Geo
