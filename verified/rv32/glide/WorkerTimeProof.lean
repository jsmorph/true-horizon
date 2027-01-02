import rv32.glide.WorkerTimeMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerTime
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

variable {p : Platform} {code : Code} {m t u : M}

def Steps (p : Platform) (code : Code) (m t : M) (n : Nat) := run p code n m = some t
theorem Steps.join {a b c : M} {n k : Nat} (h : Steps p code a b n) (j : Steps p code b c k) :
    Steps p code a c (n+k) := by
  unfold Steps at *
  induction n generalizing a with
  | zero => rw [Nat.zero_add];cases Option.some.inj h;exact j
  | succ n ih =>
    rw [run] at h
    rw [Nat.succ_add,run]
    cases e : tick p code a with
    | none => rw [e] at h;contradiction
    | some b => rw [e] at h;exact ih h

theorem fetched {pc w : W} {op : Op} (inst : Installed code)
    (loc : m.cpu.pc = pc) (word : linkedWords.lookup pc = some w) (mem : (pc,op) ∈ schedule)
    (step : effect p m w op = some t) : Steps p code m t 1 := by
  have dec := lookupOp mem word
  have codeAt := inst _ _ ((lookupWord pc).trans word)
  unfold Steps run tick
  rw [loc,codeAt]
  simp only [Option.bind_eq_bind,Option.bind,dec,step,run]

def set (m : M) (d : R) (v k : W) : M :=
  ⟨{m.cpu.setX d v with pc := m.cpu.pc+k},m.fp⟩
def jump (m : M) (pc : W) : M := ⟨{m.cpu with pc},m.fp⟩
def flw (m : M) (d : R) (v : W) : M :=
  ⟨{m.cpu with pc := m.cpu.pc+4},Clamp.put m.fp d v⟩
def test (m : M) (d a b : R) : M :=
  ⟨next m.cpu d (if Guard.lt32 (m.fp.reg a) (m.fp.reg b) then 1 else 0),
   {m.fp with invalid := m.fp.invalid || Guard.nan (m.fp.reg a) || Guard.nan (m.fp.reg b)}⟩

def cvt (m : M) (d a : R) := arithmetic m d (FP32.fromNat (m.cpu.x a).toNat) false
def div (m : M) (d a b : R) := arithmetic m d
  (FP32.quotient (m.fp.reg a) (m.fp.reg b)) (invalidDiv (m.fp.reg a) (m.fp.reg b))
def mul (m : M) (d a b : R) := arithmetic m d
  (FP32.product (m.fp.reg a) (m.fp.reg b)) (invalidMul (m.fp.reg a) (m.fp.reg b))
def write (m : M) (v a : R) (k : W) : M :=
  ⟨{m.cpu with pc := m.cpu.pc+2,mem := store32 m.cpu.mem (m.cpu.x a+k) (m.fp.reg v)},m.fp⟩

theorem loadConstant (p : Platform) (m : M) (w : W) (d : R) (k : W)
    (width : Span.width w = 4) :
    effect p m w (.ordinary (.assign d (.inc 0 k))) = some (set m d k 4) := by
  by_cases z : d.val = 0 <;>
    simp only [effect,Span.access,Span.execute,Span.integer,Span.target,Span.memory,Span.floating,
      Span.Expr.eval,set,State.setX,z,show m.cpu.x 0 = 0 by rfl,UInt32.zero_add,width,↓reduceIte]

theorem loadFloat (p : Platform) (m : M) (w : W) (d a : R) (k v loc : W)
    (addr : m.cpu.x a+k = loc) (width : Span.width w = 4)
    (mapped : Span.normal p loc 4 = true) (val : load32 m.cpu.mem loc = v) :
    effect p m w (.ordinary (.flw d a k)) = some (flw m d v) := by
  change (if Span.normal p (m.cpu.x a+k) 4 then _ else none) = _
  rw [addr,mapped]
  change some (⟨{m.cpu with pc := m.cpu.pc+Span.width w},
      Clamp.put m.fp d (load32 m.cpu.mem (m.cpu.x a+k))⟩ : M) = _
  rw [addr,val,width]
  rfl

structure Access (p : Platform) (s : State) : Prop where
  speed : Span.normal p (s.x 2+72) 4 = true
  link : Span.normal p (s.x 2+204) 4 = true
  result : Span.normal p (s.x 8+28) 4 = true
  ten : Span.normal p ten.pc 4 = true
  one : Span.normal p one.pc 4 = true
  hour : Span.normal p hour.pc 4 = true
  infinity : Span.normal p infinity.pc 4 = true
  tenBits : load32 s.mem WorkerTime.ten.pc = 0x41200000
  oneBits : load32 s.mem WorkerTime.one.pc = 0x3f800000
  hourBits : load32 s.mem WorkerTime.hour.pc = 0x45610000
  infinityBits : load32 s.mem WorkerTime.infinity.pc = 0x7f800000

-- Requirement for the source calculation with a separately rounded
-- conversion and each floating division and multiplication.
def speedValue (g : W) := FP32.quotient (FP32.fromNat g.toNat) 0x41200000
def seconds (distance ground : W) :=
  let v := speedValue ground
  if Guard.lt32 0x3f800000 v then
    FP32.product (FP32.quotient distance v) 0x45610000
  else 0x7f800000

def initial (m : M) :=
  let a := set m 15 (load32 m.cpu.mem (m.cpu.x 2+72)) 2
  let b := set a 14 0x401e1000 4
  let c := flw b 13 0x41200000
  let d := cvt c 15 15
  let e := set d 15 0x401e1000 4
  let f := flw e 14 0x3f800000
  let g := div f 15 15 13
  test g 15 14 15

theorem first (inst : Installed code) (pc : m.cpu.pc = entry) (ok : Access p m.cpu) :
    Steps p code m (initial m) 8 := by
  let a := set m 15 (load32 m.cpu.mem (m.cpu.x 2+72)) 2
  let b := set a 14 0x401e1000 4
  let c := flw b 13 0x41200000
  let d := cvt c 15 15
  let e := set d 15 0x401e1000 4
  let f := flw e 14 0x3f800000
  let g := div f 15 15 13
  have h1 : Steps p code m a 1 := by
    apply fetched (pc:=entry) (w:=0x47a6) (op:=.ordinary (.assign 15 (.read 2 72 4))) inst pc
      (by decide +kernel) (by decide +kernel)
    change (if Span.normal p (m.cpu.x 2+72) 4 then _ else none) = _
    rw [ok.speed]
    rfl
  have h2 : Steps p code a b 1 := by
    apply fetched (pc:=0x40104fe2) (w:=0x401e1737) (op:=.ordinary (.assign 14 (.inc 0 0x401e1000))) inst
      (by change m.cpu.pc+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact loadConstant p a 0x401e1737 14 0x401e1000 (by decide +kernel)
  have h3 : Steps p code b c 1 := by
    apply fetched (pc:=0x40104fe6) (w:=0xae472687) (op:=.ordinary (.flw 13 14 0xfffffae4)) inst
      (by change m.cpu.pc+2+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact loadFloat p b 0xae472687 13 14 0xfffffae4 0x41200000 ten.pc
      (by change (0x401e1000 : W)+0xfffffae4 = ten.pc;decide +kernel) (by decide +kernel) ok.ten ok.tenBits
  have h4 : Steps p code c d 1 := by
    apply fetched (pc:=0x40104fea) (w:=0xd017f7d3) (op:=.cvt 15 15) inst
      (by change m.cpu.pc+2+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h5 : Steps p code d e 1 := by
    apply fetched (pc:=0x40104fee) (w:=0x401e17b7) (op:=.ordinary (.assign 15 (.inc 0 0x401e1000))) inst
      (by change m.cpu.pc+2+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact loadConstant p d 0x401e17b7 15 0x401e1000 (by decide +kernel)
  have h6 : Steps p code e f 1 := by
    apply fetched (pc:=0x40104ff2) (w:=0x8c87a707) (op:=.ordinary (.flw 14 15 0xfffff8c8)) inst
      (by change m.cpu.pc+2+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact loadFloat p e 0x8c87a707 14 15 0xfffff8c8 0x3f800000 one.pc
      (by change (0x401e1000 : W)+0xfffff8c8 = one.pc;decide +kernel) (by decide +kernel) ok.one ok.oneBits
  have h7 : Steps p code f g 1 := by
    apply fetched (pc:=0x40104ff6) (w:=0x18d7f7d3) (op:=.divide 15 15 13) inst
      (by change m.cpu.pc+2+4+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h8 : Steps p code g (test g 15 14 15) 1 := by
    apply fetched (pc:=0x40104ffa) (w:=0xa0f717d3) (op:=.less 15 14 15) inst
      (by change m.cpu.pc+2+4+4+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  exact ((((((h1.join h2).join h3).join h4).join h5).join h6).join h7).join h8

end GlideRV.Bridge.Glue.Flow.WorkerTime
