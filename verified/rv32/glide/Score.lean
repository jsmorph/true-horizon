import rv32.glide.Capture
open P4
namespace GlideRV.Bridge.Glue.Score
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

-- Three live integer registers from horizon_field return to the first
-- Spare.code store: sp (x2), saved integer margin (x8), Spare* (x9).
-- Only normal instruction completion is modeled. Ordinary RAM loads
-- have no side effects. The floating-point results are deliberately
-- unconstrained. A ROM call must return preserving those three registers.
def startPC : W := 0x40104dc2
def beginPC : W := 0x40104bbc
def main : Slice := ⟨startPC,glideApp% 0x40104dc2 78,glideElf% 0x40104dc2 78⟩
def tail : Slice := ⟨beginPC,glideApp% 0x40104bbc 18,glideElf% 0x40104bbc 18⟩

theorem images : main.ok 78 = true ∧ tail.ok 18 = true := by decide +kernel

inductive Op where
  | jump (to : W)
  | read (offset : W)
  | clear
  | test (zero : W)
  | rom (target : W)
  | write (offset : W)
  deriving DecidableEq, Repr

def free (d : Fin 32) : Bool := d != 2 && d != 8 && d != 9

-- Decode only forms needed here. Unrecognized instructions fail.
def shortOp (pc w : W) : Option Op := do
  let n := w.toNat
  let skip := Op.jump (pc+2)
  if let some (d,k) := stackOp w then
    if d == 8 then return .read k
    guard (free d)
    return skip
  if let some op := short w then
    match op with
    | .li d k =>
      if d == 8 && k.val == 0 then return .clear
      guard (free d)
      return skip
    | .add d _ | .addi d _ =>
      guard (free d)
      return skip
    | _ => none
  else if n/8192 == 6 && n%4 == 1 && n/128%8 == 0 then
    -- C.BEQZ x8, signed offset
    let k := n/4096%2*256 + n/32%4*64 + n/4%2*32 + n/1024%4*8 + n/8%4*2
    return .test (pc+sext 9 k)
  else if n/8192 == 5 && n%4 == 1 then
    let k := n/4096%2*2048 + n/256%2*1024 + n/512%4*256 + n/64%2*128 +
      n/128%2*64 + n/4%2*32 + n/2048%2*16 + n/8%8*2
    return .jump (pc+sext 12 k)
  else if n/8192 == 6 && n%4 == 0 && n/128%8 == 1 && n/4%8 == 0 then
    -- C.SW x8, unsigned offset(x9)
    return .write (UInt32.ofNat (n/32%2*64 + n/1024%8*8 + n/64%2*4))
  else none

def nextOp (pc : W) : Option Op := do
  let region := if pc ≥ startPC then main else tail
  guard (pc%2 == 0)
  let bs := region.app.drop (pc-region.pc).toNat
  let lo ← bs[0]?
  let hi ← bs[1]?
  if lo.toNat%4 != 3 then
    return ← shortOp pc (lo.toUInt32 + hi.toUInt32*256)
  let w ← (Dwell.unpack bs).head?
  -- Exact FLW, FCVT.S.WU, FMV.W.X and FDIV.S encodings seen here.
  -- None writes an integer register or RAM on ordinary completion.
  if [0xae8a2687,0xa107a707,0xd01977d3,0x18d57553,0x18e7f7d3,
      0xf00007d3,0xd047a507].contains w then return .jump (pc+4)
  match ← decode w with
  | .addi d _ _ | .lui d _ | .sltu d _ _ =>
    guard (free d)
    return .jump (pc+4)
  | .auipc d k =>
    let next ← (Dwell.unpack bs)[1]?
    let .jalr rd rs off ← decode next | none
    guard (d == 1 && rd == 1 && rs == 1)
    return .rom ((pc+UInt32.ofNat (4096*k.val)+sext 12 off.val) &&& 0xfffffffe)
  | _ => none

-- Coalesce bounded runs of instructions which can only advance the
-- projected PC. Count backward jumps against the same fuel.
def seek : Nat → W → Option (W × Op)
  | 0, _ => none
  | n+1, pc => do
    match ← nextOp pc with
    | .jump to => seek n to
    | op => return (pc,op)

theorem control :
    seek 16 startPC = some (startPC,.read 104) ∧
    seek 16 (startPC+2) = some (0x40104dc4,.test 0x40104e06) ∧
    seek 16 (0x40104dc4+2) = some (0x40104dd8,.rom 0x4fc007c0) ∧
    seek 16 (0x40104dd8+8) = some (0x40104bcc,.write 12) ∧
    seek 16 0x40104e06 = some (0x40104bc8,.clear) ∧
    seek 16 (0x40104bc8+2) = some (0x40104bcc,.write 12) := by decide +kernel

-- Execute the projected trace, allowing an arbitrary post-ROM memory.
-- The ROM is external. Its return must preserve sp, x8 and x9. No
-- floating-point value or memory preservation by ROM enters the result.
def execute (sp ptr : W) (romMem : Bytes) : Nat → W → W → Bytes → Option (W × Bytes)
  | 0, _, _, _ => none
  | fuel+1, pc, x8, m => do
    let (a,op) ← seek 16 pc
    match op with
    | .read k => execute sp ptr romMem fuel (a+2) (load32 m (sp+k)) m
    | .test to => execute sp ptr romMem fuel (if x8 = 0 then to else a+2) x8 m
    | .clear => execute sp ptr romMem fuel (a+2) 0 m
    | .rom target =>
      guard (target == 0x4fc007c0)
      execute sp ptr romMem fuel (a+8) x8 romMem
    | .write k => return (a+2,store32 m (ptr+k) x8)
    | .jump _ => none

def project (s : State) (rom : Bytes) :=
  execute (regs s 2) (regs s 9) rom 4 s.pc (regs s 8) s.mem

theorem store_image (s : State) (pc : s.pc = startPC) (rom : Bytes) :
    let score := load32 s.mem (regs s 2+104)
    project s rom = some (0x40104bce,
      store32 (if score = 0 then s.mem else rom) (regs s 9+12) score) := by
  obtain ⟨read,test,call,normal,clear,invalid⟩ := control
  unfold project
  rw [pc]
  by_cases empty : load32 s.mem (regs s 2+104) = 0
  · simp only [execute,read,Option.bind_eq_bind,Option.bind,empty,ite_true,test,clear,invalid]
    rfl
  · simp only [execute,read,Option.bind_eq_bind,Option.bind,empty,ite_false,test,call,normal]
    rfl

-- The data and caller PC come from the actual field-controller return.
-- The projection describes only the use of its result in spareTo.
theorem trip_store {p σ code} (j : Trip p σ code)
    (caller : j.terrain.x 1 = startPC) (arg : regs j.terrain 10 = regs j.terrain 2 + 76)
    (rom : Bytes) :
    ∃ route t m, Derived j route ∧
      run p σ code (Field.steps j.heights.length) j.terrain = some t ∧
      project t rom = some (0x40104bce,m) ∧
      load32 m (regs j.terrain 9+12) = route.out.1 := by
  obtain ⟨route,d⟩ := trip_image j
  obtain ⟨r,t,ret,_,_⟩ := d.field
  have pc := ret.pc.trans caller
  have addr : j.field.slot 7 = regs t 2+104 := by
    have sp : regs t 2 = regs j.terrain 2 := ret.stack
    change regs j.terrain 10 + 28 = _
    rw [sp,arg,UInt32.add_assoc];rfl
  have val : load32 t.mem (regs t 2+104) = route.out.1 := by
    have result : output j.field (Field.steps j.heights.length) 7 = some route.out.1 := d.result
    rw [observed ret.ran,addr] at result
    exact Option.some.inj result
  have target : regs t 9 = regs j.terrain 9 := ret.preserved 9 (by decide) (by decide)
  have effect := store_image t pc rom
  dsimp only at effect
  rw [val,target] at effect
  exact ⟨_,t,_,d,ret.ran,effect,Dwell.load_same _ _ _⟩
-- What is still needed between the Spare store and the worker copy.
-- The same physical word must survive the epilogue and seconds calculation.
variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State}
    {m : Bytes} {stop : W} {j : Trip p σ code} {rom : Bytes}

structure ReturnFrame (j : Trip p σ code) (rom : Bytes) (s : State) (f : Bool) : Prop where
  ra : j.terrain.x 1 = startPC
  packet : regs j.terrain 10 = regs j.terrain 2 + 76
  address : regs j.terrain 9 + 12 = Work.src s f 6
  stable : ∀ u n, run p σ code (Field.steps j.heights.length) j.terrain = some u →
    project u rom = some (0x40104bce,n) →
    load32 s.mem (Work.src s f 6) = load32 n (Work.src s f 6)

theorem frame_score {f} (frame : ReturnFrame j rom s f) : j.score = some (Work.word s f 6) := by
  obtain ⟨route,u,n,model,start,store,word⟩ := trip_store j frame.ra frame.packet rom
  rw [frame.address] at word
  rw [model.result,Work.word,frame.stable _ _ start store,word]

theorem listed_score (frame : ReturnFrame j rom s true)
    (h : Work.Ranges p s true) (copied : Work.Stored p σ code s t true stop)
    (kept : Work.Remains s t true m) :
    j.score = some (field (Work.capture m) (Work.count s).toNat).score := by
  rw [Work.listed h copied kept]
  exact frame_score frame

theorem destination_score (frame : ReturnFrame j rom s false)
    (h : Work.Ranges p s false) (copied : Work.Stored p σ code s t false stop)
    (kept : Work.Remains s t false m) : j.score = some (load32 (Work.capture m) (920+24)) := by
  rw [Work.destination h copied kept]
  exact frame_score frame
end GlideRV.Bridge.Glue.Score
