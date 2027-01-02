import rv32.glide.SpanDecode
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

abbrev M := Guard.Machine

-- The two external routines return at the JAL link address. They may
-- clobber caller registers and floating state. Their memory changes
-- obey Environment.change. No other branch or store consults Environment.
structure Calls where
  trash : M → Nat → W
  fp : M → Guard.FP

def enter (m : M) (dest : W) : M :=
  ⟨{m.cpu.setX 1 (m.cpu.pc+4) with pc := dest},m.fp⟩

def returned (c : Calls) (m : M) (dest : W) : State :=
  {m.cpu with regs := fun i =>
    if GlideRV.caller (i.val+1) || i.val == 0 then c.trash (enter m dest) (i.val+1)
    else m.cpu.regs i}

def Test.take (x y : W) : Test → Bool
  | .eq => x == y
  | .ne => x != y
  | .lt => decide (sint x < sint y)
  | .ge => decide (sint y ≤ sint x)
  | .geu => decide (y ≤ x)

def target (s : State) (w : W) : Action → W
  | .jump d => d
  | .branch mode a b d => if mode.take (s.x a) (s.x b) then d else s.pc+width w
  | _ => s.pc+width w

def Expr.eval (m : M) : Expr → W
  | .inc a k => m.cpu.x a+k
  | .add a b => m.cpu.x a+m.cpu.x b
  | .sub a b => m.cpu.x a-m.cpu.x b
  | .mul a b => m.cpu.x a*m.cpu.x b
  | .mask a b => m.cpu.x a &&& m.cpu.x b
  | .sltu a b => P4.flag (decide (m.cpu.x a < m.cpu.x b))
  | .sltiu a k => P4.flag (decide (m.cpu.x a < k))
  | .read a k n =>
    let loc := m.cpu.x a+k
    if n = 1 then (m.cpu.mem loc).toUInt32
    else if n = 2 then half m.cpu.mem loc else load32 m.cpu.mem loc
  | .le a b =>
    let x := m.fp.reg a
    let y := m.fp.reg b
    P4.flag (!Guard.nan x && !Guard.nan y && decide (Guard.ordered x ≤ Guard.ordered y))

def integer (c : Calls) (m : M) : Action → State
  | .assign d x => m.cpu.setX d (x.eval m)
  | .call dest => returned c m dest
  | _ => m.cpu

def floating (c : Calls) (m : M) : Action → Guard.FP
  | .assign _ (.le a b) =>
      {m.fp with invalid := m.fp.invalid || Guard.nan (m.fp.reg a) || Guard.nan (m.fp.reg b)}
  | .flw d a k => Clamp.put m.fp d (load32 m.cpu.mem (m.cpu.x a+k))
  | .move d a => Clamp.put m.fp d (m.cpu.x a)
  | .call dest => c.fp (enter m dest)
  | _ => m.fp

def memory (e : Environment) (s : State) : Action → Bytes
  | .put v a k n => patch s.mem (s.x a+k) (s.x v) n
  | .call dest => e.change (s.x 27) (s.x 2) s.pc s.mem (.external dest)
  | _ => s.mem

def execute (e : Environment) (c : Calls) (m : M) (w : W) (i : Action) : M :=
  ⟨{integer c m i with pc := target m.cpu w i, mem := memory e m.cpu i},floating c m i⟩

def normal (p : Platform) (a : W) (n : Nat) :=
  a.toNat % n == 0 && p.mapped a n && !(List.range n).any (fun j => p.device (a+UInt32.ofNat j))

def access (p : Platform) (s : State) : Action → Bool
  | .put _ a k n | .assign _ (.read a k n) => normal p (s.x a+k) n
  | .flw _ a k => normal p (s.x a+k) 4
  | _ => true

def tick (p : Platform) (code : Code) (e : Environment) (c : Calls) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let i ← parse m.cpu.pc w
  guard (access p m.cpu i)
  return execute e c m w i

def run (p : Platform) (code : Code) (e : Environment) (c : Calls) : Nat → M → Option M
  | 0,m => some m
  | n+1,m => (tick p code e c m).bind (run p code e c n)

-- A mapping requirement only for data accesses on reached prefixes.
def Mapped (p : Platform) (code : Code) (e : Environment) (c : Calls) (m : M) : Prop :=
  ∀ n, n < words.length → ∀ t w i, run p code e c n m = some t →
    t.cpu.pc ≠ stop → code t.cpu.pc = some w → parse t.cpu.pc w = some i →
    access p t.cpu i = true

end GlideRV.Bridge.Glue.Flow.Span
