import rv32.glide.Calls
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 1700000

-- Code maps each instruction start to the zero-extended instruction.
-- Six RVC operations used by the caller. Reject reserved forms and hints.
inductive Short where
  | mv (d s : Fin 32)
  | add (d s : Fin 32)
  | li (d : Fin 32) (k : Fin 64)
  | andi (d : Fin 8) (k : Fin 64)
  | lui (d : Fin 32) (k : Fin 64)
  | addi (d : Fin 32) (k : Fin 64)
  deriving DecidableEq

def short (w : W) : Option Short :=
  let n := w.toNat
  let d := field 32 (n/128)
  let s := field 32 (n/4)
  let k := field 64 ((n/4096%2)*32+s.val)
  if n ≥ 65536 then none
  else if n%4 = 2 ∧ d ≠ 0 ∧ s ≠ 0 ∧ n/4096 = 8 then some (.mv d s)
  else if n%4 = 2 ∧ d ≠ 0 ∧ s ≠ 0 ∧ n/4096 = 9 then some (.add d s)
  else if n%4 = 1 ∧ d ≠ 0 ∧ n/8192 = 2 then some (.li d k)
  else if n%4 = 1 ∧ n/8192 = 4 ∧ n/1024%4 = 2 then some (.andi (field 8 (n/128)) k)
  else if n%4 = 1 ∧ n/8192 = 3 ∧ d ≠ 0 ∧ d ≠ 2 ∧ k ≠ 0 then some (.lui d k)
  else if n%4 = 1 ∧ n/8192 = 0 ∧ d ≠ 0 ∧ k ≠ 0 then some (.addi d k)
  else none

def Short.eval (op : Short) (t : State) : State :=
  let put (d : Fin 32) (x : W) := {t.setX d x with pc := t.pc + 2}
  match op with
  | .mv d s => put d (t.x s)
  | .add d s => put d (t.x d + t.x s)
  | .li d k => put d (sext 6 k.val)
  | .lui d k => put d (sext 6 k.val <<< 12)
  | .addi d k => put d (t.x d + sext 6 k.val)
  | .andi d k =>
    let i := field 32 (8+d.val)
    put i (t.x i &&& sext 6 k.val)

-- RV32C C.LWSP uses bits 3:2, 12, 6:4 for unsigned offset bits
-- 7:6, 5, 4:2 respectively. An encoding with rd = x0 is reserved.
def stackOp (w : W) : Option (Fin 32 × W) :=
  let n := w.toNat
  let d := field 32 (n/128)
  if n/8192 = 2 ∧ n%4 = 2 ∧ d ≠ 0 then
    some (d,UInt32.ofNat (n/4%4*64 + n/4096%2*32 + n/16%8*4))
  else none

def stackStep (s : State) (d : Fin 32) (k : W) :=
  {s.setX d (load32 s.mem (s.x 2 + k)) with pc := s.pc + 2}

-- Ordinary runs use the existing P4 semantics. A short step must fetch
-- and decode in the same code map and continue at the next halfword.
inductive Path (p : Platform) (σ : Nat → W) (code : Code) : State → State → Prop where
  | full {s t n} : run p σ code n s = some t → Path p σ code s t
  | half {s i} : (code s.pc).bind short = some i → Path p σ code s (Short.eval i s)
  | stack {s d k} : (code s.pc).bind stackOp = some (d,k) →
      Stream.Readable p (s.x 2 + k) → Path p σ code s (stackStep s d k)
  | join {s t u} : Path p σ code s t → Path p σ code t u → Path p σ code s u

theorem single {p σ code s t} (h : step p σ code s = some t) : Path p σ code s t :=
  .full (n := 1) (by rw [run,h];rfl)

structure Slice where
  pc : W
  app : List UInt8
  elf : List UInt8

def Slice.word (b : Slice) := (Dwell.unpack (b.app ++ [0,0])).head?
def Slice.loaded (b : Slice) (code : Code) := code b.pc = b.word
def Slice.ok (b : Slice) (n : Nat) := b.pc % 2 == 0 && b.app.length == n && b.app == b.elf

def here (a : Site) (code : Code) := code a.pc = (Dwell.unpack a.app).head?

structure Pairing where
  post : Site
  move : Slice
  arg : Slice
  vote : Site

structure Forward where
  watch : Site
  guard : Slice
  move : Slice
  arg : Slice
  alert : Site

end GlideRV.Bridge.Glue
