import rv32.glide.Double
import rv32.glide.FullUpdate
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def subAddress : W := 0x4fc008ac
def lessAddress : W := 0x4fc008a0
def constant : W := 0x401e0270

def fromRegs (s : State) (n : Nat) : Pair := ⟨regs s n,regs s (n+1)⟩
def readPair (m : Bytes) (a : W) : Pair := ⟨load32 m a,load32 m (a+4)⟩

-- The separate ROM is not part of the app image. Its caller-visible
-- footprint has no RAM or device effects. Caller-saved registers other
-- than the result may change arbitrarily on every return.
structure ROM where
  sub : Pair → Pair → Pair
  compare : Pair → Pair → W
  trash : State → Nat → W

def Arithmetic (lib : ROM) : Prop :=
  (∀ x y, Rounded x y (lib.sub x y)) ∧
  (∀ x : Pair, x.hi < 0x80000000 →
    (0x80000000 ≤ lib.compare x tolerance ↔ x.key < tolerance.key))

def answer (lib : ROM) (a b : Pair) := lib.compare (lib.sub a b).positive tolerance

theorem comparison {lib : ROM} (h : Arithmetic lib) (a b : Pair) :
    0x80000000 ≤ answer lib a b ↔ Near a b := by
  have abs := positive_image (lib.sub a b)
  exact (h.2 _ abs.2).trans ((iff_of_eq (congrArg (· < tolerance.key) abs.1)).trans
    (midpoint (h.1 a b)))

def clobber (lib : ROM) (s : State) : State :=
  {s with pc := s.x 1, regs := fun i =>
    if caller (i.val+1) || i.val == 0 then lib.trash s (i.val+1) else s.regs i}

def difference (lib : ROM) (s : State) :=
  let v := lib.sub (fromRegs s 10) (fromRegs s 12)
  ((clobber lib s).setX 10 v.lo).setX 11 v.hi

def compareReturn (lib : ROM) (s : State) :=
  (clobber lib s).setX 10 (lib.compare (fromRegs s 10) (fromRegs s 12))

inductive I where
  | full (i : Instr)
  | half (i : Short)
  | stack (d : Fin 32) (k : W)
  | save (d : Fin 32) (k : W)
  | lbu (d a : Fin 32) (k : W)
  deriving DecidableEq

def decodeI (w : W) : Option I := do
  let n := w.toNat
  if n%4 = 3 then
    if n%128 = 3 && n/4096%8 = 4 then
      return .lbu (P4.field 32 (n/128)) (P4.field 32 (n/32768)) (sext 12 (n/1048576))
    return .full (← decode w)
  guard (n < 65536)
  if n%4 = 2 && n/8192 = 6 then
    return .save (P4.field 32 (n/4)) (UInt32.ofNat (n/128%4*64 + n/512%16*4))
  if let some (d,k) := stackOp w then return .stack d k
  return .half (← short w)

def saveAt (s : State) (d : Fin 32) (k : W) :=
  {s with pc := s.pc+2,mem := store32 s.mem (s.x 2+k) (s.x d)}

def executeI (p : Platform) (σ : Nat → W) (s : State) : I → Option State
  | .full i => exec p σ i s
  | .half i => some (i.eval s)
  | .stack d k => (loadWord p σ s (s.x 2+k)).map fun (v,t) => {t.setX d v with pc := s.pc+2}
  | .save d k => (storeWord p s (s.x 2+k) (s.x d)).map fun t => {t with pc := s.pc+2}
  | .lbu d a k =>
    let loc := s.x a+k
    if p.normal loc && !p.device loc then some (next s d (s.mem loc).toUInt32) else none

def tick (p : Platform) (σ : Nat → W) (c : Code) (lib : ROM) (s : State) : Option State :=
  if s.pc = subAddress then some (difference lib s)
  else if s.pc = lessAddress then some (compareReturn lib s)
  else ((c s.pc).bind decodeI).bind (executeI p σ s)

def runN (p : Platform) (σ : Nat → W) (c : Code) (lib : ROM) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (tick p σ c lib s).bind (runN p σ c lib n)

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}
    {n k : Nat} {i : I}

def Steps (p : Platform) (σ : Nat → W) (code : Code) (lib : ROM) (s t : State) (n : Nat) :=
  runN p σ code lib n s = some t

theorem Steps.join (a : Steps p σ code lib s t n) (b : Steps p σ code lib t u k) :
    Steps p σ code lib s u (n+k) := by
  unfold Steps at *
  induction n generalizing s with
  | zero => rw [Nat.zero_add];cases Option.some.inj a;exact b
  | succ n ih =>
    rw [runN] at a
    rw [Nat.succ_add,runN]
    cases e : tick p σ code lib s with
    | none => rw [e] at a;contradiction
    | some v => rw [e] at a;exact ih a

theorem singleI (site : s.pc ≠ subAddress ∧ s.pc ≠ lessAddress)
    (op : (code s.pc).bind decodeI = some i) (out : executeI p σ s i = some t) :
    Steps p σ code lib s t 1 := by
  rw [Steps,runN,tick,ite_eq_right site.1,ite_eq_right site.2,op,Option.bind_some,out];rfl

theorem full_step {op : Instr} (pc : s.pc ≠ subAddress ∧ s.pc ≠ lessAddress)
    (dec : (code s.pc).bind decode = some op) (view : (code s.pc).bind decodeI = some (.full op)) :
    tick p σ code lib s = step p σ code s := by
  rw [tick,ite_eq_right pc.1,ite_eq_right pc.2,view,one dec]
  rfl

theorem signed (a : W) : (sint 0 ≤ sint a) ↔ a < 0x80000000 := by
  have h := UInt32.toNat_lt a
  simp only [sint,UInt32.reduceToNat,UInt32.lt_iff_toNat_lt]
  split <;> split <;> omega

end GlideRV.Bridge.Glue.Flow.Geo
