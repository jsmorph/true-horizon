import rv32.glide.ListedRun
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Signed magnitude order on non-NaNs, equating both zero encodings.
def mag (x : W) := x.toNat % 2^31
def nan (x : W) : Bool := decide (0x7f800000 < mag x)
def ordered (x : W) : Int := if x < 0x80000000 then ↑(mag x) else -↑(mag x)
def lt32 (x y : W) := !nan x && !nan y && decide (ordered x < ordered y)

theorem threshold (x : W) : lt32 0xc7afc800 x = visibleHeight x := by
  apply Bool.eq_iff_iff.mpr
  have elim (a : W) : nan a = false ↔ ¬2139095040 < mag a := by simp [nan]
  simp only [lt32,visibleHeight,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',elim,decide_eq_true_eq]
  simp only [ordered,mag,UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,UInt32.reduceToNat]
  have bound := UInt32.toNat_lt x
  split <;> split <;> omega

structure FP where
  reg : Fin 32 → W
  invalid : Bool

structure Machine where
  cpu : State
  fp : FP

inductive Op' where
  | plain (i : Geo.I)
  | flw (d a : Fin 32) (k : W)
  | less (d a b : Fin 32)
  | sb (v a : Fin 32) (k : W)
  deriving DecidableEq

def decodeOp (w : W) : Option Op' := do
  let n := w.toNat
  let d := P4.field 32 (n/128)
  let a := P4.field 32 (n/32768)
  let b := P4.field 32 (n/1048576)
  if n%128 = 7 && n/4096%8 = 2 then return .flw d a (sext 12 (n/1048576))
  if n%128 = 83 && n/4096%8 = 1 && n/33554432 = 80 then return .less d a b
  if n%128 = 35 && n/4096%8 = 0 then return .sb b a (sext 12 (n/33554432*32+d.val))
  return .plain (← Geo.decodeI w)

def storeByte (m : Bytes) (a v : W) : Bytes := fun loc => if loc = a then v.toUInt8 else m loc

theorem byte (m : Bytes) (a v : W) : storeByte m a v = patch m a v 1 := by
  funext loc
  by_cases eq : loc = a
  · simp [storeByte,patch,eq]
  · have ne : ¬(loc-a).toNat < 1 := by
      intro lt
      have z : loc-a = 0 := UInt32.toNat_inj.mp (by simp only [UInt32.reduceToNat];omega)
      apply eq
      rw [←UInt32.sub_add_cancel loc a,z,UInt32.zero_add]
    simp only [storeByte,patch,ite_eq_right ne,ite_eq_right eq]

def effect (p : Platform) (σ : Nat → W) (s : State) (f : FP) : Op' → Option Machine
  | .plain i => (Geo.executeI p σ s i).map fun t => ⟨t,f⟩
  | .flw d a k =>
    (loadWord p σ s (s.x a+k)).map fun (v,t) =>
      ⟨{t with pc := s.pc+4},{f with reg := fun i => if i = d then v else f.reg i}⟩
  | .less d a b =>
    let x := f.reg a
    let y := f.reg b
    some ⟨next s d (if lt32 x y then 1 else 0),{f with invalid := f.invalid || nan x || nan y}⟩
  | .sb v a k =>
    let loc := s.x a+k
    if p.normal loc && !p.device loc then
      some ⟨{s with pc := s.pc+4, mem := storeByte s.mem loc (s.x v)},f⟩
    else none

def tick (p : Platform) (σ : Nat → W) (code : Code) (q : Machine) :=
  ((code q.cpu.pc).bind decodeOp).bind (effect p σ q.cpu q.fp)

def run (p : Platform) (σ : Nat → W) (code : Code) : Nat → Machine → Option Machine
  | 0,q => some q
  | n+1,q => (tick p σ code q).bind (run p σ code n)

def Steps (p : Platform) (σ : Nat → W) (code : Code) (q v : Machine) (n : Nat) :=
  run p σ code n q = some v

theorem Steps.join {a b c : Machine} {n k : Nat} (h : Steps p σ code a b n)
    (j : Steps p σ code b c k) : Steps p σ code a c (n+k) := by
  unfold Steps at *
  induction n generalizing a with
  | zero => rw [Nat.zero_add];cases Option.some.inj h;exact j
  | succ n ih =>
    rw [run] at h
    rw [Nat.succ_add,run]
    cases e : tick p σ code a with
    | none => rw [e] at h;contradiction
    | some v => rw [e] at h;exact ih h

end GlideRV.Bridge.Glue.Flow.Guard
