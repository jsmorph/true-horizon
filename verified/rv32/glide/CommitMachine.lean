import rv32.glide.Resume
open P4
namespace GlideRV.Bridge.Glue.Flow.Commit
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Primary and alternate chooser writebacks use the same layout at
-- different offsets. One returns by JAL, the other by C.J.
def first (f : Bool) := if f then primarySave else alternateSave
def second (f : Bool) := if f then primaryTimer else alternateTimer
def atWord (f : Bool) (k : Nat) := P4.field 4096 ((packet f).toNat+k)
def entry (f : Bool) := (first f).pc
def other (f : Bool) := (second f).pc

def words (f : Bool) := (Geo.splitWords (entry f) (first f).app).getD [] ++
  (Geo.splitWords (other f) (second f).app).getD []
def image (f : Bool) : Code := fun pc => (words f).lookup pc
def Installed (f : Bool) (code : Code) := ∀ pc w, image f pc = some w → code pc = some w

inductive Inst where
  | base (op : Listed.Instr')
  | sh (v a : Fin 32) (k : W)
  deriving DecidableEq

def parse (w : W) : Option Inst := do
  let n := w.toNat
  if n%128 = 35 && n/4096%8 = 1 then
    return .sh (P4.field 32 (n/1048576)) (P4.field 32 (n/32768))
      (sext 12 (n/33554432*32+n/128%32))
  return .base (← Listed.parse w)

def branch1 (f : Bool) := if f then Instr.bne 15 0 0 46 4 1 else .bne 15 0 0 53 1 0
def branch2 (f : Bool) := if f then Instr.bne 15 14 1 17 12 0 else .bne 15 14 1 10 15 1
def stamp (f : Bool) := if f then Instr.sw 9 27 10 24 else .sw 9 27 39 0
def back (f : Bool) : Listed.Instr' :=
  if f then .regular (.full (.jal 0 1 280 0 255)) else .relative (stopPC f - (other f+18))

def schedule (f : Bool) : List (W × Inst) := [
  (entry f,.base (.regular (.full (.lw 14 27 (atWord f 136))))),
  (entry f+4,.base (.regular (.full (.lw 15 27 (atWord f 132))))),
  (entry f+8,.sh 14 27 (record f)),
  (entry f+12,.base (.regular (.full (branch1 f)))),
  (entry f+16,.base (.regular (.half (.li 15 63)))),
  (entry f+18,.sh 15 27 (record f+2)),
  (other f,.base (.regular (.full (.lw 13 27 (atWord f 140))))),
  (other f+4,.base (.regular (.half (.li 14 2)))),
  (other f+6,.sh 13 27 (record f+2)),
  (other f+10,.base (.regular (.full (branch2 f)))),
  (other f+14,.base (.regular (.full (stamp f)))),
  (other f+18,.base (back f))]

theorem linked (f : Bool) : (first f).ok 22 = true ∧ (second f).ok (if f then 22 else 20) = true ∧
    entry f = (gate f).vote.pc+4 ∧ entry f+22 = stopPC f ∧
    (words f).map Prod.fst = (schedule f).map Prod.fst ∧
    (schedule f).all (fun op => decide (((image f) op.1).bind parse = some op.2)) = true := by
  cases f <;> decide +kernel

def effect (p : Platform) (σ : Nat → W) (s : State) : Inst → Option State
  | .base i => Listed.effect p σ s i
  | .sh v a k =>
    let loc := s.x a+k
    if Listed.readHalf p loc then
      some {s with pc := s.pc+4, mem := patch s.mem loc (s.x v) 2}
    else none

def tick (p : Platform) (σ : Nat → W) (code : Code) (s : State) :=
  ((code s.pc).bind parse).bind (effect p σ s)

def run (p : Platform) (σ : Nat → W) (code : Code) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (tick p σ code s).bind (run p σ code n)

def Steps (p : Platform) (σ : Nat → W) (code : Code) (s t : State) (n : Nat) :=
  run p σ code n s = some t

theorem Steps.join {n k : Nat} (h : Steps p σ code s t n)
    (j : Steps p σ code t u k) : Steps p σ code s u (n+k) := by
  unfold Steps at *
  induction n generalizing s with
  | zero => rw [Nat.zero_add];cases Option.some.inj h;exact j
  | succ n ih =>
    rw [run] at h
    rw [Nat.succ_add,run]
    cases e : tick p σ code s with
    | none => rw [e] at h;contradiction
    | some v => rw [e] at h;exact ih h

variable {f : Bool} {pc : W}

theorem step {i : Inst} (inst : Installed f code) (pos : s.pc = pc)
    (op : (pc,i) ∈ schedule f) (out : effect p σ s i = some t) : Steps p σ code s t 1 := by
  have yes := List.all_eq_true.mp (linked f).2.2.2.2.2 _ op
  have dec : (image f pc).bind parse = some i := of_decide_eq_true yes
  have good : (code s.pc).bind parse = some i := by
    rw [pos]
    cases h : image f pc with
    | none => rw [h] at dec;contradiction
    | some w => rw [inst pc w h];rw [h] at dec;exact dec
  simp only [Steps,run,tick,good,Option.bind_some,out]

structure Access (p : Platform) (f : Bool) (a : W) : Prop where
  words : ∀ k : W, k = 136 ∨ k = 132 ∨ k = 140 ∨ k = 300 → Stream.Readable p (a+(packet f+k))
  ids : ∀ k : W, k = record f ∨ k = record f+2 → Listed.readHalf p (a+k)

end GlideRV.Bridge.Glue.Flow.Commit
