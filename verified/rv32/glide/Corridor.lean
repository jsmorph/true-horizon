import rv32.glide.Remember
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

-- Compute a tree of possible writes. Both successors of every branch
-- are included, even when one is infeasible for the actual operands.
-- Inputs are independently decoded application/ELF bytes.
inductive Event where
  | panel (offset : W) (size : Nat)
  | stack (offset : W) (size : Nat)
  | stats (offset : W) (size : Nat)
  | external (target : W)
  deriving DecidableEq, Repr

def counterBase : W := 0x4ff26ae8
def micros : W := 0x40123186
def shadowCall : W := 0x40102d7a
def start : W := 0x40104192
def stop : W := 0x401042ae

-- Non-call code cannot change the stack pointer, panel base, held
-- result, designated field or clock. Track x15 until it is no longer
-- a known pointer to the comparison statistics.
def dead (d : Nat) := ![2,9,18,20,27].contains d

structure Analysis where
  a5 : Option W
  rev : List (W × Event)

def inspect (s : Analysis) (atOp : W × Op) : Option Analysis := do
  let (pc,op) := atOp
  let add (e : Event) := {s with rev := (pc,e)::s.rev}
  let forget (d : Nat) := if d == 15 then {s with a5 := none} else s
  match op with
  | .same => return s
  | .other d | .sum d _ _ | .load d _ _ _ =>
    guard (dead d)
    return forget d
  | .add d b k =>
    guard (dead d)
    if d != 15 then return s
    let a := if b == 0 then some k else if b == 15 then s.a5.map (·+k) else none
    return {s with a5 := a}
  | .put _ b k n =>
    if b == 27 then return add (.panel k n)
    if b == 2 then return add (.stack k n)
    guard (b == 15 && s.a5 == some counterBase)
    return add (.stats k n)
  | .call dest =>
    guard (dest == micros || dest == shadowCall)
    return {add (.external dest) with a5 := none}
  | _ => none

inductive Tree where
  | finish
  | write (pc : W) (e : Event) (rest : Tree)
  | fork (pc : W) (left right : Tree)
  deriving Repr

-- Each block is a subrange of a linked slice. Its last instruction
-- can branch. A jump or branch elsewhere fails the inspection.
structure Block where
  region : Slice
  first : W
  last : W
  stats : Bool

def Block.bytes (b : Block) : Option Slice := do
  let i := (b.first-b.region.pc).toNat
  let n := (b.last-b.first).toNat
  guard (0 < n && i+n ≤ b.region.app.length && b.region.ok b.region.app.length)
  return ⟨b.first,(b.region.app.drop i).take n,(b.region.elf.drop i).take n⟩

-- Successor blocks are built first. A missing target, cycle, or
-- absent pointer fact on a required edge rejects the entire graph.
abbrev Table := List (W × Bool × Tree)
def edge (t : Table) (pc : W) (s : Analysis) : Option Tree := do
  let (_,stats,next) ← t.find? (·.1 == pc)
  guard (!stats || s.a5 == some counterBase)
  return next

def prepend (b : Block) (t : Table) : Option Table := do
  let ops ← listing (← b.bytes)
  let (pc,last) ← ops.getLast?
  let init : Analysis := ⟨if b.stats then some counterBase else none,[]⟩
  let prior ← ops.dropLast.foldlM inspect init
  let (s,next) ← match last with
    | .test _ _ _ to => do
      pure (prior,Tree.fork pc (← edge t to prior) (← edge t b.last prior))
    | .jump to => do pure (prior,← edge t to prior)
    | _ => do
      let s ← inspect prior (pc,last)
      pure (s,← edge t b.last s)
  let tree := s.rev.foldl (fun r pair => Tree.write pair.1 pair.2 r) next
  return (b.first,b.stats,tree)::t

def blocks : List Block :=
  [⟨shadow,0x40104192,0x401041b2,false⟩,
   ⟨shadow,0x401041b2,0x401041c4,false⟩,
   ⟨shadow,0x401041c4,0x401041d8,false⟩,
   ⟨statistics,0x401041d8,0x401041ea,false⟩,
   ⟨statistics,0x401041ea,0x401041ec,true⟩,
   ⟨statistics,0x401041ec,0x40104200,true⟩,
   ⟨statistics,0x40104200,0x40104228,true⟩,
   ⟨resetShadow,0x40104750,0x40104806,true⟩,
   ⟨compareField,0x40104228,0x4010422c,true⟩,
   ⟨compareField,0x4010422c,0x40104234,true⟩,
   ⟨compareField,0x40104234,0x4010424e,true⟩,
   ⟨missing,0x40104948,0x40104954,true⟩,
   ⟨mismatch,0x4010495e,0x40104966,true⟩,
   ⟨hasField,0x40104806,0x4010480a,false⟩,
   ⟨hasField,0x4010480a,0x40104824,false⟩,
   ⟨hasField,0x40104824,0x4010482a,false⟩,
   ⟨showField,0x4010424e,0x401042ae,false⟩]

def graph : Option Tree := do
  let t ← blocks.reverse.foldlM (fun t b => prepend b t) [(stop,false,Tree.finish)]
  edge t start ⟨none,[]⟩

def allowed : Event → Bool
  | .panel k n => (392 ≤ k.toNat && k.toNat+n ≤ 427) ||
                    (1252 ≤ k.toNat && k.toNat+n ≤ 1296)
  | .stack k n => k == 16 && n == 4
  | .stats k n => k.toNat+n ≤ 44
  | .external dest => dest == micros || dest == shadowCall

def safe : Tree → Bool
  | .finish => true
  | .write _ e rest => allowed e && safe rest
  | .fork _ l r => safe l && safe r

def routes : Tree → Nat
  | .finish => 1
  | .write _ _ t => routes t
  | .fork _ l r => routes l + routes r

def checkGraph := graph.map (fun t => (safe t, routes t))
end GlideRV.Bridge.Glue.Flow

namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000

theorem graph_image : checkGraph = some (true,44) := by decide +kernel

theorem checked : ∃ t, graph = some t ∧ safe t = true ∧ routes t = 44 := by
  have h := graph_image
  unfold checkGraph at h
  obtain ⟨t,eq,pair⟩ := Option.map_eq_some_iff.mp h
  exact ⟨t,eq,(Prod.mk.inj pair).1,(Prod.mk.inj pair).2⟩
end GlideRV.Bridge.Glue.Flow
