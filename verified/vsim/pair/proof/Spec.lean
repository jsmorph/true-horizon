import vsim.proof.Logic

open P4 GlideRV
namespace VSIM.Pair

-- One instance is bound to a receiver and boot under one fixed time mapping.
structure Key where
  week : W
  tow : W
  deriving DecidableEq
structure Bag where
  hasP : W
  pvt : W
  hasC : W
  cov : W
  bad : W
  deriving DecidableEq
structure Slot where
  live : W
  key : Key
  t : Time
  bag : Bag
  closed : W
  deliver : W
  deriving DecidableEq
inductive Side where | a | b deriving DecidableEq

def index : Side → Nat | .a => 12 | .b => 24
def time (x : Words) (i : Nat) : Time := ⟨x i, x (i+1)⟩
def readSlot (x : Words) (s : Side) : Slot :=
  let i := index s
  ⟨x i,⟨x (i+1),x (i+2)⟩,time x (i+3),⟨x (i+5),x (i+6),x (i+7),x (i+8),x (i+9)⟩,
    x (i+10),x (i+11)⟩
def Slot.words (s : Slot) : List W :=
  [s.live,s.key.week,s.key.tow,s.t.lo,s.t.hi,s.bag.hasP,s.bag.pvt,s.bag.hasC,
   s.bag.cov,s.bag.bad,s.closed,s.deliver]
def empty : Bag := ⟨0,0,0,0,0⟩
def vacant : Slot := ⟨0,⟨0,0⟩,⟨0,0⟩,empty,0,0⟩
def init (x : Words) : List W :=
  [0,0,x 37,x 38,0,0,0,0,0,0,0,0] ++ vacant.words ++ vacant.words ++ [0]

def now (x : Words) := time x 42
def key (x : Words) : Key := ⟨x 40,x 41⟩
def high (x : Words) : Key := ⟨x 5,x 6⟩
def mine (x : Words) := x 37 == x 2 && x 38 == x 3
def arm (x : Words) := x 39 == 1
def part (x : Words) := x 39 == 2 || x 39 == 3
def mark (x : Words) := x 39 == 4
def before (a b : Key) :=
  decide (a.week < b.week) || (a.week == b.week && decide (a.tow < b.tow))
def future (x : Words) := !(x 4 == 1) || before (high x) (key x)
def increasing (x : Words) := !(x 4 == 1) || (time x 7).earlier (now x)
def seen (x : Words) := x 9 == 1
def stale (x : Words) := seen x && !(time x 10).earlier (now x)
def busy (x : Words) (s : Side) := (readSlot x s).live == 1
def hit (x : Words) (s : Side) :=
  let k := (readSlot x s).key
  busy x s && (key x).week == k.week && (key x).tow == k.tow
def late (x : Words) (s : Side) := ((readSlot x s).t.plus 250000).earlier (now x)
def found (x : Words) := hit x .a || hit x .b

-- Faults take precedence over admission and closure. A full context is
-- quarantined without overwriting either pending epoch.
def overflow (x : Words) := arm x && busy x .a && busy x .b
def order (x : Words) :=
  arm x && (!future x || !increasing x || stale x || ((now x).plus 250000).earlier (now x))
def regress (x : Words) := mark x && seen x && (now x).earlier (time x 10)
def breach (x : Words) := part x && stale x
def unarmed (x : Words) := part x && !found x && future x
def invalid (x : Words) :=
  !(arm x || part x || mark x) || ((arm x || part x) && !decide (x 41 < 604800000))
def lock (x : Words) :=
  !(x 36 == 0) || (mine x && (overflow x || order x || regress x || breach x || unarmed x || invalid x))
def ok (x : Words) := mine x && !lock x
def opened (x : Words) := ok x && arm x
def advanceMark (x : Words) := ok x && mark x
def ignored (x : Words) :=
  part x && (!found x || (hit x .a && late x .a) || (hit x .b && late x .b))
def reasons (x : Words) :=
  flag (lock x) ||| flag (mine x && overflow x)*2 ||| flag (mine x && order x)*4 |||
    flag (mine x && regress x)*8 ||| flag (mine x && breach x)*16 |||
    flag (mine x && unarmed x)*32 ||| flag (ok x && ignored x)*64 |||
    flag (!mine x)*128 ||| flag (mine x && invalid x)*256
def alloc (x : Words) (s : Side) :=
  opened x && match s with | .a => !busy x .a | .b => busy x .a
def finish (x : Words) (s : Side) :=
  advanceMark x && busy x s && !(now x).earlier ((readSlot x s).t.plus 250000)
def record (x : Words) (s : Side) := ok x && part x && hit x s && !late x s

-- The first occurrence of each kind and a permanent rejection bit suffice.
-- Record zero is valid. Presence is always a separate flag.
def ingest (b : Bag) (use early valid isP : Bool) (id : W) : Bag :=
  let p := b.hasP == 1
  let c := b.hasC == 1
  let bad := use && (early || !valid || (isP && p) || (!isP && c))
  let takeP := use && !early && isP && !p
  let takeC := use && !early && !isP && !c
  ⟨if takeP then 1 else b.hasP,if takeP then id else b.pvt,
   if takeC then 1 else b.hasC,if takeC then id else b.cov,if bad then 1 else b.bad⟩
def nextBag (x : Words) (s : Side) :=
  let z := readSlot x s
  ingest z.bag (record x s) ((now x).earlier z.t) (x 44 == 1) (x 39 == 2) (x 45)
def accepted (b : Bag) := b.hasP == 1 && b.hasC == 1 && b.bad == 0
def chooseT (f : Bool) (t u : Time) : Time :=
  ⟨if f then t.lo else u.lo, if f then t.hi else u.hi⟩
def chooseK (f : Bool) (t u : Key) : Key :=
  ⟨if f then t.week else u.week, if f then t.tow else u.tow⟩
def chooseBag (f : Bool) (b : Bag) : Bag :=
  ⟨if f then 0 else b.hasP,if f then 0 else b.pvt,if f then 0 else b.hasC,
   if f then 0 else b.cov,if f then 0 else b.bad⟩
def update (x : Words) (s : Side) : Slot :=
  let z := readSlot x s
  let a := alloc x s
  let f := finish x s
  ⟨if a then 1 else if f then 0 else z.live,
   chooseK a (key x) z.key,chooseT a (now x) z.t,chooseBag a (nextBag x s),
   flag f,flag (f && z.bag.hasP == 1 && z.bag.hasC == 1 && z.bag.bad == 0)⟩
def transition (x : Words) : List W :=
  let a := update x .a
  let b := update x .b
  let h := chooseK (opened x) (key x) (high x)
  let t := chooseT (opened x) (now x) (time x 7)
  let w := chooseT (advanceMark x) (now x) (time x 10)
  [a.deliver ||| b.deliver * 2,reasons x,x 2,x 3,if opened x then 1 else x 4,
   h.week,h.tow,t.lo,t.hi,if advanceMark x then 1 else x 9,w.lo,w.hi] ++
   a.words ++ b.words ++ [flag (lock x)]

def outputs (x : Words) := (List.range 37).map x
def ResetRule (x y : Words) := outputs y = init x
def StepRule (x y : Words) := outputs y = transition x
end VSIM.Pair
