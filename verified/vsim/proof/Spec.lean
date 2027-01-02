import vsim.proof.Logic
open P4 GlideRV
namespace VSIM
-- The fixed test policy uses integer microseconds. Times are represented
-- as low and high limbs. Raw sensor and clock adapters remain external.
def stamp (x : Words) (i : Nat) : Time := ⟨x i,x (i+1)⟩
def selectT (b : Bool) (t f : Time) : Time :=
  ⟨if b then t.lo else f.lo, if b then t.hi else f.hi⟩
def minT (a b : Time) := selectT (a.earlier b) a b
def initial (x : Words) : List W := [0,0,x 18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

namespace Policy
def sample (x : Words) := x 19 == 1
def query (x : Words) := x 19 == 3
def identityOK (x : Words) :=
  x 2 == x 18 && !(x 2 == 0) && x 20 == x 3 + 1 && !(x 20 == 0)
def clockOK (x : Words) := x 23 == 1 && !(stamp x 21).earlier (stamp x 4)
def lock (x : Words) :=
  !(x 15 == 0) || !identityOK x || !clockOK x || !(sample x || x 19 == 2 || query x)
def live (x : Words) := x 24 == 1 && !lock x
def current (x : Words) :=
  let gap := (stamp x 7).plus 500000
  (x 14 == 1 || x 14 == 2) && (stamp x 21).earlier (stamp x 11) &&
   !gap.earlier (stamp x 7) && !gap.earlier (stamp x 21)
def running (x : Words) := current x && live x
def ordered (x : Words) :=
  decide (x 6 < x 25) && (x 6 == 0 || (stamp x 9).earlier (stamp x 26))
def deadline (x : Words) := minT ((stamp x 26).plus 1500000) (stamp x 32)
def dates (x : Words) :=
  let lo := stamp x 26
  let hi := stamp x 28
  let arrival := stamp x 30
  let width := lo.plus 50000
  !hi.earlier lo && !arrival.earlier hi && !(stamp x 21).earlier arrival &&
    !width.earlier lo && !width.earlier hi && !(lo.plus 1500000).earlier lo &&
    (stamp x 21).earlier (deadline x)
def accepted (x : Words) := sample x && live x && ordered x && dates x
def continuing (x : Words) := running x && x 25 == x 6+1
def ready (x : Words) :=
  let dwell := (stamp x 16).plus 200000
  continuing x && (!dwell.earlier (stamp x 16) && !(stamp x 26).earlier dwell)
def eligible (x : Words) := running x && x 14 == 2
def admit (x : Words) := accepted x && ready x
def retain (x : Words) := !sample x && running x
def receipt (x : Words) :=
  x 34 == x 2 && x 35 == x 13 && !(x 36 == 0) && !decide (x 6 < x 36) &&
    !(stamp x 21).earlier (stamp x 37) && (stamp x 21).earlier (stamp x 39)
def allow (x : Words) := admit x || (query x && eligible x && receipt x)
def generation (x : Words) : W :=
  if admit x then (if eligible x then x 13 else x 20) else if retain x then x 13 else 0
def mode (x : Words) : W :=
  if accepted x then (if ready x then 2 else 1) else if retain x then x 14 else 3
def reasons (x : Words) : W :=
  flag (lock x) ||| flag (!(x 24 == 1))*2 ||| flag (sample x && !ordered x)*4 |||
    flag (sample x && !dates x)*8 ||| flag (!sample x && !current x)*16 |||
    flag (mode x == 1)*32 ||| flag (query x && !receipt x)*64

def transition (x : Words) : List W :=
  let lo := selectT (accepted x) (stamp x 26) (stamp x 7)
  let hi := selectT (accepted x) (stamp x 28) (stamp x 9)
  let expiry := selectT (accepted x) (deadline x) (stamp x 11)
  let start := selectT (accepted x && !continuing x) (stamp x 28) (stamp x 16)
  [flag (allow x),reasons x,x 2,x 20,x 21,x 22,
   if sample x && decide (x 6 < x 25) then x 25 else x 6,
   lo.lo,lo.hi,hi.lo,hi.hi,expiry.lo,expiry.hi,generation x,mode x,flag (lock x),start.lo,start.hi]
end Policy
end VSIM
