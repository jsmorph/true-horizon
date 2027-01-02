import vsim.proof.Logic

open P4 GlideRV
namespace VSIM.Integrity

-- One serialized stream. The three clocks have independent origins.
def stamp (x : Words) (i : Nat) : Time := ⟨x i,x (i+1)⟩
def previous (x : Words) (i : Nat) := stamp x (5+2*i)
def current (x : Words) (i : Nat) := stamp x (24+2*i)
def lastTime (x : Words) := stamp x 12
def raw (x : Words) (i : Nat) := x (31+i)
def lastRaw (x : Words) (i : Nat) := x (14+i)
def counter (x : Words) (i : Nat) := x (17+i)
def past (a b : Time) (limit : W) :=
  !(a.plus limit).earlier a && (a.plus limit).earlier b
def valid (a b : Time) := a.earlier b && !past a b 1000000
def delta (x : Words) (i : Nat) := (current x i).lo - (previous x i).lo
def seen (x : Words) := x 4 == 1
def bounded (x : Words) (i : Nat) := valid (previous x i) (current x i)
def interval (x : Words) := seen x && !(bounded x 0 && bounded x 1 && bounded x 2)
def skew (x : Words) (i j : Nat) :=
  seen x && !interval x &&
    (decide (delta x i + 200 < delta x j) || decide (delta x j + 200 < delta x i))

def sample (x : Words) := x 22 == 1
def tick (x : Words) := x 22 == 2
def headerBad (x : Words) :=
  x 2 == 0 || !(x 21 == x 2) || !(sample x || tick x) || (sample x && x 30 == 0)
def malformed (x : Words) :=
  sample x && (!decide (raw x 0 < 65536) || !decide (raw x 1 < 65536) ||
               !decide (raw x 2 < 65536))
def missing (x : Words) := !(x 23 == 1)
def lock (x : Words) :=
  !(x 3 == 0) || headerBad x || malformed x || missing x || interval x ||
  skew x 0 1 || skew x 0 2 || skew x 1 2
def ok (x : Words) := !lock x
def prior (x : Words) := !(x 11 == 0)
def expired (x : Words) := ok x && prior x && past (lastTime x) (current x 0) 50000
def fresh (x : Words) := ok x && sample x && decide (x 11 < x 30)
def replay (x : Words) := ok x && sample x && !fresh x
def gap (x : Words) := fresh x && prior x && !(x 30 == x 11 + 1)
def contiguous (x : Words) := fresh x && prior x && !gap x && !expired x

-- A changed or discontinuous sample starts at zero comparisons. A tick or
-- replay never contributes an extra comparison or clears an existing count.
def clip (x : Words) (i : Nat) :=
  ok x && sample x && (raw x i == 0 || raw x i == 65535)
def same (x : Words) (i : Nat) := contiguous x && raw x i == lastRaw x i
def bump (w : W) := if decide (w < 100) then w+1 else 100
def count (x : Words) (i : Nat) :=
  if fresh x then (if same x i then bump (counter x i) else 0) else counter x i
def repeated (x : Words) (i : Nat) := fresh x && count x i == 100
def clean (x : Words) :=
  fresh x && !(clip x 0 || clip x 1 || clip x 2 ||
               repeated x 0 || repeated x 1 || repeated x 2)
def hold (x : Words) := ok x && tick x && !expired x
def ready (x : Words) := (hold x && x 0 == 1) || (clean x && contiguous x && x 20 == 1)
def seed (x : Words) := clean x || (hold x && x 20 == 1)
def reasons (x : Words) :=
  flag (lock x) ||| flag (headerBad x)*2 ||| flag (missing x)*4 ||| flag (interval x)*8 |||
  flag (skew x 0 1)*16 ||| flag (skew x 0 2)*32 ||| flag (skew x 1 2)*64 |||
  flag (replay x)*128 ||| flag (gap x)*256 ||| flag (expired x)*512 ||| flag (malformed x)*1024 |||
  flag (clip x 0)*2048 ||| flag (clip x 1)*4096 ||| flag (clip x 2)*8192 |||
  flag (repeated x 0)*16384 ||| flag (repeated x 1)*32768 ||| flag (repeated x 2)*65536 |||
  flag (ok x && !ready x)*131072

def initial (x : Words) : List W :=
  [0,flag (x 21 == 0),x 21,flag (x 21 == 0),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def save (x : Words) (i : Nat) := if ok x then x (24+i) else x (5+i)
def takeNew (x : Words) (a b : W) := if fresh x then a else b
def transition (x : Words) : List W :=
  [flag (ready x),reasons x,x 2,flag (lock x),if ok x then 1 else x 4,
   save x 0,save x 1,save x 2,save x 3,save x 4,save x 5,
   takeNew x (x 30) (x 11),takeNew x (x 24) (x 12),takeNew x (x 25) (x 13),
   takeNew x (x 31) (x 14),takeNew x (x 32) (x 15),takeNew x (x 33) (x 16),
   count x 0,count x 1,count x 2,flag (seed x)]

def outputs (x : Words) := (List.range 21).map x
def ResetRule (x y : Words) := outputs y = initial x
def StepRule (x y : Words) := outputs y = transition x
end VSIM.Integrity
