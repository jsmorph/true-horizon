import vsim.proof.Logic

open P4 GlideRV
namespace VSIM.Selection

def invalid (x : Words) :=
  x 25 == 0 || x 26 == 0 || x 27 == 0 || x 27 == x 26 ||
  x 28 == 0 || x 28 == x 26 || x 28 == x 27 ||
  x 29 == 0 || x 29 == x 26 || x 29 == x 27 || x 29 == x 28 ||
  x 30 == 0 || x 30 == x 26 || x 30 == x 27 || x 30 == x 28 || x 30 == x 29

def initial (x : Words) : List W :=
  [0,flag (invalid x),0,0,0,0,flag (invalid x),x 25,0,0,0,
   x 26,x 27,x 28,x 29,x 30,0,0,0,0,0,0,0,0,0]

def time (x : Words) (i : Nat) : Time := ⟨x i,x (i+1)⟩
def now (x : Words) := time x 27
def basis (x : Words) := x 30
def lock (x : Words) :=
  !(x 6 == 0) || !(x 25 == x 7) || x 26 == 0 || !(x 26 == x 8 + 1) ||
  (now x).earlier (time x 9) || !(x 29 == 1) || !decide (basis x < 4)
def missed (x : Words) :=
  let due := (time x 9).plus 500000
  !due.earlier (time x 9) && due.earlier (now x) && !(x 8 == 0)

-- Slot i = 0 (preferred) or 1 (backup). Gyro and acceleration are
-- separate per source. Aiding is deliberately a shared dependency.
def base (i : Nat) := 31 + 9*i
def epoch (x : Words) (i : Nat) := x (base i)
def repair (x : Words) (i : Nat) := x (base i + 1)
def mode (x : Words) (i : Nat) := x (base i + 3)
def high (x : Words) (i : Nat) := x (16+i)
def alive (x : Words) (i : Nat) := x (18+i) == 1
def newer (x : Words) (i : Nat) := decide (high x i < epoch x i)
def aligned (x : Words) (i : Nat) :=
  (newer x i && repair x i == 1) ||
  (alive x i && epoch x i == high x i && repair x i == 0 && !missed x)
def bundle (x : Words) (i : Nat) :=
  if mode x i == 2 then x (base i+4) else x (base i+2)

-- Verdict, binding, event kind and evaluation time of a VSIM use query.
def port (d : Nat) := 49+5*d
def role (d : Nat) : Nat := match d with
  | 0 => 11 | 1 => 12 | 3 => 13 | 4 => 14 | _ => 15
def dep (x : Words) (d : Nat) :=
  let j := port d
  x j == 1 && x (j+1) == x (role d) && x (j+2) == 3 &&
    x (j+3) == x 27 && x (j+4) == x 28
def receipts (x : Words) (i : Nat) :=
  dep x (3*i) && dep x (3*i+1) && (!(mode x i == 2) || dep x (3*i+2))
def isolated (x : Words) (i : Nat) := basis x == UInt32.ofNat (2+i)
def trained (x : Words) (i : Nat) :=
  !lock x && !isolated x i && aligned x i && receipts x i &&
    decide (mode x i < 3) && !(bundle x i == 0)

structure Bounds where
  lo : W
  hi : W

def bounds (x : Words) (j : Nat) : Bounds := ⟨x j,x (j+1)⟩
def within (a : Bounds) (top width : W) :=
  !decide (a.hi < a.lo) && !decide (top < a.hi) && !decide (width < a.hi - a.lo)
def bank (x : Words) (i : Nat) := bounds x (base i+5)
def pitch (x : Words) (i : Nat) := bounds x (base i+7)
def narrow (x : Words) (i : Nat) :=
  within (bank x i) 36000 400 && within (pitch x i) 18000 200
def usable (x : Words) (i : Nat) := trained x i && narrow x i

-- Compare the nearest and farthest possible values, including all
-- uncertainty. The additions matter only on checked, bounded intervals.
def separated (a b : Bounds) (d : W) :=
  decide (a.hi + d < b.lo) || decide (b.hi + d < a.lo)
def exceeds (a b : Bounds) (d : W) :=
  decide (a.lo + d < b.hi) || decide (b.lo + d < a.hi)
def dual (x : Words) := usable x 0 && usable x 1
def far (x : Words) := dual x && basis x == 1 &&
  (separated (bank x 0) (bank x 1) 800 || separated (pitch x 0) (pitch x 1) 400)
def agrees (x : Words) := dual x && basis x == 1 &&
  !(exceeds (bank x 0) (bank x 1) 800 || exceeds (pitch x 0) (pitch x 1) 400)
def uncertain (x : Words) := dual x && !far x && !agrees x
def unresolved (x : Words) :=
  far x || uncertain x || (x 20 == 1 && !agrees x && decide (basis x < 2))

def backup (x : Words) := x 21 == 1
def comparing (x : Words) := backup x && agrees x
def carry (x : Words) := comparing x && x 22 == 1 && !newer x 0 && !newer x 1
def waiting (x : Words) :=
  let due := (time x 23).plus 3000000
  comparing x && !(carry x && !due.earlier (time x 23) && !(now x).earlier due)
def chooseA (x : Words) := usable x 0 && !unresolved x && !waiting x
def chooseB (x : Words) := usable x 1 && !unresolved x && !chooseA x
def chosen (x : Words) (f : Words → Nat → W) :=
  flag (chooseA x) * f x 0 + flag (chooseB x) * f x 1
def reasons (x : Words) :=
  flag (lock x) ||| flag (missed x)*2 ||| flag (!trained x 0)*4 ||| flag (!trained x 1)*8 |||
  flag (!narrow x 0)*16 ||| flag (!narrow x 1)*32 ||| flag (far x)*64 ||| flag (uncertain x)*128 |||
  flag (unresolved x)*256 ||| flag (waiting x)*512 ||| flag (basis x == 2)*1024 |||
  flag (basis x == 3)*2048 ||| flag (!dep x 0)*4096 ||| flag (!dep x 1)*8192 |||
  flag (!dep x 3)*16384 ||| flag (!dep x 4)*32768 ||| flag (mode x 0 == 2 && !dep x 2)*65536 |||
  flag (mode x 1 == 2 && !dep x 5)*131072

def raiseHigh (x : Words) (i : Nat) := if newer x i then epoch x i else high x i
def transition (x : Words) : List W :=
  [flag (chooseA x) ||| flag (chooseB x)*2,reasons x,chosen x bundle,chosen x epoch,chosen x mode,
   flag (agrees x) ||| flag (far x)*2 ||| flag (uncertain x)*4,flag (lock x),x 7,x 26,x 27,x 28,
   x 11,x 12,x 13,x 14,x 15,raiseHigh x 0,raiseHigh x 1,flag (trained x 0),flag (trained x 1),
   flag (unresolved x),flag (chooseB x || (backup x && !chooseA x)),flag (waiting x),
   if carry x then x 23 else x 27,if carry x then x 24 else x 28]

def outputs (x : Words) := (List.range 25).map x
def ResetRule (x y : Words) := outputs y = initial x
def StepRule (x y : Words) := outputs y = transition x
end VSIM.Selection
