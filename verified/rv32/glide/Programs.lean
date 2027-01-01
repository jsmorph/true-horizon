import rv32.glide.Run
open P4
namespace GlideRV

-- Each function is a leaf using the integer RV32 ABI. Inputs start at
-- a0 (x10), results occupy a0 and optionally a1. x5–7 and x28–31 are scratch.
abbrev body := List Op
def li (rd k : Nat) : body :=
  if k < 2048 then [⟨.addi, rd, 0, k⟩]
  else [⟨.lui, rd, (k+2048)/4096, 0⟩, ⟨.addi, rd, rd, k%4096⟩]

-- Select x when b=1 and y otherwise. tmp cannot alias the inputs.
def choose (rd tmp b x y : Nat) : body :=
  [⟨.sub,tmp,x,y⟩, ⟨.mul,tmp,tmp,b⟩, ⟨.add,rd,y,tmp⟩]

-- Signed north/east wind and signed bearing cosine/sine, two dot products.
def project : body :=
  [⟨.mul,5,10,12⟩, ⟨.mul,6,11,13⟩, ⟨.mul,7,11,12⟩, ⟨.mul,28,10,13⟩,
   ⟨.add,10,5,6⟩, ⟨.sub,11,7,28⟩]

-- v, cross, forward, head, tail, ratio. Check both sides of the
-- integer square-root certificate. Return ft/NM and ground speed.
def wind : body :=
  li 5 1 ++
  [⟨.lt,6,11,10⟩, ⟨.mul,7,11,11⟩, ⟨.mul,28,10,10⟩,
   ⟨.mul,29,12,12⟩, ⟨.add,29,29,7⟩, ⟨.lt,30,28,29⟩,
   ⟨.sub,30,5,30⟩, ⟨.mul,6,6,30⟩,
   ⟨.addi,29,12,1⟩, ⟨.mul,29,29,29⟩, ⟨.add,29,29,7⟩,
   ⟨.lt,30,28,29⟩, ⟨.mul,6,6,30⟩,
   ⟨.add,7,12,14⟩, ⟨.lt,28,13,7⟩, ⟨.mul,6,6,28⟩, ⟨.sub,7,7,13⟩] ++
  li 28 50 ++
  [⟨.mul,28,28,7⟩, ⟨.lt,28,10,28⟩, ⟨.mul,6,6,28⟩, ⟨.mul,11,7,6⟩,
   ⟨.mul,29,15,11⟩] ++ li 30 607612 ++
  [⟨.mul,30,30,10⟩, ⟨.add,30,30,29⟩, ⟨.sub,30,30,5⟩, ⟨.div,30,30,29⟩,
   ⟨.mul,10,30,6⟩]

-- Whole-knot TAS, slower initial speed, absolute turn, ratio. Divide
-- the first product before multiplying again to fit the turn into RV32.
def costs : body :=
  li 5 3569 ++ li 6 10000 ++
  [⟨.mul,5,5,12⟩, ⟨.mul,5,5,10⟩, ⟨.div,7,5,6⟩, ⟨.rem,28,5,6⟩,
   ⟨.mul,7,7,10⟩, ⟨.mul,28,28,10⟩, ⟨.add,28,28,6⟩, ⟨.addi,28,28,4095⟩,
   ⟨.div,28,28,6⟩, ⟨.add,7,7,28⟩, ⟨.add,7,7,13⟩, ⟨.addi,7,7,4095⟩,
   ⟨.mul,5,10,10⟩, ⟨.mul,6,11,11⟩, ⟨.sub,5,5,6⟩, ⟨.div,10,7,13⟩] ++
  li 6 44271 ++ li 7 1000000 ++
  [⟨.mul,5,5,6⟩, ⟨.add,5,5,7⟩, ⟨.addi,5,5,4095⟩, ⟨.div,11,5,7⟩]

-- Biased altitude in hundredths, turn and speed costs in whole feet.
def start : body :=
  li 5 100 ++ [⟨.add,6,11,12⟩, ⟨.mul,6,6,5⟩, ⟨.sub,10,10,6⟩]

-- Biased start, whole rate, milli-NM, biased ground, whole reserve,
-- field flag, known flag. Output in 1/2000 ft biased by two billion.
def point : body :=
  li 5 20 ++ li 6 2000 ++
  [⟨.mul,7,10,5⟩, ⟨.mul,13,13,5⟩, ⟨.lt,28,12,6⟩] ++
  choose 6 29 28 12 6 ++
  [⟨.mul,6,6,14⟩, ⟨.mul,11,12,11⟩, ⟨.add,11,11,11⟩, ⟨.add,13,13,11⟩] ++
  li 5 600000 ++ li 31 1 ++
  [⟨.lt,28,5,6⟩, ⟨.sub,15,31,15⟩, ⟨.mul,28,28,15⟩] ++
  choose 30 29 28 5 6 ++
  [⟨.add,30,13,30⟩, ⟨.add,6,13,6⟩] ++
  li 5 2000000000 ++ [⟨.add,5,5,7⟩, ⟨.sub,10,5,30⟩] ++
  li 5 130272000 ++
  [⟨.add,5,5,11⟩, ⟨.lt,5,7,5⟩, ⟨.sub,5,31,5⟩,
   ⟨.lt,28,7,30⟩, ⟨.sub,28,31,28⟩, ⟨.mul,5,5,28⟩,
   ⟨.lt,28,7,6⟩, ⟨.addi,29,0,2⟩, ⟨.sub,28,29,28⟩, ⟨.mul,5,5,28⟩,
   ⟨.addi,29,0,3⟩] ++ choose 11 30 16 5 29

-- Retain the first witness to the tightest margin. Each pair is (margin, distance).
def limit : body :=
  [⟨.lt,5,12,10⟩] ++ choose 10 6 5 12 10 ++ choose 11 6 5 13 11

-- Tag, distance and prior reach. Stop at a blocker or a coverage gap.
def advance : body :=
  li 5 2 ++ li 6 3 ++
  [⟨.lt,7,10,6⟩, ⟨.lt,6,0,10⟩, ⟨.lt,5,10,5⟩, ⟨.sub,5,7,5⟩,
   ⟨.lt,28,12,11⟩, ⟨.mul,5,5,28⟩] ++ choose 10 29 5 11 12 ++
  [⟨.mul,11,6,7⟩]

def smooth : body :=
  li 5 4 ++
  [⟨.add,6,10,11⟩, ⟨.add,6,6,11⟩, ⟨.add,6,6,12⟩, ⟨.div,6,6,5⟩,
   ⟨.lt,5,6,11⟩] ++ choose 10 7 5 6 11

-- Raw airport or 65535, biased alternate margin, biased smoothed
-- current margin, tight flag. Both margins use the point scale.
def eligible : body :=
  li 28 2200000001 ++ [⟨.lt,28,12,28⟩, ⟨.mul,13,13,28⟩] ++
  li 5 2000000000 ++ li 6 1000000 ++ li 7 1 ++
  [⟨.add,12,12,6⟩, ⟨.lt,5,11,5⟩, ⟨.sub,5,7,5⟩, ⟨.lt,6,11,12⟩,
   ⟨.sub,6,7,6⟩, ⟨.mul,5,5,6⟩, ⟨.mul,5,5,13⟩] ++
  li 6 65535 ++ choose 10 7 5 10 6

def programs : List (String × body) :=
  [("project",project), ("wind",wind), ("costs",costs), ("start",start),
   ("point",point), ("limit",limit), ("advance",advance), ("smooth",smooth),
   ("eligible",eligible)]
end GlideRV
