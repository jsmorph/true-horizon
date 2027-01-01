import rv32.glide.Programs
open P4
namespace GlideRV.Stream

-- Standard RV32 ABI. The last two arguments are the word count and
-- the base of a read-only array. Each iteration loads one word into t6.
structure Loop where
  start : body
  step : body
  finish : body

def bump : body := [⟨.addi,17,17,4⟩, ⟨.addi,16,16,4095⟩]
def get : Instr := .lw 31 17 0

def branch (back : Bool) (delta : Nat) : Instr :=
  let i := if back then (8192-delta) else delta
  let b := if back then Instr.bne else Instr.beq
  b 16 0 (field 2 (i/4096)) (field 64 (i/32)) (field 16 (i/2)) (field 2 (i/2048))

def enter (l : Loop) := branch false (4*(l.step.length+5))
def again (l : Loop) := branch true (4*(l.step.length+3))
def instructions (l : Loop) : List Instr :=
  l.start.map Op.instr ++ [enter l,get] ++ (l.step ++ bump).map Op.instr ++
    [again l] ++ l.finish.map Op.instr ++ [ret]

def input (r : Regs) (w : W) : Regs := fun j => if j%32 = 31 then w else r j
def cycle (l : Loop) (r : Regs) (w : W) := evaluate (l.step ++ bump) (input r w)
def compute (l : Loop) (r : Regs) (xs : List W) :=
  evaluate l.finish (xs.foldl (cycle l) (evaluate l.start r))
def steps (l : Loop) (n : Nat) :=
  l.start.length + 1 + n * (l.step.length+4) + (l.finish.length+1)

def mv (d a : Nat) : Op := ⟨.addi,d,a,0⟩
def lt (d a b : Nat) : Op := ⟨.lt,d,a,b⟩
def plus (d a b : Nat) : Op := ⟨.add,d,a,b⟩
def sub (d a b : Nat) : Op := ⟨.sub,d,a,b⟩
def mul (d a b : Nat) : Op := ⟨.mul,d,a,b⟩
def rev (d : Nat) : body := [⟨.addi,31,0,1⟩,sub d 31 d]
def cap (d a b tmp flag : Nat) := [lt flag a b] ++ choose d tmp flag a b

-- a0 = start code, a1 = rate, a2 = reserve, a3 = stride, a4 = initial margin.
-- t0 tracks distance, a4:a5 track the result. Invalid ground is 20000001.
def init (ray : Bool) : body :=
  li 5 20 ++ [mul 10 10 5] ++ li 5 2000000000 ++ [plus 10 10 5,plus 11 11 11,mv 5 0] ++
  (if ray then [mv 14 0] ++ li 15 1 else [mv 15 0])

-- t2 = biased remaining height, t3 = margin before reserve, t4 = full
-- reserve, t5 = en-route reserve, t1 = known.
def clearance : body :=
  [plus 5 5 13, mul 6 5 11,sub 7 10 6] ++ li 6 20 ++
  [mul 6 31 6, sub 28 7 6] ++ li 6 20000001 ++ [lt 6 31 6] ++
  li 29 2000 ++ cap 29 5 29 30 31 ++ [mul 29 29 12] ++
  li 30 600000 ++ [lt 31 30 29,sub 30 30 29,mul 30 30 31,plus 30 29 30]

def rayUpdate : body :=
  [mul 15 15 6] ++ li 6 2130272000 ++ [lt 6 7 6] ++ rev 6 ++
  [mul 15 15 6] ++ li 6 2000000000 ++ [plus 30 30 6,plus 29 29 6,lt 30 28 30] ++ rev 30 ++
  [mul 15 15 30,lt 29 28 29] ++ rev 29 ++ [mul 29 29 15] ++ choose 14 30 29 5 14

def fieldUpdate : body :=
  [sub 28 28 30,mul 28 28 6,lt 29 28 14] ++ choose 14 30 29 28 14 ++ choose 15 30 29 5 15

def finish : body := [mv 10 14,mv 11 15]
def rayScan : Loop := ⟨init true,clearance ++ rayUpdate,finish⟩
def fieldScan : Loop := ⟨init false,clearance ++ fieldUpdate,finish⟩
def loops : List (String × Loop) := [("rayScan",rayScan),("fieldScan",fieldScan)]
end GlideRV.Stream
