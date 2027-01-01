import rv32.glide.Lookup
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

-- An independent instruction interpreter for the integer fieldOf
-- window. Addresses are relative to the result (x18 = 0) and the panel
-- (x27). The two objects must be disjoint. No floating comparison here.
structure File where
  a1 : W := 0
  a2 : W := 0
  a3 : W := 0
  a4 : W := 0
  a5 : W := 0
  s4 : W := 0

def File.get (s : File) : Nat → Option W
  | 0 | 18 => some 0
  | 11 => some s.a1
  | 12 => some s.a2
  | 13 => some s.a3
  | 14 => some s.a4
  | 15 => some s.a5
  | 20 => some s.s4
  | _ => none

def File.put (s : File) (v : W) : Nat → Option File
  | 11 => some {s with a1 := v}
  | 12 => some {s with a2 := v}
  | 13 => some {s with a3 := v}
  | 14 => some {s with a4 := v}
  | 15 => some {s with a5 := v}
  | 20 => some {s with s4 := v}
  | _ => none

def executeOp (r panel : Bytes) (pc : W) (s : File) (op : Op) : Option (Option W × File) := do
  let set (d : Nat) (v : W) := (s.put v d).map (none,·)
  match op with
  | .load d 27 k 2 => set d (half panel k)
  | .load d b k 4 => set d (load32 r ((← s.get b)+k))
  | .add d b k => set d ((← s.get b)+k)
  | .sum d a b => set d ((← s.get a)+(← s.get b))
  | .other 20 =>
    guard (pc == searchBlock.pc+48)
    let some w := (Dwell.unpack (searchBlock.app.drop 48)).head? | none
    let some (.mul d a b) := decode w | none
    set d.val ((← s.get a.val)*(← s.get b.val))
  | .jump dest => return (some dest,s)
  | .test mode a b dest =>
    let x ← s.get a
    let y ← s.get b
    let jump ← match mode with
      | 0 => some (x == y)
      | 1 => some (x != y)
      | 5 => some (decide ((y ^^^ 0x80000000) ≤ (x ^^^ 0x80000000)))
      | _ => none
    return (if jump then some dest else none,s)
  | _ => none

abbrev Listing := List (W × Op)

def searchRun (r panel : Bytes) (all : Listing) : Nat → Listing → File → Option (W × W)
  | 0,_,_ => none
  | _+1,[],_ => none
  | fuel+1,(pc,op)::rest,s => do
    let (to,t) ← executeOp r panel pc s op
    match to with
    | none => searchRun r panel all fuel rest t
    | some jump =>
      if jump == noTarget.pc || jump == judgeGate.pc then return (jump,t.s4)
      searchRun r panel all fuel (all.dropWhile (·.1 != jump)) t

def searchImage (r panel : Bytes) := do
  let ops ← listing searchBlock
  searchRun r panel ops 96 ops {}

def selected42 : Bytes := fun i => if i = 896 then 42 else 0

-- Re-run this particular counterexample from the byte decoder, including
-- the signed count branch and the final multiply. The result is x20 as
-- execution reaches FLT.S setup, before any invalid target is read.
theorem thirteenth : searchImage oversized selected42 = some (0x401040ea,896) := by
  decide +kernel
end GlideRV.Bridge.Glue.Flow
