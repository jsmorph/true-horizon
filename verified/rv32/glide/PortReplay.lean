import rv32.glide.Ports
open P4 GlideRV GlideRV.Bridge
namespace Ports

def images : List (W × Array W) :=
  [(Publish.pc,(Dwell.unpack Publish.image).toArray),(Take.pc,(Dwell.unpack Take.image).toArray),
   (Target.pc,(Dwell.unpack Target.image).toArray),(Fill.pc,(Dwell.unpack Fill.image).toArray)]

def names := ["publish","take","target","fill"]

-- Stop on return. A trap, an early return through a different address,
-- or a runaway loop fails the replay. The caller retains all saved registers.
def check (code : Code) (name : String) (xs : Array W) (index : Nat) : IO String := do
  let fill := name == "fill"
  let target := name == "target"
  let (pc,len,words) := if fill then (Fill.pc,115,74)
    else if target then (Target.pc,5,13)
    else if name == "take" then (Take.pc,4,1) else (Publish.pc,4,1)
  unless xs.size == len do throw (IO.userError s!"bad {name} row {index}")
  let ra : W := if index%2 == 0 then 0x40001002 else 0x40001004
  let out : W := 0x4000
  let fields : W := 0x9000
  let sp : W := 0x8000
  let n := if fill && xs[0]! ≤ 12 then xs[0]!.toNat else 0
  let bytes := if fill then 4+40*n else if target then 28 else 0
  let data := fun i =>
    if !fill || i == 0 then xs[0]!
    else
      let j := i-1
      let k := 6+4*(j/10)
      match j%10 with
      | 0 => xs[k]!
      | 6 => xs[k+1]!
      | 8 => xs[k+2]!
      | 9 => xs[k+3]!
      | _ => 0x87654321
  let mem := fun a : W =>
    let i := (a-fields).toNat
    let w : W := if i < bytes then data (i/4) else if fill || target then 0xf1234567 else xs[0]!
    (w >>> UInt32.ofNat ((a.toNat%4)*8)).toUInt8
  let s : State := {
    pc
    regs := fun j => if j.val == 0 then ra else if j.val == 1 then sp else if j.val == 9 then out
      else if j.val == 10 then (if fill || target then fields else xs[1]!)
      else if (fill && j.val ≥ 11 && j.val ≤ 15) || (target && j.val == 11) then xs[j.val-10]!
      else 0x07ff0000+UInt32.ofNat (index+j.val)
    mem
    trace := []
    reads := 11 }
  let normal := fun a => (a-out).toNat < 4*words || (a-fields).toNat < bytes ||
    (fill && sp-96 ≤ a && a < sp)
  let mut t := s
  for _ in [:3000] do
    if t.pc == ra then break
    let some u := step ⟨normal,fun _ => false⟩ (fun _ => 0) code t
      | throw (IO.userError s!"{name} stopped at {t.pc}, row {index}")
    t := u
  unless t.pc == ra && t.trace.isEmpty && t.reads == 11 do throw (IO.userError "invalid port return")
  for i in [:32] do
    if !caller i && regs s i != regs t i then throw (IO.userError s!"{name} clobbered x{i}")
  unless fill || regs t 10 == xs[2]! do throw (IO.userError s!"{name} return at {index}")
  for i in [:words] do
    let expected : W := if fill then
        if i < 49 then xs[54+i]! else if i ≥ 62 then xs[103+i-62]! else 0xf1234567
      else if target then
        if i == 1 then xs[3]! else if i == 4 then xs[4]! else 0xf1234567
      else xs[3]!
    unless load32 t.mem (out+UInt32.ofNat (4*i)) == expected do
      throw (IO.userError s!"{name} word {i} differs at row {index}")
  for i in [:bytes] do
    let a := fields+UInt32.ofNat i
    unless t.mem a == s.mem a do throw (IO.userError s!"{name} changed published data")
  return name
end Ports
