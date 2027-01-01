import rv32.glide.Linked
open P4 GlideRV

def word (s : String) : IO W := do
  let some v := s.toNat? | throw (IO.userError s!"bad word {s}")
  unless v < 2^32 do throw (IO.userError "word out of range")
  return UInt32.ofNat v

def replay (line : String) (index : Nat) : IO String := do
  let name :: a :: b :: args := line.trimAscii.toString.splitOn " "
    | throw (IO.userError s!"malformed row {index}")
  let some (_, addr, bytes) := images.find? (fun i => i.1 == name)
    | throw (IO.userError s!"no such leaf {name}")
  let expected ← word a
  let high ← word b
  let xs ← args.mapM word
  let loop := (Stream.loops ++ [("bestScan",bestScan)]).lookup name
  let rows := (xs.drop 7).toArray
  let base := 0x4000
  let n := rows.size
  let fuel := match loop with
    | some l => Stream.steps l n
    | none => bytes.length/4
  if loop.isSome && (xs.length < 7 || xs[6]!.toNat != n) then
    throw (IO.userError "bad array length")
  let ra : W := if index%2 = 0 then 0x40001002 else 0x40001004
  let initial : State := {
    pc := addr
    regs := fun j => if j.val = 0 then ra else
      if loop.isSome && j.val = 16 then UInt32.ofNat base else
      if 9 ≤ j.val && j.val < 9+xs.length then xs[j.val-9]! else 0x71c0ffee
    mem := fun a =>
      let i := a.toNat-base
      if i/4 < n then (rows[i/4]! >>> UInt32.ofNat (i%4*8)).toUInt8 else 0
    trace := []
    reads := 0 }
  let some t := run ⟨fun a => base ≤ a.toNat && a.toNat < base+4*n, fun _ => false⟩ (fun _ => 0)
       (fetch addr bytes) fuel initial
    | throw (IO.userError s!"RV32 stopped at row {index}")
  let scalar := ["start", "smooth", "eligible","plan","horizonEnd","priority"].contains name
  unless t.pc == ra && t.x 10 == expected && (scalar || t.x 11 == high) do
    throw (IO.userError s!"row {index} {line} produced {t.x 10} {t.x 11} pc {t.pc}")
  return name

def main : IO Unit := do
  let input ← IO.getStdin
  let mut names := #[]
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    names := names.push (← replay line (names.size+1))
  for (name,_,_) in images do
    let count := (names.filter (· == name)).size
    unless count > 0 do throw (IO.userError s!"missing {name} calls")
    IO.println s!"{name}: {count}"
  IO.println s!"{names.size} calls agree with the host reference"
