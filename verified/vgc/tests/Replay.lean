import vgc.proof.Linked
open P4 GlideRV

def word (s : String) : IO W := do
  let some v := s.toNat? | throw (IO.userError s!"Invalid word {s}")
  unless v < 2^32 do throw (IO.userError "Word out of range")
  return UInt32.ofNat v

def replay (line : String) (index : Nat) : IO String := do
  let name :: a :: b :: args := line.trimAscii.toString.splitOn " "
    | throw (IO.userError s!"Malformed row {index}")
  let some (_, addr, bytes) := VGC.images.find? (fun i => i.1 == name)
    | throw (IO.userError s!"Unknown routine {name}")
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
    throw (IO.userError "Bad array length")
  let ra : W := if index%2 == 0 then 0x10000002 else 0x10000004
  let initial : State := {
    pc := addr
    regs := fun j => if j.val == 0 then ra else
      if loop.isSome && j.val == 16 then UInt32.ofNat base else
      if 9 ≤ j.val && j.val < 9+xs.length then xs[j.val-9]! else 0x71c0ffee + UInt32.ofNat j.val
    mem := fun a =>
      let i := (a-UInt32.ofNat base).toNat
      if i/4 < n then (rows[i/4]! >>> UInt32.ofNat (i%4*8)).toUInt8 else 0xad
    trace := []
    reads := 5 }
  let platform : Platform := ⟨fun a => base ≤ a.toNat && a.toNat < base+4*n, fun _ => false⟩
  let some t := run platform (fun _ => 0) (fetch addr bytes) fuel initial
    | throw (IO.userError s!"RV32 stopped at row {index}: {name}")
  let scalar := ["nearest","forward","permit","start","smooth","eligible","plan","horizonEnd","priority"].contains name
  unless t.pc == ra && t.x 10 == expected && (scalar || t.x 11 == high) && t.reads == 5 && t.trace.isEmpty do
    throw (IO.userError s!"Row {index} {line} got {t.x 10} {t.x 11}; pc {t.pc}")
  for j in [:32] do
    if !caller j && regs initial j != regs t j then
      throw (IO.userError s!"{name} clobbered register {j}")
  for j in [:n] do
    unless load32 t.mem (UInt32.ofNat (base+4*j)) == rows[j]! do
      throw (IO.userError s!"{name} changed array word {j}")
  unless t.mem (UInt32.ofNat (base-1)) == 0xad && t.mem (UInt32.ofNat (base+4*n)) == 0xad do
    throw (IO.userError "Array canary changed")
  if loop.isSome && n > 0 then
    let denied : Platform := ⟨fun a => base ≤ a.toNat && a.toNat < base+4*n-4,fun _ => false⟩
    unless (run denied (fun _ => 0) (fetch addr bytes) fuel initial).isNone do
      throw (IO.userError "Read beyond mapped array did not fail")
  return name

def main : IO Unit := do
  let input ← IO.getStdin
  let mut counts : Std.HashMap String Nat := {}
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let name ← replay line (count+1)
    count := count+1
    counts := counts.insert name (counts.getD name 0 + 1)
  for (name, _, _) in VGC.images do
    let n := counts.getD name 0
    unless n > 0 do throw (IO.userError s!"Missing test for {name}")
    IO.println s!"{name}: {n}"
  IO.println s!"{count} independent reference rows agree"
