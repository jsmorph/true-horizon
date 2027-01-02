import rv32.glide.SweepReplay
import rv32.glide.PanelReplay
import rv32.glide.RelayReplay
import rv32.glide.PortReplay
import rv32.glide.Ballot
import rv32.glide.Survey
import rv32.glide.Performance
import rv32.glide.Through
open P4 GlideRV

def word (s : String) : IO W := do
  let some v := s.toNat? | throw (IO.userError s!"bad word {s}")
  unless v < 2^32 do throw (IO.userError "word out of range")
  return UInt32.ofNat v

def ranges : List (W × Array W) :=
  Ports.images ++
  (Dwell.functionPC,(Dwell.unpack Dwell.appBytes).toArray) ::
  (Bridge.Aircraft.address,(Dwell.unpack Bridge.Aircraft.image).toArray) ::
  (Bridge.Rank.address,(Dwell.unpack Bridge.Rank.image).toArray) ::
  (Bridge.Choose.address,(Dwell.unpack Bridge.Choose.image).toArray) ::
  (Bridge.Grid.address,(Dwell.unpack Bridge.Grid.image).toArray) ::
  (Bridge.Field.address,(Dwell.unpack Bridge.Field.image).toArray) ::
  (Bridge.Ray.address,(Dwell.unpack Bridge.Ray.image).toArray) ::
  (Bridge.address,(Dwell.unpack Bridge.image).toArray) ::
    images.map (fun (_,a,b) => (a,(Dwell.unpack b).toArray))

def linkedCode (pc : W) : Option W := do
  guard (pc % 4 == 0)
  ranges.findSome? fun (a,xs) => xs[(pc-a).toNat/4]?

def packetRun (name : String) (row : List String) (index : Nat) : IO String := do
  let xs := (← row.mapM word).toArray
  let (addr,inputs,size,stack,fuel) := match name with
    | "flight" => (Bridge.Aircraft.address,11,15,32,Bridge.Aircraft.steps)
    | "rank" => (Bridge.Rank.address,4,6,16,Bridge.Rank.steps)
    | "choose" => (Bridge.Choose.address,49,53,32,Bridge.Choose.steps (xs.size-53))
    | "grid" => (Bridge.Grid.address,5,18,16,Bridge.Grid.steps)
    | "field" => (Bridge.Field.address,7,9,16,Bridge.Field.steps (xs.size-9))
    | _ => (Bridge.Ray.address,5,6,16,Bridge.Ray.steps (xs.size-6))
  unless xs.size ≥ size && (["ray","field","choose"].contains name || xs.size == size) do throw (IO.userError "bad packet")
  if name == "choose" && (xs[0]!.toNat != xs.size-53 || xs.size > 65 || xs[1]! > xs[0]!) then
    throw (IO.userError "bad choice table")
  let base : W := if xs.size == size then 0 else 0x9000
  let bytes := 4*(xs.size-size)
  -- Use the subobject addresses required by PathMemory and Shared.
  let packet : W := if name == "ray" || name == "field" then 0x4000+48 else 0x4000
  let sp : W := 0x8000
  let ra : W := if index%2 == 0 then 0x40001002 else 0x40001004
  let s : State := {
    pc := addr
    regs := fun j => if j.val == 0 then ra else if j.val == 1 then sp else
      if j.val == 9 then packet else if j.val == 10 then base else 0x7160ffee + UInt32.ofNat (index+j.val)
    mem := fun a =>
      let i := (a-packet).toNat
      let j := (a-base).toNat
      if i < 4*inputs || (name == "choose" && i/4 == 50) then (xs[i/4]! >>> UInt32.ofNat (i%4*8)).toUInt8
      else if j < bytes then (xs[size+j/4]! >>> UInt32.ofNat (j%4*8)).toUInt8 else 0xef
    trace := []
    reads := 5 }
  let normal := fun a => (a-packet).toNat < 4*size || (a-base).toNat < bytes ||
    (sp-UInt32.ofNat stack ≤ a && a < sp)
  let some t := run ⟨normal,fun _ => false⟩ (fun _ => 0) linkedCode fuel s
    | throw (IO.userError s!"{name} stopped at {index}")
  unless t.pc == ra && t.reads == 5 && t.trace.isEmpty do
    throw (IO.userError s!"{name} did not return cleanly at {index}")
  for j in [:32] do
    if !caller j && regs s j != regs t j then
      throw (IO.userError s!"{name} clobbered x{j} at {index}")
  for j in [:size] do
    unless load32 t.mem (packet+UInt32.ofNat (4*j)) == xs[j]! do
      throw (IO.userError s!"{name} word {j} differs at {index}")
  for j in [:xs.size-size] do
    unless load32 t.mem (base+UInt32.ofNat (4*j)) == xs[size+j]! do
      throw (IO.userError s!"{name} overwrote a sample at {index}")
  return name

def notify (row : List String) (index : Nat) : IO String := do
  let packet : W := 0x4000+196
  let sp : W := 0x8000
  let panel : W := 0x3c00
  let xs := (← row.mapM word).toArray
  unless xs.size == 36 do throw (IO.userError "bad notify frame")
  let normal := fun a => (packet ≤ a && a < packet+52) || (sp-48 ≤ a && a < sp) ||
    (Board.B ≤ a && a < Board.B+8216)
  let cell := Board.cell Board.B (Board.key xs[0]!)
  let init : W → UInt8 := fun a =>
    let i := (a-packet).toNat
    if i < 52 then (xs[2+i/4]! >>> UInt32.ofNat (i%4*8)).toUInt8 else 0xab
  let m := store32 (store32 (store32 (store32 init (Board.B+12) xs[28]!) (Board.B+16)
    xs[29]!) (Board.B+20) xs[30]!) cell xs[31]!
  let s : State := {
    pc := Bridge.address
    regs := fun j => if j.val == 1 then sp else if j.val == 9 then panel else
      if j.val == 10 then packet else 0x71c0ffee + UInt32.ofNat (index+j.val)
    mem := m
    trace := []
    reads := 9 }
  let some t := run ⟨normal,fun _ => false⟩ (fun _ => 0) linkedCode Bridge.steps s
    | throw (IO.userError s!"notify stopped at row {index}")
  unless t.pc == Dwell.functionPC && t.x 2 == sp-32 && t.x 10 == panel && t.x 11 == xs[2]! &&
      t.x 12 == xs[0]! && t.x 13 == xs[1]! && t.reads == 9 && t.trace.isEmpty do
    throw (IO.userError s!"notify registers differ at {index}")
  let mut u := t
  for _ in [:67] do
    if [Board.p53,Board.p54,Board.p55,Board.p56].contains u.pc then break
    let some x := step ⟨normal,fun _ => false⟩ (fun _ => 0) linkedCode u
      | throw (IO.userError s!"dispatch stopped at {u.pc}")
    u := x
  unless u.pc == Board.destination xs[35]! && Board.read u.mem 0 == xs[0]! &&
      Board.read u.mem 4 == xs[2]! && Board.read u.mem 8 == xs[35]! && Board.read u.mem 12 == xs[2]! &&
      Board.read u.mem 16 == xs[32]! && Board.read u.mem 20 == xs[33]! &&
      load32 u.mem cell == xs[34]! && u.reads == 9 && u.trace.isEmpty do
    throw (IO.userError s!"linked dispatch differs from WAMR at {index}")
  for j in [:13] do
    let addr := packet+UInt32.ofNat (4*j)
    unless load32 t.mem addr == xs[15+j]! && load32 u.mem addr == xs[15+j]! do
      throw (IO.userError s!"notify word {j} differs at {index}")
  return "notify"

def replay (line : String) (index : Nat) : IO String := do
  let name :: a :: b :: args := line.trimAscii.toString.splitOn " "
    | throw (IO.userError s!"malformed row {index}")
  if Ports.names.contains name then return ← Ports.check linkedCode name (← (a::b::args).mapM word).toArray index
  if ["flight","grid","field","ray","rank","choose"].contains name then return ← packetRun name (a::b::args) index
  if name == "notify" then return ← notify (a::b::args) index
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
  let scalar := ["nearest","forward","permit","start", "smooth", "eligible","plan","horizonEnd","priority"].contains name
  unless t.pc == ra && t.x 10 == expected && (scalar || t.x 11 == high) do
    throw (IO.userError s!"row {index} {line} produced {t.x 10} {t.x 11} pc {t.pc}")
  return name

def main : IO Unit := do
  RelayReplay.check
  RelayReplay.returns
  PanelReplay.check linkedCode
  GeoReplay.check
  ListedReplay.check
  GuardReplay.check
  CommitReplay.check
  ClampReplay.check
  SpanReplay.check
  SweepReplay.check linkedCode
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
  let frames := (names.filter (· == "notify")).size
  let flights := (names.filter (· == "flight")).size
  unless flights > 0 do throw (IO.userError "missing flight replays")
  unless frames > 0 do throw (IO.userError "missing controller replays")
  let mut packets := 0
  for kind in ["grid","field","ray","rank","choose"] ++ Ports.names do
    let k := (names.filter (· == kind)).size
    unless k > 0 do throw (IO.userError s!"missing {kind} replays")
    packets := packets + k
    IO.println s!"{k} linked {kind} packets agree"
  IO.println s!"{names.size-frames-flights-packets} calls agree with the host reference"
  IO.println s!"{flights} linked flight packets agree after {Bridge.Aircraft.steps} instructions each"
  IO.println s!"{frames} linked controller frames agree through dispatch ({Bridge.steps} steps to entry)"
