import rv32.glide.FlightTimeCopy
import rv32.glide.WorkerPathCall
import rv32.glide.RelayReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
namespace FlightTimeReplay

def sp := RelayReplay.sp-288
def packet := sp+108
def pool := RelayReplay.pool
def nativeRanges : List (W × Array W) :=
  (Aircraft.address,(Dwell.unpack Aircraft.image).toArray) ::
    images.map (fun (_,a,b) => (a,(Dwell.unpack b).toArray))
def nativeCode (pc : W) : Option W :=
  if pc%4 != 0 then none else nativeRanges.findSome? fun (a,xs) => xs[(pc-a).toNat/4]?
def code (pc : W) : Option W :=
  nativeCode pc <|> PathReturn.image pc <|> WorkerTime.image pc <|> WorkerReturn.image pc <|> PathCall.image pc
def platform : Platform := ⟨fun a => RelayReplay.platform.normal a || (a-(sp-32)).toNat < 528 ||
  [WorkerTime.ten.pc,WorkerTime.one.pc,WorkerTime.hour.pc,WorkerTime.infinity.pc].any
    (fun k => (a-k).toNat < 4),fun _ => false⟩

def initial (xs : Array W) (listed : Bool) (i : Nat) (distance : W) : State := Id.run do
  let field := RelayReplay.sp+WorkerReturn.fieldOffset listed
  let mut mem := fun a => RelayReplay.serial (UInt32.ofNat i) a
  for j in [:11] do mem := store32 mem (packet+4*UInt32.ofNat j) xs[j]!
  for (loc,val) in [(sp+44,distance),(sp+72,field),(sp+76,WorkerTime.entry),
      (sp+280,pool),(sp+284,Flow.returnPC listed),(field+24,0xace01234),
      (pool+412,UInt32.ofNat (if listed then i%12 else 12)),
      (WorkerTime.ten.pc,0x41200000),(WorkerTime.one.pc,0x3f800000),
      (WorkerTime.hour.pc,0x45610000),(WorkerTime.infinity.pc,0x7f800000)] do
    mem := store32 mem loc val
  return ((((RelayReplay.task mem Aircraft.address).setX 1 PathReturn.accepted).setX 2 sp).setX 8 packet).setX 10 packet

def check : IO Unit := do
  let stdin ← IO.getStdin
  let mut rows := 0
  let mut traces := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let parts := line.trimAscii.toString.splitOn " "
    if parts.head? != some "flight" then continue
    let some words := parts.tail.mapM String.toNat?
      | throw (IO.userError "bad flight replay row")
    let xs := words.toArray.map UInt32.ofNat
    unless xs.size == 15 do throw (IO.userError "bad flight row size")
    for listed in [true,false] do
      for distance in [0x3f800000,0x40a00000,0x7fc00000] do
        let s := initial xs listed rows distance
        let some u := run platform (fun _ => 0) code Aircraft.steps s
          | throw (IO.userError "native flight trap")
        for j in [:15] do
          unless load32 u.mem (packet+4*UInt32.ofNat j) == xs[j]! do
            throw (IO.userError "flight packet WAMR disagreement")
        let some t := PathReturn.acceptedRun platform code ⟨u,⟨fun _ => 0xabcdef01,false⟩⟩
          | throw (IO.userError "path return trap")
        unless t.cpu.pc == WorkerTime.entry && t.cpu.x 2 == sp+80 &&
            t.cpu.x 8 == RelayReplay.sp+WorkerReturn.fieldOffset listed &&
            t.fp.reg 8 == distance && WorkerTime.ground t == xs[11]! do
          throw (IO.userError "path ground-speed handoff")
        let some q := WorkerReturn.timeThenReturn platform code t
          | throw (IO.userError "worker time or return trap")
        let v ← RelayReplay.untilPC q.cpu (Flow.copyEnd listed)
        let field := pool+if listed then 416+UInt32.ofNat (40*(rows%12)) else 920
        unless load32 v.mem (field+24) == 0xace01234 &&
               load32 v.mem (field+28) == WorkerTime.seconds distance xs[11]! &&
               load32 v.mem (pool+412) == UInt32.ofNat (if listed then rows%12+1 else 12) do
          throw (IO.userError "flight to copy disagreement")
        -- Exercise the four actual worker instructions which call Ask::path.
        let caller : WorkerTime.M := ⟨{t.cpu with pc := PathCall.entry},t.fp⟩
        let some entered := PathCall.run code 4 caller | throw (IO.userError "path call trap")
        unless entered.cpu.pc == PathCall.target && entered.cpu.x 1 == WorkerTime.entry &&
            entered.cpu.x 10 == caller.cpu.x 2+28 && entered.cpu.x 11 == caller.cpu.x 9 &&
            entered.fp.reg 10 == caller.fp.reg 18 do
          throw (IO.userError "path call ABI")
        traces := traces+1
    rows := rows+1
  unless rows == 125 && traces == 750 do throw (IO.userError "flight to copy trace count")
  IO.println s!"{rows} WAMR flight packets and {traces} linked native/path/time/return/copy traces passed"

end FlightTimeReplay

def main := FlightTimeReplay.check
