import rv32.glide.PacketHeadCopy
import rv32.glide.WorkerPathCall
import rv32.glide.RelayReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
namespace PacketHeadReplay

def sp := RelayReplay.sp-288
def packet := sp+108
def pool := RelayReplay.pool
def nativeRanges : List (W × Array W) :=
  (Aircraft.address,(Dwell.unpack Aircraft.image).toArray) ::
    images.map (fun (_,a,b) => (a,(Dwell.unpack b).toArray))
def nativeCode (pc : W) : Option W :=
  if pc%4 != 0 then none else nativeRanges.findSome? fun (a,xs) => xs[(pc-a).toNat/4]?
def code (pc : W) : Option W :=
  nativeCode pc <|> PacketHead.image pc <|> PacketTail.image pc <|> PathReturn.image pc <|> WorkerTime.image pc <|> WorkerReturn.image pc <|> PathCall.image pc
def platform : Platform := ⟨fun a => RelayReplay.platform.normal a || (a-(sp-32)).toNat < 528 ||
  [WorkerTime.ten.pc,WorkerTime.one.pc,WorkerTime.hour.pc,WorkerTime.infinity.pc].any
    (fun k => (a-k).toNat < 4),fun _ => false⟩

def initial (_xs : Array W) (listed : Bool) (i : Nat) (distance : W) : State := Id.run do
  let field := RelayReplay.sp+WorkerReturn.fieldOffset listed
  let mut mem := fun a => RelayReplay.serial (UInt32.ofNat i) a
  for j in [:11] do mem := store32 mem (packet+4*UInt32.ofNat j) 0xffffffff
  for (loc,val) in [(sp+44,distance),(sp+72,field),(sp+76,WorkerTime.entry),
      (sp+280,pool),(sp+284,Flow.returnPC listed),(field+24,0xace01234),
      (pool+412,UInt32.ofNat (if listed then i%12 else 12)),
      (WorkerTime.ten.pc,0x41200000),(WorkerTime.one.pc,0x3f800000),
      (WorkerTime.hour.pc,0x45610000),(WorkerTime.infinity.pc,0x7f800000)] do
    mem := store32 mem loc val
  return ((((RelayReplay.task mem PacketHead.entry).setX 1 PathReturn.accepted).setX 2 sp).setX 8 packet).setX 10 packet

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
        let start := initial xs listed rows distance
        let fp : Guard.FP := ⟨fun r => match r.val with
          | 8 => xs[4]!
          | 9 => 0x3f800000
          | 10 => xs[3]!
          | 18 => xs[6]!
          | 19 => xs[8]!
          | 20 => xs[5]!
          | 21 => if xs[10]! == 1 then xs[4]! else xs[9]!
          | 22 => xs[7]!
          | 23 => xs[1]!
          | 24 => xs[0]!
          | _ => 0xacedface,false⟩
        let some cosCall := PacketHead.run platform code 5 ⟨start,fp⟩
          | throw (IO.userError "cosine call trap")
        unless cosCall.cpu.pc == PacketHead.cosPC && cosCall.cpu.x 1 == PacketHead.cosReturn &&
            cosCall.fp.reg 10 == fp.reg 9 && load32 cosCall.cpu.mem packet == xs[0]! &&
            load32 cosCall.cpu.mem (packet+4) == xs[1]! do
          throw (IO.userError "cosine ABI or wind write")
        let cosReturn : WorkerTime.M := ⟨{cosCall.cpu with pc := PacketHead.cosReturn},
          Clamp.put cosCall.fp 10 xs[2]!⟩
        let some sinCall := PacketHead.run platform code 5 cosReturn
          | throw (IO.userError "sine call trap")
        unless sinCall.cpu.pc == PacketHead.sinPC && sinCall.cpu.x 1 == PacketTail.entry &&
            sinCall.fp.reg 10 == fp.reg 9 && load32 sinCall.cpu.mem (packet+8) == xs[2]! do
          throw (IO.userError "sine ABI or cosine write")
        -- External return values are those supplied by the reference
        -- packet. The libm implementations themselves are not exercised.
        let afterSin : WorkerTime.M := ⟨{sinCall.cpu with pc := PacketTail.entry},
          Clamp.put sinCall.fp 10 xs[3]!⟩
        let some m := PacketTail.run platform code 12 afterSin
          | throw (IO.userError "packet tail trap")
        let s := m.cpu
        unless s.pc == Aircraft.address && s.x 1 == PathReturn.accepted &&
          s.x 2 == sp && s.x 8 == packet && s.x 10 == packet do
          throw (IO.userError "packet tail ABI")
        for j in [:11] do
          unless load32 s.mem (packet+4*UInt32.ofNat j) == xs[j]! do
            throw (IO.userError s!"packet input mismatch {rows} word {j}")
        for off in [44,72,76,152,280,284] do
          unless load32 s.mem (sp+off) == load32 start.mem (sp+off) do
            throw (IO.userError "packet tail clobbered saved word")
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
  IO.println s!"{rows} WAMR flight packets and {traces} packet-head/tail/native/path/time/return/copy traces passed (cosf and sinf modeled)"

end PacketHeadReplay

def main := PacketHeadReplay.check
