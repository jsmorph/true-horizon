import rv32.glide.FieldScorePath
import rv32.glide.RelayReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
namespace FieldScoreReplay

def sp : W := 0x8000
def packet := sp+76
def samples : W := 0xa000
def field := sp+480
def ptr := field+12

def nativeRanges : List (W × Array W) :=
  (Field.address,(Dwell.unpack Field.image).toArray) ::
    images.map (fun (_,a,b) => (a,(Dwell.unpack b).toArray))
def code (pc : W) : Option W :=
  (if pc%4==0 then nativeRanges.findSome? (fun (a,xs) => xs[(pc-a).toNat/4]?) else none) <|>
  WorkerScore.image pc <|> SpareReturn.image pc <|> PathCall.image pc <|>
  (if pc==SpareReturn.back.pc then SpareReturn.backWord else none)

def platform : Platform :=
  ⟨fun a => (a-(sp-16)).toNat < 672 || (a-samples).toNat < 128 ||
    [WorkerScore.twoThousand.pc,WorkerScore.thousand.pc,WorkerScore.absent.pc].any (fun k => (a-k).toNat < 4),
    fun _ => false⟩

def initial (xs : Array W) (seed : Nat) : State := Id.run do
  let mut mem := fun a => RelayReplay.serial (UInt32.ofNat seed) a
  for j in [:7] do mem := store32 mem (packet+4*UInt32.ofNat j) xs[j]!
  for j in [:xs.size-9] do mem := store32 mem (samples+4*UInt32.ofNat j) xs[j+9]!
  for (addr,val) in [(sp+152,field),(sp+156,SpareReturn.back.pc),(WorkerScore.twoThousand.pc,0x44fa0000),
      (WorkerScore.thousand.pc,0x447a0000),(WorkerScore.absent.pc,0xc7c34f80)] do
    mem := store32 mem addr val
  let s := RelayReplay.task mem Field.address
  return (((((s.setX 1 WorkerScore.entry).setX 2 sp).setX 9 ptr).setX 10 packet).setX 11 samples).setX 20 0x401e1000

def check : IO Unit := do
  let stdin ← IO.getStdin
  let mut rows := 0
  let mut zeroPaths := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let parts := line.trimAscii.toString.splitOn " "
    if parts.head? != some "field" then continue
    let some words := parts.tail.mapM String.toNat? | throw (IO.userError "bad field input")
    let xs := words.toArray.map UInt32.ofNat
    unless xs.size ≥ 9 do throw (IO.userError "bad field packet")
    let s := initial xs rows
    let some u := run platform (fun _ => 0) code (Field.steps (xs.size-9)) s
      | throw (IO.userError "native field trap")
    for j in [:9] do
      unless load32 u.mem (packet+4*UInt32.ofNat j) == xs[j]! do
        throw (IO.userError "native field disagrees with WAMR")
    let m : WorkerScore.M := ⟨u,⟨fun _ => 0xcafef00d,false⟩⟩
    let x := xs[7]!
    let y := xs[8]!
    let t ← if x == 0 then do
      zeroPaths := zeroPaths+1
      let some t := WorkerScore.run platform code 13 m | throw (IO.userError "zero score trap")
      pure t
    else do
      let some a := WorkerScore.run platform code 10 m | throw (IO.userError "score ABI trap")
      unless ScoreABI.signedPair (a.cpu.x 10) (a.cpu.x 11) == (x.toNat : Int)-2000000000 &&
          a.cpu.pc == WorkerScore.rom do throw (IO.userError "score ABI mismatch")
      -- Model, not execution, of the external ROM function. The
      -- independent host reference is checked by ScoreSpareReplay.
      let b : WorkerScore.M := ⟨{a.cpu with pc := WorkerScore.returnPC},
          Clamp.put a.fp 10 (FP32.fromInt ((x.toNat : Int)-2000000000))⟩
      let some t := WorkerScore.run platform code 13 b | throw (IO.userError "score tail trap")
      pure t
    let some v := SpareReturn.run platform code 13 t | throw (IO.userError "spare return trap")
    let some w := SpareReturn.backTick code v | throw (IO.userError "spare jump trap")
    let some a := PathCall.run code 4 w | throw (IO.userError "path call trap")
    unless load32 v.cpu.mem ptr == WorkerScore.feetOf x &&
        load32 v.cpu.mem (ptr+4) == SpareReturn.displayAlong x y &&
        v.cpu.mem (ptr+8) == (SpareReturn.displayGround x y).toUInt8 &&
        load32 v.cpu.mem (ptr+12) == x && a.cpu.x 8 == field &&
        a.cpu.pc == PathCall.target && a.cpu.x 2 == sp+160 do
      throw (IO.userError "field to second path disagreement")
    rows := rows+1
  unless rows == 149 do throw (IO.userError "field reference count")
  IO.println s!"{rows} WAMR native field packets to actual score and second path call passed ({zeroPaths} zero-score paths; nonzero ROM modeled)"

end FieldScoreReplay
def main := FieldScoreReplay.check
