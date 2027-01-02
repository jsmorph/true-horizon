import rv32.glide.GeoModel
import rv32.glide.GeoUpdate
import rv32.glide.PanelReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open GlideRV.Bridge.Glue.Flow.Geo PanelReplay
namespace GeoReplay

def ram : Platform := ⟨fun _ => true,fun _ => false⟩
def lib := model (fun s i => s.pc ^^^ (UInt32.ofNat i * 0x81234567))
def zero : Geo.Pair := ⟨0,0⟩
def negative (x : Geo.Pair) : Geo.Pair := ⟨x.lo,x.hi ||| 0x80000000⟩

structure Case where
  x : Geo.Pair
  y : Geo.Pair
  expected : Bool

-- Expected signs are fixed independently of both the integer ROM model
-- and Near. GeoCases.h repeats these pairs in the two native host builds.
def vectors : List Case := [
  ⟨zero,negative zero,true⟩,⟨tolerance,zero,false⟩,⟨negative tolerance,zero,false⟩,
  ⟨previous,zero,true⟩,⟨tolerance,⟨0,0x3bc00000⟩,true⟩,⟨tolerance,smallOffset,false⟩,
  ⟨negative tolerance,negative smallOffset,false⟩,⟨⟨1,0⟩,zero,true⟩,
  ⟨⟨0,0x7ff80000⟩,zero,false⟩,⟨⟨0,0x7ff00000⟩,⟨0,0x7ff00000⟩,false⟩,
  ⟨zero,⟨0,0xfff00000⟩,false⟩,⟨⟨0,0x402e0000⟩,⟨0,0x402e0000⟩,true⟩]

def put (m : Bytes) (a : W) (v : Geo.Pair) := store32 (store32 m a v.lo) (a+4) v.hi

def beginAt (m : Bytes) (ptr : W) (lat lon : Geo.Pair) (stale : W) : State :=
  let mapped := put (store32 m boundary.pc (boundary.word.getD 0)) constant ⟨low.word.getD 0,high.word.getD 0⟩
  let requested := put (put mapped (panel+872) lat) (panel+880) lon
  let a := ((seed requested absentFork.pc 500).setX 18 ptr).setX 24 (ptr+412)
  (a.setX 20 0xdeadbeef).setX 10 stale

-- Execute the prefix once. The suffix reaches the search or judge PC.
-- Return both states. Continue the connected execution from the actual exit.
def enter (a : State) (present lat lon : Bool) : IO (State × State) := do
  let hit := present && lat && lon
  let n := if !present then 0 else if !lat then 24 else 42
  let k := if !present || hit then 2 else 1
  let some d := runN ram (fun _ => 0) image lib n a | throw (IO.userError "coordinate prefix")
  let some u := runN ram (fun _ => 0) image lib k d | throw (IO.userError "coordinate exit")
  unless n == prefixSteps a && n+k == cost a && enterSearch d &&
      hit == decide (Matches a) && hit == decide (0x80000000 ≤ direction d) &&
      u.pc == (if hit then judgeGate.pc else searchBlock.pc) &&
      (!hit || regs u 20 == regs a 18+920) do
    throw (IO.userError "coordinate outcome or length")
  for i in [2,9,18,24,27] do
    unless regs u i == regs a i do throw (IO.userError "coordinate register damage")
  for i in [60:84] do
    let p := stack+UInt32.ofNat i
    if i < 64 || i ≥ 80 || !present || (i ≥ 72 && !lat) then
      unless u.mem p == a.mem p do throw (IO.userError "unexpected coordinate store")
  for east in [false,true] do
    if present && (!east || lat) then
      unless readPair u.mem (stack+slotAt east) == residual lib a east do
        throw (IO.userError "coordinate spill mismatch")
  return (d,u)

def check : IO Unit := do
  let mut n := 0
  let ptr := RelayReplay.pool
  for present in [true,false] do
    for a in vectors do
      for b in vectors do
        let m := store32 (fun _ => 0xa5) (ptr+896) (if present then 1 else 0)
        let pre := put (put m (ptr+904) a.x) (ptr+912) b.x
        let init := beginAt pre ptr a.y b.y (if present && a.expected && b.expected then 0 else 0xffffffff)
        let (d,_) ← enter init present a.expected b.expected
        for k in [:960] do
          let addr := ptr+UInt32.ofNat k
          unless d.mem addr == init.mem addr do throw (IO.userError "damaged result")
        n := n+1
  unless n == 288 do throw (IO.userError "coordinate coverage")
  let init := beginAt (store32 (fun _ => 0) (ptr+896) 1) ptr zero zero 0
  let mut denied := 0
  for bad in [ptr+896,ptr+904,ptr+908,ptr+912,ptr+916,panel+872,panel+876,panel+880,panel+884,
      constant,constant+4,stack+64,stack+68,stack+72,stack+76] do
    let badRam := Platform.mk (fun a => a != bad) (fun _ => false)
    unless (runN badRam (fun _ => 0) image lib 44 init).isNone do
      throw (IO.userError s!"permitted unmapped coordinate access {bad}")
    -- P4 word accesses can reach a device. An unchanged trace there
    -- would mean the test never reached the offending load/store.
    let io := Platform.mk (fun _ => true) (fun a => a == bad)
    if bad == ptr+896 then
      unless (tick io (fun _ => 0) image lib init).isNone do throw (IO.userError "byte guard")
    else
      let mut t := init
      for _ in [:44] do
        let some u := tick io (fun _ => 0) image lib t | break
        t := u
        if t.trace.length > init.trace.length then break
      unless t.trace.length == init.trace.length + 1 do throw (IO.userError "missing device event")
    denied := denied+1
  unless denied == 15 do throw (IO.userError "coordinate denial coverage")
  IO.println "288 linked comparisons, 15 unmapped traps, 1 byte guard and 14 device events passed"

end GeoReplay
