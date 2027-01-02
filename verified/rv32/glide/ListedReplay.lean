import rv32.glide.ListedRun
import rv32.glide.GeoReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open PanelReplay
namespace ListedReplay

def finish (s : State) : IO State := do
  let mut t := s
  for _ in [:96] do
    if t.pc == judgeGate.pc || t.pc == noTarget.pc then return t
    let some u := Listed.tick machine (fun _ => 0) Listed.image t
      | throw (IO.userError s!"search trap at {t.pc}")
    t := u
  throw (IO.userError "search exceeded step bound")

def check : IO Unit := do
  let ptr := RelayReplay.pool
  let mut total := 0
  for n in [:13] do
    for i in [:n+1] do
      let mut m := store32 (store32 (fun _ => 0) (ptr+412) (UInt32.ofNat n)) (panel+896) 42
      -- All later rows duplicate the hit. The word just after the list
      -- is also a match, even at capacity, and must not be read.
      for k in [i:n+1] do m := store32 m (Listed.atRow ptr k) 42
      let a := ((seed m searchBlock.pc 999).setX 18 ptr).setX 24 (ptr+412)
      let start := (a.setX 20 (ptr+896)).setX 15 0xffffffff
      let t ← finish start
      if i == n then
        unless t.pc == noTarget.pc do throw (IO.userError "continued beyond end")
      else
        unless t.pc == judgeGate.pc && regs t 20 == Listed.atRow ptr i &&
            regs t 15 == UInt32.ofNat i do throw (IO.userError "wrong duplicate")
      for k in [2,9,18,24,27] do
        unless regs t k == regs start k do throw (IO.userError "search register clobber")
      -- A device event at the first unexamined word exposes overreads
      -- even if the final PC and x20 would have been correct.
      let forbidden := Listed.atRow ptr (min n (i+1))
      let p := {machine with device := fun addr => addr == forbidden}
      let steps := if n == 0 then 6 else if i == n then 9+5*n else 16+5*i
      let some u := Listed.run p (fun _ => 42) Listed.image steps start
        | throw (IO.userError "search length")
      unless u.pc == t.pc && u.trace.isEmpty && u.reads == 0 do throw (IO.userError "extra load")
      total := total+1
  for (count,id,steps) in ([(12,65535,4),(0xffffffff,42,6),(0x80000000,42,6)] : List (W × W × Nat)) do
    let m := store32 (store32 (fun _ => 0) (ptr+412) count) (panel+896) id
    let a := (seed m searchBlock.pc 555).setX 18 ptr
    let some t := Listed.run machine (fun _ => 0) Listed.image steps a
      | throw (IO.userError "sentinel exit")
    unless t.pc == noTarget.pc do throw (IO.userError "missed sentinel or signed count")
  let some bad := Listed.run Listed.normal (fun _ => 0) Listed.image 76 Listed.malformed
    | throw (IO.userError "malformed search")
  unless Listed.observed bad == (judgeGate.pc,0x1380,12,13,42,42) && total == 91 do
    throw (IO.userError "search coverage or overread witness")
  IO.println "91 absolute-pointer searches, 3 early exits and 1 count-13 overread reproduced"

end ListedReplay
