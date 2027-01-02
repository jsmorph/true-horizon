import rv32.glide.SpanRetain
import rv32.glide.ClampReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open PanelReplay
namespace SpanReplay

def ram : Platform := {ClampReplay.ram with normal := fun a => ClampReplay.ram.normal a || (a-counterBase).toNat < 44}

-- Clobber the scratch registers at every call. Return a synthetic
-- observation through the shadow engine's actual output buffer.
def calls (elapsed : W) : Span.Calls :=
  ⟨fun m r => if r == 10 && m.cpu.pc == micros then
      if m.cpu.x 1 == 0x401041a4 then 0xfffffff0 else 0xfffffff0+elapsed
    else 0xbaad0000+UInt32.ofNat r, fun m => m.fp⟩

def env (status index : W) (reach : Bool) : Environment :=
  ⟨fun _ _ => false,fun _ _ => 0xdeadbeef,fun _ => false,fun _ dest m =>
    if dest == shadowCall then
      store32 (store32 (store32 m (stack+296) status) (stack+300) index) (stack+304) (if reach then 1 else 0)
    else m⟩

def execute (q : Span.M) (e : Environment) (elapsed : W) : IO (Span.M × List W) := do
  let mut cur := q
  let mut path := []
  for _ in [:153] do
    let s := cur.cpu
    if s.pc == stop then break
    if s.pc == 0x401041d0 then
      unless regs s 12 == panel+392 && regs s 13 == regs q.cpu 18 &&
          regs s 14 == regs q.cpu 9 && regs s 15 == half q.cpu.mem (panel+896) do
        throw (IO.userError "shadow argument mismatch")
    path := s.pc :: path
    let some next := Span.tick ram Span.image e (calls elapsed) cur
      | throw (IO.userError s!"comparison trap {s.pc}")
    cur := next
  unless cur.cpu.pc == stop do throw (IO.userError "comparison did not exit")
  for r in [2,9,18,20,27] do
    unless regs cur.cpu r == regs q.cpu r do throw (IO.userError "lost comparison register")
  for (a,n) in [(PanelReplay.slot,960),(panel+1144,52),(panel+1244,8),(cap.pc,4)] do
    for j in [:n] do
      let addr := a+UInt32.ofNat j
      unless cur.cpu.mem addr == q.cpu.mem addr do throw (IO.userError "lost protected byte")
  return (cur,path.reverse)

structure Inputs where
  status : W
  reachable : Bool
  winner : W
  feet : W
  showOther : Bool
  miss : Bool

def cases : List Inputs := [
  ⟨0,true,0,0,false,true⟩,⟨0,true,1,0x80000000,true,false⟩,⟨0,true,1,0x7fc00001,false,true⟩,
  ⟨0,false,0,0,false,false⟩,⟨0,false,1,1,true,false⟩,⟨0,false,1,0xbf800000,false,false⟩,
  ⟨1,false,0,0,false,false⟩,⟨2,true,1,0x7f800000,true,false⟩,⟨3,true,1,0xff800000,false,false⟩,
  -- Deliberately inconsistent winner and count. These two cases are
  -- out of contract and test the missing second bound check.
  ⟨0,true,13,0,true,true⟩,⟨0,true,13,0x7f800001,false,true⟩]

def fixture (x : Inputs) (started : Bool) : State :=
  let a := PanelReplay.slot+416+40*(x.winner-1)
  let m := store32 (store32 (fun _ => 0) (panel+1076) x.winner) (PanelReplay.slot+412) 1
  let m := store32 (store32 m a 0xabc000aa) (a+12) x.feet
  let m := store32 (store32 (store32 m (panel+416) 0xfffffffe)
    (panel+424) (if started then 0x10071 else 0x71)) (counterBase+36) 10
  let m := store32 (store32 m (panel+1256) 0x55555555) (panel+896) 0x1234
  (seed m start 4998).setX 18 PanelReplay.slot

def check : IO Unit := do
  let mut paths : List (List W) := []
  for x in cases do
    for started in [false,true] do
      for elapsed in ([7,28] : List W) do
        let s := fixture x started
        let e := env x.status 1 x.reachable
        let (q,path) ← execute ⟨s,ClampReplay.floatFile false⟩ e elapsed
        unless !paths.contains path do throw (IO.userError "duplicate comparison path")
        paths := path :: paths
        let m := q.cpu.mem
        let ok := x.status == 0
        let actual := x.winner-1
        let changed := actual != 1 && ok
        let bit := fun (b : Bool) => if b then (1 : W) else 0
        let wanted := [bit ok,bit changed,bit (changed && started),bit x.miss,bit (x.status == 1),
          bit (x.status == 2),bit (x.status == 3),actual,1,max elapsed 10,x.status]
        for (i,val) in wanted.zipIdx.map Prod.swap do
          unless load32 m (counterBase+UInt32.ofNat (4*i)) == val do
            throw (IO.userError s!"statistic {i}, winner {x.winner}, status {x.status}")
        unless m (panel+1252) == (bit x.showOther).toUInt8 do throw (IO.userError "other flag")
        for j in [:40] do
          let a := panel+1256+UInt32.ofNat j
          let src := if x.showOther then PanelReplay.slot+416+40*actual+UInt32.ofNat j else a
          unless m a == s.mem src do throw (IO.userError "other field copy")
        if !ok then
          for j in [392:427] do
            unless m (panel+UInt32.ofNat j) == (if j == 424 || j == 425 then 255 else 0) do
              throw (IO.userError "shadow reset")
        let denied := {ram with normal := fun a => a != panel+1079}
        unless (Span.run denied Span.image e (calls elapsed) 2 ⟨s,ClampReplay.floatFile false⟩).isNone do
          throw (IO.userError "denied winner load")
  unless paths.length == 44 && Span.words.all (fun (pc,_) => paths.any (·.contains pc)) do
    throw (IO.userError "comparison coverage")
  IO.println "44 distinct comparison paths, 153 instructions, 44 denied loads and inconsistent winners checked"

end SpanReplay
