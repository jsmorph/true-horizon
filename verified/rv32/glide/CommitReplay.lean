import rv32.glide.GuardReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open PanelReplay
namespace CommitReplay

def execute (f : Bool) (s : State) : IO State := do
  let some t := Commit.run machine (fun _ => 0) (Commit.image f) (Commit.cost s f) s
    | throw (IO.userError "chooser save trap")
  unless t.pc == stopPC f do throw (IO.userError "chooser save exit")
  for i in [2,9,18,20,24,27] do
    unless regs t i == regs s i do throw (IO.userError "chooser save register clobber")
  return t

def check : IO Unit := do
  let mut total := 0
  for f in [true,false] do
    for command in ([0,1,2,3,0xffffffff] : List W) do
      for now in ([0,1,0x7fffffff,0x80000000,0xffffffff] : List W) do
        let ptr := panel+packet f
        let addr := ptr+296
        let old := 0xfffffff0
        let m := store32 (store32 (store32 (store32 (fun _ => 0x55) (ptr+132) command)
          (ptr+136) 0xf00d0123) (ptr+140) 0x1234cdef) (addr+4) old
        let s := seed m ((gate f).vote.pc+4) now
        let t ← execute f s
        let some (pc,expected) := applySave f s | throw (IO.userError "save specification")
        unless t.pc == pc && half t.mem addr == 0x123 && half t.mem (addr+2) ==
            (if command == 0 then 65535 else 0xcdef) && load32 t.mem (addr+4) ==
            (if command == 2 then now else old) do throw (IO.userError "chooser save mismatch")
        for j in [:1536] do
          let a := panel+UInt32.ofNat j
          unless t.mem a == expected a do throw (IO.userError "chooser save footprint")
        total := total+1
  unless total == 50 do throw (IO.userError "chooser save coverage")
  IO.println "50 primary and alternate instruction writebacks passed"

end CommitReplay
