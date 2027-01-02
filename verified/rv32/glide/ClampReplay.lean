import rv32.glide.ClampArgs
import rv32.glide.CommitReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open PanelReplay
namespace ClampReplay

def ram : Platform := {machine with normal := fun a => machine.normal a || (a-cap.pc).toNat < 4}
def floatFile (bad : Bool) : Guard.FP := ⟨fun _ => 0x7fa00001,bad⟩

def input (s : State) (n : Bytes) : State := {s with pc := stop,mem := n}

def execute (s : State) (fp : Guard.FP) : IO Guard.Machine := do
  let some a := Clamp.run ram (fun _ => 0) Clamp.image 10 ⟨s,fp⟩
    | throw (IO.userError "time setup trap")
  let bits := Clamp.source s
  unless a.cpu.pc == site_1074807506.pc && regs a.cpu 15 == 0x401e1000 &&
      regs a.cpu 10 == clamp bits && regs a.cpu 11 == 1 && regs a.cpu 12 == 0 &&
      regs a.cpu 21 == panel+1144 && a.fp.reg 13 == Flow.limit && a.fp.reg 14 == 0 &&
      a.fp.reg 15 == clamp bits && a.cpu.reads == s.reads do
    throw (IO.userError "time setup registers")
  return a

def check : IO Unit := do
  let mut count := 0
  let data : List (W × W × Bool) := [
    (0,0,false),(0x80000000,0,false),(1,1,false),(0x007fffff,1,false),
    (0x00800000,1,false),(0x80000001,0,false),(0x3f800000,1,false),(0x3f800001,2,false),
    (0x436f0000,239,false),(0x436fffff,240,false),(0x43700000,240,false),(0x43700001,240,false),
    (0x7f7fffff,240,false),(0x7f800000,240,false),(0xff800000,0,false),(0xbf800000,0,false),
    (0x7fc00000,240,false),(0xffc00000,240,false),(0x7f800001,240,true),(0xff800001,240,true)]
  for (x,y,signal) in data do
    for bad in [false,true] do
      let m := store32 (store32 (fun _ => 0x55) cap.pc (cap.word.getD 0)) (RelayReplay.pool+948) x
      let z := (seed m stop 0xffffffff).setX 15 0xdeadbeef
      let a ← execute z (floatFile bad)
      unless a.fp.invalid == (bad || signal) do throw (IO.userError "time invalid flag")
      let some w := run ram (fun _ => 0) clockCode (quant.length+2) a.cpu
        | throw (IO.userError "time quantizer trap")
      unless regs w 11 == y && w.pc == forward.watch.pc-6 && regs w 21 == panel+1144 do
        throw (IO.userError "time quantizer result")
      for addr in [cap.pc,RelayReplay.pool+948] do
        let denied := {ram with normal := fun a => a != addr}
        unless (Clamp.run denied (fun _ => 0) Clamp.image 10 ⟨z,floatFile bad⟩).isNone do
          throw (IO.userError "time load bypass")
      count := count+1
  unless count == 40 do throw (IO.userError "time coverage")
  IO.println "40 linked time setups and quantizer returns, 80 missing-word traps passed"

end ClampReplay
