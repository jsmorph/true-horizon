import rv32.glide.ListedReplay
import rv32.glide.ScreenUpdate
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open PanelReplay
namespace GuardReplay

def ram : Platform := {machine with normal := fun a => machine.normal a || (a-boundary.pc).toNat < 4}

def runToExit (s : State) (invalid : Bool) : IO Guard.Machine := do
  let mut q : Guard.Machine := ⟨s,⟨fun _ => 0x7fc00000,invalid⟩⟩
  for _ in [:18] do
    if q.cpu.pc == readPC false || q.cpu.pc == 0x401039be then return q
    let some t := Guard.tick ram (fun _ => 0) Guard.image q
      | throw (IO.userError s!"screen trap at {q.cpu.pc}")
    q := t
  throw (IO.userError "screen did not exit")

def resume (s : State) : IO State := do
  let some t := Listed.run machine (fun _ => 0) Resume.image 7 s
    | throw (IO.userError "reload execution")
  unless t.pc == 0x40104148 && t.reads == s.reads && t.trace.isEmpty &&
      regs t 15 == load32 s.mem (panel+1248) &&
      regs t 14 == half s.mem (panel+1246) &&
      regs t 13 == half s.mem (panel+1244) && regs t 12 == half s.mem (panel+896) do
    throw (IO.userError "reload timer or IDs")
  for i in [:3] do
    let off := UInt32.ofNat (4*i)
    unless load32 t.mem (panel+900+off) == load32 s.mem (regs s 20+off) do
      throw (IO.userError "wrong display prefix")
  return t

def check : IO Unit := do
  let mut n := 0
  let ptr := RelayReplay.pool
  for (bits,accept,bad) in ([(0xc7afc800,false,false),(0xc7afc801,false,false),
      (0xc7afc7ff,true,false),(0xff800000,false,false),(0x7f800000,true,false),
      (0x7fc00000,false,true),(0xffc00000,false,true),(0x7f800001,false,true),
      (0xff800001,false,true),(0x80000000,true,false),(0,true,false),
      (1,true,false),(0x80000001,true,false)] : List (W × Bool × Bool)) do
    for k in ([416,856,920] : List W) do
      let mut m := store32 (fun _ => 0xbd) boundary.pc (boundary.word.getD 0)
      m := store32 (store32 m (panel+1244) 0x1234abcd) (panel+1248) 0xfedcba98
      for j in [:10] do
        let off := UInt32.ofNat (4*j)
        m := store32 m (ptr+k+off) (if j == 3 then bits else 0xa5b60000+off)
      let a := (((seed m judgeGate.pc 33).setX 18 ptr).setX 20 (ptr+k)).setX 24 (ptr+412)
      for invalid in [false,true] do
        let u ← runToExit a invalid
        unless u.fp.reg 15 == 0xc7afc800 && u.fp.reg 14 == bits && u.fp.invalid == (invalid || bad) &&
            u.cpu.pc == (if accept then readPC false else 0x401039be) &&
            u.cpu.mem (panel+898) == (if accept then 1 else 0) &&
            u.cpu.mem (panel+897) == 0xbd && u.cpu.mem (panel+899) == 0xbd do
          throw (IO.userError "screen threshold, invalid flag or flag width")
        for j in [:960] do
          let addr := ptr+UInt32.ofNat j
          unless u.cpu.mem addr == m addr do throw (IO.userError "screen result damage")
        if accept then
          for (d,j) in Guard.dest.zipIdx do
            unless u.cpu.x d == load32 m (ptr+k+UInt32.ofNat (4*j)) do
              throw (IO.userError "screen value damage")
          let _ ← resume u.cpu
        n := n+1
  let absent := seed (fun _ => 0xff) noTarget.pc 0
  let u ← runToExit absent false
  unless n == 78 && u.cpu.pc == 0x401039be && u.cpu.mem (panel+898) == 0 &&
      u.cpu.mem (panel+899) == 0xff && !u.fp.invalid do throw (IO.userError "missing field exit")
  IO.println "78 screen comparisons, accepted-prefix reloads and direct no-field exit passed"

end GuardReplay
