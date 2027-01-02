import rv32.glide.WorkerTimeCopy
import rv32.glide.RelayReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue
open GlideRV.Bridge.Glue.Flow
namespace WorkerReturnReplay

def sp := RelayReplay.sp-208
def fieldAt (listed : Bool) := RelayReplay.sp+if listed then (168 : W) else 112
def platform : Platform := ⟨fun a => RelayReplay.platform.normal a || (a-sp).toNat < 416 ||
    [WorkerTime.ten.pc,WorkerTime.one.pc,WorkerTime.hour.pc,WorkerTime.infinity.pc].any
      (fun k => (a-k).toNat < 4),fun _ => false⟩
def code (pc : W) := WorkerTime.image pc <|> WorkerReturn.image pc

def initial (i : Nat) (dist g : W) (invalid : Bool) : WorkerTime.M :=
  let listed := i < 12
  let ptr := fieldAt listed
  let pool := RelayReplay.pool
  let m := store32 (store32 (store32 (store32 (store32 (store32 (store32 (store32 (store32
    (fun a => RelayReplay.serial (UInt32.ofNat i) a)
    WorkerTime.ten.pc 0x41200000) WorkerTime.one.pc 0x3f800000)
    WorkerTime.hour.pc 0x45610000) WorkerTime.infinity.pc 0x7f800000)
    (sp+72) g) (sp+200) pool) (sp+204) (Flow.returnPC listed))
    (pool+412) (UInt32.ofNat i)) (ptr+24) 0x773355aa
  ⟨((RelayReplay.task m WorkerTime.entry).setX 2 sp).setX 8 ptr,
    ⟨fun r => if r == 8 then dist else 0xff800001,invalid⟩⟩

def check : IO Unit := do
  let mut count := 0
  let mut denied := 0
  for i in [:13] do
    let listed := i < 12
    for dist in [0,0x80000000,0x3f800000,0x447a0000,0x7f800000,0x7fc00000,0xff800001] do
      for g in [0,1,9,10,11,12,16777217,0xffffffff] do
        for invalid in [false,true] do
          let s := initial i dist g invalid
          let n := if g > 10 then 15 else 14
          let some mid := WorkerTime.run platform code n s | throw (IO.userError "time trap")
          let some ret := WorkerReturn.run platform code 20 mid | throw (IO.userError "return trap")
          unless ret.cpu.pc == Flow.returnPC listed && ret.cpu.x 2 == RelayReplay.sp &&
              ret.cpu.x 8 == RelayReplay.pool && ret.cpu.x 10 == fieldAt listed do
            throw (IO.userError "worker return frame")
          for r in List.finRange 32 do
            unless ret.cpu.x r == WorkerReturn.savedInteger mid r &&
                ret.fp.reg r == WorkerReturn.savedFloat mid r do
              throw (IO.userError "callee-saved register")
          let t ← RelayReplay.untilPC ret.cpu (Flow.copyEnd listed)
          let a := RelayReplay.pool+if listed then 416+UInt32.ofNat (40*i) else 920
          let seconds := WorkerTime.seconds dist g
          unless load32 t.mem (a+24) == 0x773355aa &&
                 load32 t.mem (a+28) == seconds &&
                 load32 t.mem (RelayReplay.pool+412) == UInt32.ofNat (min (i+1) 12) do
            throw (IO.userError "worker copy payload")
          for j in [:40] do
            let loc := UInt32.ofNat j
            let target := WorkerReturn.timeMemory s (fieldAt listed+loc)
            unless t.mem (a+loc) == target do throw (IO.userError "worker copy byte")
          if dist == 0 && g == 0 && !invalid then
            for off in WorkerReturn.offsets do
              let deniedPlatform := {platform with normal := fun a => platform.normal a && a != sp+off+3}
              unless (WorkerReturn.run deniedPlatform code 20 mid).isNone do
                throw (IO.userError "unmapped return access")
              denied := denied+1
          count := count+1
  unless count == 1456 && denied == 221 do throw (IO.userError "worker copy coverage")
  IO.println s!"{count} linked time/return/copy traces and {denied} denied restore mappings passed"

end WorkerReturnReplay

def main := WorkerReturnReplay.check
