import rv32.glide.ThroughCopy
import rv32.glide.RelayReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue
namespace RelayReplay

def returns : IO Unit := do
  let base := sp-368
  let mut n := 0
  for i in [:13] do
    let listed := i < 12
    let target := sp+if listed then 168 else 112
    for x in [0,1,1820000000,1820000008,2000000000,2400000000,0xffffffff] do
      for time in [0x7f800000,0x42800000] do
        let m := store32 (store32 (store32 (store32 (store32 (store32 (fun _ => 0xab)
          (base+104) x) (base+156) 0x40105084) (base+152) target) (base+360) pool)
          (base+364) (if listed then 0x4010567c else 0x40105b10)) (pool+412) (UInt32.ofNat i)
        let s := ((task m Score.startPC).setX 2 base).setX 9 (target+12)
        let some (_,saved) := Score.project s (store32 m (base+104) 0xabababab)
          | throw (IO.userError "score store projection")
        let scratch := fun a => if (a-base).toNat < 576 then 0xf0 else m a
        let v : Flow.Values := ⟨0x42c80000,0x41200000,1,time,scratch⟩
        let some u := Flow.execute base (target+12) saved v s
          | throw (IO.userError "worker return")
        unless u.x 2 == sp && u.x 8 == pool && u.pc == (if listed then 0x4010567c else 0x40105b10) do
          throw (IO.userError "bad caller frame")
        let t ← untilPC u (if listed then 0x401056cc else 0x40105b4c)
        let a := pool+if listed then 416+UInt32.ofNat (40*i) else 920
        unless load32 t.mem (a+24) == x && load32 t.mem (a+28) == time &&
            load32 t.mem (a+12) == v.feet && load32 t.mem (a+16) == v.along &&
            load32 t.mem (a+20) == 0xababab01 && load32 t.mem (a+32) == 0xabababab &&
            load32 t.mem (pool+412) == UInt32.ofNat (min (i+1) 12) do
          throw (IO.userError s!"misplaced score or time at row {i}")
        unless (Flow.execute base (target+12) (store32 saved (base+156) 0x40105086) v s).isNone do
          throw (IO.userError "misdirected return accepted")
        n := n+1
  unless n == 182 do throw (IO.userError "worker schedule coverage")
  IO.println s!"{n} projected returns through linked copies and {n} broken return links checked"
end RelayReplay
