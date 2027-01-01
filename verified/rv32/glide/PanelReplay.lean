import rv32.glide.Ingress
import rv32.glide.ReturnReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
namespace PanelReplay

def panel : W := 0x4ff55000
def stack : W := 0x4ff60000
def slot : W := RelayReplay.pool

def seed (m : Bytes) (pc : W) (now : W) : State :=
  ((((RelayReplay.task m pc).setX 27 panel).setX 2 stack).setX 9 now).setX 20 (slot+920)

def records : IO Unit := do
  let mut n := 0
  for f in [true,false] do
    for cmd in ([0,1,2,3,0xffffffff] : List W) do
      for now in ([0,1,0x7fffffff,0x80000000,0xffffffff] : List W) do
        let base := panel + (if f then 44 else 948)
        let addr := base+296
        let old := 0xfffffff0
        let prev := store32 (store32 (store32 (fun _ => 0x55) (panel+896) 0x1234abcd)
          addr 0x8fff7f01) (addr+4) old
        let some s := reload f (seed prev (readPC f) now)
          | throw (IO.userError "record read failed")
        unless regs s 13 == 0x7f01 && regs s 14 == 0x8fff && regs s 15 == old &&
            (f || regs s 12 == 0xabcd) && regs s 9 == now do
          throw (IO.userError "record load mismatch")
        let mem := store32 (store32 (store32 s.mem (base+132) cmd) (base+136) 0xf00d0123)
          (base+140) 0x1234cdef
        let some (pc,m) := applySave f {s with pc := (gate f).vote.pc+4, mem}
          | throw (IO.userError "record save failed")
        unless pc == stopPC f && half m addr == 0x123 && half m (addr+2) ==
            (if cmd == 0 then 65535 else 0xcdef) && load32 m (addr+4) ==
            (if cmd == 2 then now else old) && m (addr-1) == 0x55 && m (addr+8) == 0x55 do
          throw (IO.userError "record write mismatch")
        n := n+1
  IO.println s!"{n} chooser records across both paths, clock wrap, unknown commands and halfword IDs"

def schedules : Tree → List (List (W × Bool))
  | .finish => [[]]
  | .write _ _ rest => schedules rest
  | .fork pc l r => (schedules l).map ((pc,true) :: ·) ++ (schedules r).map ((pc,false) :: ·)

def branches : IO Unit := do
  let some tree := graph | throw (IO.userError "no UI graph")
  let plans := schedules tree
  unless plans.length == 44 && plans.eraseDups.length == 44 do
    throw (IO.userError "branch coverage")
  for plan in plans do
    let env : Environment := {
      branch := fun pc _ => (plan.lookup pc).getD false
      value := fun pc _ => pc ^^^ 0xdeadbeef
      privateByte := fun a => (a-(stack-2048)).toNat < 2048
      call := fun _ _ m a => ~~~(m a) }
    let m := RelayReplay.serial 13
    let out := walk env panel stack tree m
    for (base,len) in [(panel+1144,52),(panel+1244,8),(slot,960)] do
      for j in [:len] do
        let a := base+UInt32.ofNat j
        unless out a == m a do throw (IO.userError s!"changed protected byte {a}")
  IO.println "44 UI branch schedules preserved all 1020 protected bytes"

def clockCode (pc : W) : Option W :=
  if pc == site_1074807506.pc then (Dwell.unpack site_1074807506.app).head?
  else fetch pc_quant app_quant pc

def times : IO Unit := do
  let cases : List (W × W) :=
    [(0,0),(0x80000000,0),(1,1),(0x007fffff,1),(0x3f800000,1),(0x3f800001,2),
     (0x436f0000,239),(0x436f8000,240),(0x43700000,240),(0x43700001,240),
     (0x7f800000,240),(0xff800000,0),(0xbf800000,0),(0x7fc00000,240),
     (0x7f800001,240),(0xff800001,240)]
  for (x,expected) in cases do
    let m := store32 (fun _ => 0xa5) (slot+948) x
    let z := seed m stop 0xffffffff
    let some w := run RelayReplay.platform (fun _ => 0) clockCode (quant.length+2) (arguments z m)
      | throw (IO.userError "timer trapped")
    unless w.pc == forward.watch.pc-6 && regs w 11 == expected && regs w 21 == panel+1144 &&
        regs w 20 == slot+920 && load32 w.mem (slot+948) == x do
      throw (IO.userError s!"timer {x} produced {regs w 11}, expected {expected}")
  IO.println s!"{cases.length} linked quantizer calls from the projected clamp"

-- Execute the actual mixed-width windows, nested fill/rank and choose,
-- projected save/graph/clamp, quantizer, and target gate on one memory.
def windows : List Slice :=
  [Alternate.part0,Alternate.part1,Alternate.part2,Alternate.part3,Alternate.part4,
   Alternate.part5,Alternate.part6,Alternate.part7,Alternate.part8,Alternate.part9,
   Alternate.part10,RelayReplay.call (gate false).post,(gate false).move,(gate false).arg,
   RelayReplay.call (gate false).vote,RelayReplay.call site_1074807506,
   WatchArgs.part0,WatchArgs.part1,WatchArgs.part2,RelayReplay.call forward.watch,
   forward.guard,forward.move,forward.arg,RelayReplay.call forward.alert]

def linked (code : Code) (pc : W) :=
  if let some x := windows.find? (·.pc == pc) then x.word else code pc

def machine : Platform :=
  ⟨fun a => (a-panel).toNat < 1536 || (a-slot).toNat < 960 || (a-(stack-256)).toNat < 640 ||
            (a-Board.B).toNat < 8216,fun _ => false⟩

def runTo (code : Code) (s : State) (ends : List W) : IO State := do
  let mut u := s
  for _ in [:8000] do
    if ends.contains u.pc then return u
    let some op := code u.pc | throw (IO.userError s!"no caller instruction {u.pc}")
    if op &&& 3 == 3 then
      let some t := step machine (fun _ => 0) code u | throw (IO.userError s!"trap at {u.pc}")
      u := t
    else
      let some i := short op | throw (IO.userError s!"unhandled halfword {u.pc}")
      u := i.eval u
  throw (IO.userError "caller failed to stop")

def searches : IO Unit := do
  let mut checked := 0
  for n in [:13] do
    for first in [:n+1] do
      -- All later rows duplicate ID 42. The miss includes a matching
      -- word immediately after the last row, which must never win.
      let r := store32 (fun a => if 416 ≤ a && (a-416)%40 == 0 &&
          first ≤ (a-416).toNat/40 then 42 else 0) 412 (UInt32.ofNat n)
      let expected : W × W := if first < n then (judgeGate.pc,UInt32.ofNat (416+40*first))
        else (noTarget.pc,0)
      unless searchImage r selected42 == some expected do throw (IO.userError "search bounds")
      checked := checked+1
  unless checked == 91 && searchImage oversized selected42 == some (judgeGate.pc,896)
      && searchImage (store32 oversized 412 0xffffffff) selected42 == some (noTarget.pc,0)
      && searchImage oversized (fun _ => 0xff) == some (noTarget.pc,0) do
    throw (IO.userError "bad search boundary")
  let m := store32 (fun _ => 0) (slot+412) 0
  for (ft,accept) in ([(0xc7afc800,false),(0xc7afc7ff,true),(0x7fc00000,false),
                        (0xff800000,false),(0x7f800000,true),(0x80000000,true)] : List (W × Bool)) do
    let d := (((seed (store32 m (slot+932) ft) targetFork.pc 0).setX 18 slot).setX 10 0xffffffff)
    let some s := display d | throw (IO.userError "display trace")
    unless s.pc == (if accept then readPC false else 0x401039be) &&
        s.mem (panel+898) == (if accept then 1 else 0) do throw (IO.userError "wrong display branch")
  IO.println "91 bounded searches, malformed count, negative count, absent ID and 6 display cases"

def connected (code : Code) : IO Unit := do
  let some tree := graph | throw (IO.userError "no graph")
  let mut n := 0
  let mut ok := 0
  for score in ([0,1800000124,1800000125,1820000001,2000000000,2400000000,2400000001,0xffffffff] : List W) do
    for excluded in [false,true] do
      for (entry,sign,dest) in [(targetFork.pc,0,false),(targetFork.pc,0xffffffff,true),
                                 (latitudeFork.pc,0x7fffffff,false),(absentFork.pc,0xffffffff,false)] do
        let id := if excluded then 42 else 7
        let fields := store32 (store32 (store32 (fun _ => 0) (slot+412) (if dest then 1 else 2))
          (slot+416) 42) (slot+440) 2100000000
        -- When the first field is excluded and also matches, give it
        -- the target score. A duplicate must never replace that match.
        let ptr := if dest then slot+920 else if excluded then slot+416 else slot+456
        let rows := if dest then fields else store32 fields (slot+456) id
        let held := store32 (store32 rows (ptr+24) score) (ptr+28) 0x3f800001
        let m := store32 (store32 held (panel+896) id) (panel+1244) 0xffffffff
        let before := ((((seed m entry 500).setX 18 slot).setX 24 (slot+412)).setX 20 0xdeadbeef)
        let some d := display (before.setX 10 sign)
          | throw (IO.userError "target lookup")
        let some s := reload false d | throw (IO.userError "reader")
        unless regs s 20 == ptr && s.mem (panel+898) == 1 do throw (IO.userError "target pointer")
        let z ← runTo (linked code) s [(gate false).vote.pc+4]
        let some (pc,x) := applySave false z | throw (IO.userError "writeback")
        unless pc == Flow.start && half x (panel+1244) == (if excluded then 65535 else 42) do
          throw (IO.userError s!"unexpected winner {half x (panel+1244)}")
        let env : Environment := ⟨fun _ _ => excluded,fun _ _ => 0x77777777,fun _ => false,
          fun _ _ _ _ => 0x71⟩
        let y := walk env (regs z 27) (regs z 2) tree x
        let t ← runTo (linked code) (arguments z y) [rejected,Bridge.address]
        let accepted := 1800000125 ≤ score && score ≤ 2400000000
        let watch := panel+1144
        unless (t.pc == Bridge.address) == accepted && load32 t.mem (watch+4) == (if accepted then score else 0)
            && load32 t.mem (watch+16) == (if accepted then 2 else 0)
            && load32 t.mem watch == 500 && half t.mem (panel+1244) == half x (panel+1244) do
          throw (IO.userError s!"unexpected target outcome {score} at {t.pc}")
        if accepted then
          let out ← runTo (linked code) t [Board.p53,Board.p54,Board.p55,Board.p56]
          unless Board.read out.mem 4 == 500 && out.trace.isEmpty && out.reads == 0 do
            throw (IO.userError "dispatch state")
          ok := ok+1
        n := n+1
  unless n == 64 && ok == 32 do throw (IO.userError "branch totals")
  IO.println "64 connected UI replays reached 32 dispatch continuations and 32 rejections"

def check (code : Code) : IO Unit := do
  searches
  -- Fallthrough to a ROM comparison is not a direct search entry.
  let nonempty := store32 (fun _ => 0) (slot+896) 1
  let before := (seed nonempty absentFork.pc 0).setX 18 slot
  unless (display before).isNone &&
      (display {before.setX 10 0x80000000 with pc := latitudeFork.pc}).isNone do
    throw (IO.userError "unmodeled fallthrough was treated as a search")
  records
  branches
  times
  connected code
end PanelReplay
