import rv32.glide.GeoReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
open RelayReplay PanelReplay
namespace SweepReplay

-- Two sets of numerical inputs and expected results from the synthetic
-- staged host cases. Use the two sampled rows and separate destination.
-- No injected middle score. The expected outputs never enter memory.
structure Case where
  id : W
  elevation : W
  sample : W
  score : W
  time : W
  rounded : W

def cases (high : Bool) : Array Case := #[
  ⟨0,if high then 6554600 else 6783600,6563600,if high then 2002888000 else 1998308000,0x3f800001,2⟩,
  ⟨412,if high then 6653600 else 6803600,6583600,if high then 2000908000 else 1997908000,0x41a00000,20⟩,
  ⟨65535,6793600,6851300,1998108000,0x43710000,240⟩]

def words (m : Bytes) (p : W) (xs : List W) : Bytes :=
  ((xs.zipIdx).foldl (fun prev (x,i) => store32 prev (p+UInt32.ofNat (4*i)) x) m)

def workerRAM : Platform :=
  ⟨fun a => (a-(sp-464)).toNat < 672 || (a-0x9000).toNat < 8,fun _ => false⟩

def retained (before after : Bytes) (n : Nat) (checkCount : Bool) : Bool := Id.run do
  for i in [(if checkCount then 412 else 416):416+40*n] do
    let a := pool+UInt32.ofNat i
    if before a != after a then return false
  return true

def runRow (program : Code) (m : Bytes) (c : Case) (listed : Bool) : IO Bytes := do
  let n := (load32 m (pool+412)).toNat
  let base := sp-368
  let ptr := row base listed
  let data := store32 (store32 (store32 m ptr c.id) (ptr+32) 2) (ptr+36) 3
  let saved := words (words data (base+152) [ptr,0x40105084]) (base+360) [pool,returnPC listed]
  let plane := base+28
  let start := words saved plane [1084227584,1073741824,1065353216,0,1119092736,1092616192,
    1163575296,1133903872,1084227584,1119092736,1]
  let s := (((task start Aircraft.address).setX 1 0x40001002).setX 2 base).setX 10 plane
  let some air := run workerRAM (fun _ => 0) program Aircraft.steps s
    | throw (IO.userError "sweep flight trap")
  unless air.pc == 0x40001002 && load32 air.mem (plane+48) == 6902100 &&
      load32 air.mem (plane+52) == 577 && load32 air.mem (plane+56) == 300 do
    throw (IO.userError "sweep flight output")
  let scan := plane+48
  let terrain := words (words air.mem (scan+12) [1000,2750,3000,c.elevation]) 0x9000 [6553600,c.sample]
  let site := site_1074810302
  let a := (((task terrain site.pc).setX 2 base).setX 9 (ptr+12)).setX 10 scan
  let full := fun pc => if pc == site.pc then (call site).word else program pc
  let some enteredField := step workerRAM (fun _ => 0) full (a.setX 11 0x9000)
    | throw (IO.userError "field call")
  let some u := run workerRAM (fun _ => 0) full (Field.steps 2) enteredField
    | throw (IO.userError "field execution")
  unless u.pc == Score.startPC && load32 u.mem (scan+28) == c.score do
    throw (IO.userError "linked field margin")
  let some (_,written) := Score.project u u.mem | throw (IO.userError "score projection")
  let v : Values := ⟨0x42c80000,0x41200000,1,c.time,written⟩
  let some q := Flow.execute base (ptr+12) written v u | throw (IO.userError "return projection")
  let t ← untilPC q (copyEnd listed)
  for stage in [air.mem,terrain,u.mem,written,q.mem] do
    unless retained m stage n true do throw (IO.userError "prefix changed during calculation")
  unless retained m t.mem n false && load32 t.mem (pool+412) == UInt32.ofNat (if listed then n+1 else n) do
    throw (IO.userError "prefix or count after copy")
  return t.mem

def check (program : Code) : IO Unit := do
  let some tree := graph | throw (IO.userError "missing UI graph")
  let mut n := 0
  for high in [false,true] do
    let xs := cases high
    let mut m := store32 (store32 (store32 (store32 (fun _ => 0)
      array pool) front 1) back 0) middle 2
    for i in [:3] do
      let some c := xs[i]? | throw (IO.userError "missing row")
      m ← runRow program m c (i < 2)
    -- A one-byte change in any part of the two-row prefix must be
    -- observable even when it is not a score or the selected row.
    for i in [412:496] do
      let bad := fun a => if a == pool+UInt32.ofNat i then m a ^^^ 1 else m a
      if retained m bad 2 true then throw (IO.userError "missed prefix corruption")
    -- These inputs are present before publication and survive all later jobs.
    for (worker,present) in [(false,false),(false,true),(true,false),(true,true)] do
      let flagged := store32 m (pool+896) (if present then 1 else 0)
      let payload := GeoReplay.put (GeoReplay.put flagged (pool+904) GeoReplay.zero) (pool+912) GeoReplay.zero
      let pc := (postSite worker).pc
      let written ← untilPC (task payload pc) (pc + if worker then 16 else 8)
      let v ← untilPC (task written.mem (Reader.site.pc-8)) (Reader.site.pc+42)
      let ptr := load32 v.mem current
      unless ptr == pool && load32 v.mem (ptr+412) == 2 do throw (IO.userError "bad take")
      for extra in [0,3] do
        let mut held := v.mem
        for j in [:extra] do held ← RelayReplay.post held worker (UInt32.ofNat (j+4))
        for i in [:960] do
          let a := ptr+UInt32.ofNat i
          unless held a == payload a do throw (IO.userError "acquired result changed")
        for i in [:(if present then 3 else 1)] do
          let some c := xs[i]? | throw (IO.userError "missing selected row")
          let selected := store32 (store32 held (panel+896) c.id) (panel+1244) 0xffffffff
          let lat := if i == 0 then Geo.tolerance else GeoReplay.zero
          let lon := if i == 1 then Geo.tolerance else GeoReplay.zero
          let a := GeoReplay.beginAt selected ptr lat lon (if i == 2 then 0 else 0xffffffff)
          let checkpoint ← GeoReplay.enter a present (i != 0) (i != 1)
          let some d := display checkpoint
            | throw (IO.userError "sweep display")
          let some s := reload false d | throw (IO.userError "sweep reload")
          let expected := ptr+if i == 2 then 920 else 416+UInt32.ofNat (40*i)
          unless regs s 20 == expected && load32 s.mem (expected+24) == c.score &&
              load32 s.mem (expected+28) == c.time do throw (IO.userError "sweep source mismatch")
          let z ← runTo (linked program) s [(gate false).vote.pc+4]
          let some (stop,x) := applySave false z | throw (IO.userError "sweep chooser save")
          unless stop == Flow.start do throw (IO.userError "sweep continuation")
          let env : Environment := ⟨fun _ _ => high,fun _ _ => 0,fun _ => false,fun _ _ m => m⟩
          let y := walk env panel stack tree x
          let t ← runTo (linked program) (arguments z y) [rejected,Bridge.address]
          unless t.pc == Bridge.address && load32 t.mem (panel+1148) == c.score &&
              load32 t.mem (panel+1160) == c.rounded do throw (IO.userError "sweep handoff")
          let out ← runTo (linked program) t [Board.p53,Board.p54,Board.p55,Board.p56]
          unless Board.read out.mem 4 == 500 && out.reads == 0 && out.trace.isEmpty do
            throw (IO.userError "sweep dispatch")
          n := n+1
  unless n == 32 do throw (IO.userError "sweep coverage")
  IO.println "32 sampled flight, field, publication, coordinate and UI traces reached dispatch"
end SweepReplay
