import rv32.glide.Score
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue
namespace RelayReplay

-- Load the actual caller halfwords and words as well as both callees.
def call (s : Site) : Slice := ⟨s.pc,s.app,s.elf⟩
def pieces : List Slice :=
  Work.Listed.pieces ++ Work.Destination.pieces ++
  [call Local.site,Local.part0,call Worker.site,Worker.part0,Worker.part1,Worker.part2,
   call Reader.site,Reader.part0,Reader.part1,Reader.part2,Reader.part3,Reader.part4,
   Reader.part5,Reader.part6,Reader.part7,Reader.part8,Reader.part9,Reader.part10,
   Reader.part11,Reader.part12]

def code (a : W) : Option W :=
  if let some x := pieces.find? (·.pc == a) then x.word
  else if a % 4 != 0 then none
  else (Dwell.unpack Publish.image)[(a-Publish.pc).toNat/4]? <|>
       (Dwell.unpack Take.image)[(a-Take.pc).toNat/4]?

def pool : W := 0x48000000
def sp : W := 0x4ff40000
def platform : Platform :=
  ⟨fun a => (a-pool).toNat < 2880 || (a-sp).toNat < 208 ||
    [middle,front,current,back,array,sweeps].any (fun k => a-k < 4),fun _ => false⟩

def untilPC (s : State) (pc : W) : IO State := do
  let mut t := s
  for _ in [:32] do
    if t.pc == pc then return t
    let some w := code t.pc | throw (IO.userError s!"missing instruction {t.pc}")
    if w &&& 3 == 3 then
      let some v := step platform (fun _ => 0) code t
        | throw (IO.userError s!"trapped at {t.pc}")
      t := v
    else if let some (d,k) := stackOp w then
      let a := t.x 2 + k
      unless a%4 == 0 && platform.mapped a 4 && !platform.device a do
        throw (IO.userError "invalid worker load")
      t := stackStep t d k
    else
      let some op := short w | throw (IO.userError s!"bad halfword at {t.pc}")
      t := op.eval t
  throw (IO.userError s!"did not reach {pc}")

def serial (k i : W) : UInt8 := (k*71 + (i >>> (8 : W))*19 + 13*i).toUInt8

def task (m : Bytes) (pc : W) : State :=
  {pc, mem := m, trace := [], reads := 0, regs := fun j =>
    if j.val == 2 then gp else if j.val == 9 then middle
    else if j.val == 10 then load32 m back
    else if j.val == 17 || j.val == 18 then 0x4ff6b000 else 0xdeadbeef}

def expect (m : Bytes) (ptr k : W) : IO Unit := do
  for i in [:960] do
    let j := UInt32.ofNat i
    unless m (ptr+j) == serial k j do throw (IO.userError s!"wrong result {k} byte {i}")

def post (m : Bytes) (worker : Bool) (k : W) : IO Bytes := do
  let old := load32 m middle &&& 3
  let owner := load32 m back
  let ptr := pool + 960*owner
  let filled := fun a => if ptr ≤ a && a < ptr+960 then serial k (a-ptr) else m a
  let pc := (postSite worker).pc
  let t ← untilPC (task filled pc) (pc + if worker then 16 else 8)
  unless load32 t.mem middle == 4+owner && load32 t.mem back == old &&
         load32 t.mem front == load32 m front && load32 t.mem array == pool do
    throw (IO.userError "post changed wrong owner")
  return t.mem

-- Complete twelve consecutive listed copies and the destination copy,
-- then give that same memory to the producer and consumer. Use distinct
-- stack bytes and sentinel bytes throughout the rest of each result.
def copies : IO Unit := do
  for worker in [true,false] do
    let mut m := store32 (store32 (store32 (store32 (store32 (fun _ => 0xa5)
        array pool) front 1) back 0) middle 2) (pool+412) 0
    for k in [:13] do
      let listed := k < 12
      let ptr := sp + if listed then 168 else 112
      let filled := fun a => if ptr ≤ a && a < ptr+40 then serial (UInt32.ofNat k) (a-ptr) else m a
      let start : W := if listed then 0x4010567c else 0x40105b10
      let t := ((task filled start).setX 2 sp).setX 8 pool
      let v ← untilPC t (if listed then 0x401056cc else 0x40105b4c)
      m := v.mem
      unless load32 m (pool+412) == UInt32.ofNat (min (k+1) 12) do
        throw (IO.userError s!"incorrect count after copy {k}")
    let pc := (postSite worker).pc
    let written ← untilPC (task m pc) (pc + if worker then 16 else 8)
    let received ← untilPC (task written.mem (Reader.site.pc-8)) (Reader.site.pc+42)
    let ptr := load32 received.mem current
    unless ptr == pool do throw (IO.userError "wrong buffer after worker copies")
    for i in [:960] do
      let expected : UInt8 := if i < 412 then 0xa5 else if i == 412 then 12
        else if i < 416 then 0 else if i < 896 then
          serial (UInt32.ofNat ((i-416)/40)) (UInt32.ofNat ((i-416)%40))
        else if i < 920 then 0xa5 else serial 12 (UInt32.ofNat (i-920))
      unless received.mem (ptr+UInt32.ofNat i) == expected do
        throw (IO.userError s!"wrong delivered byte {i}")
  IO.println "26 worker copies through both publication paths agree"

def projection : IO Unit := do
  for x in [0,1,1820000000,1820000001,2000000000,2400000000,0xffffffff] do
    let m := store32 (store32 (fun _ => 0xab) (sp+104) x) (sp+108) 0xbad0beef
    let s := ((task m Score.startPC).setX 2 sp).setX 9 (pool+12)
    let some (pc,n) := Score.project s (fun _ => 0x7f)
      | throw (IO.userError "score projection stopped early")
    unless pc == 0x40104bce && load32 n (pool+24) == x &&
        n pool == (if x == 0 then 0xab else 0x7f) do
      throw (IO.userError s!"wrong projected store for {x}")
  IO.println "7 score projections agree with the integer source"

def check : IO Unit := do
  projection
  copies
  let mut count := 0
  for r in [0,1,2] do
    for w in [0,1,2] do
      if r == w then continue
      let mid : W := 3-r-w
      let init := store32 (store32 (store32 (fun a => serial 0 (a-(pool+960*r))) front r) back w) array pool
      let empty := store32 init middle mid
      let t ← untilPC (task empty (Reader.site.pc-8)) idle
      unless load32 t.mem front == r && load32 t.mem middle == mid do
        throw (IO.userError "empty poll consumed a slot")
      for fresh in [0,4] do
        for worker in [true,false] do
          for extra in [:5] do
            let initial := store32 init middle (mid+fresh)
            let mut m ← post initial worker 1
            let u ← untilPC (task m (Reader.site.pc-8)) (Take.pc+12)
            m := u.mem
            for k in [:extra] do m ← post m worker (UInt32.ofNat (k+2))
            expect m (pool+960*r) 0
            let v ← untilPC {u with mem := m} (Reader.site.pc+42)
            let index := if extra%2 == 0 then w else mid
            let ptr := pool + 960*index
            unless load32 v.mem middle == r && load32 v.mem front == index &&
                   load32 v.mem current == ptr && load32 v.mem back == load32 m back do
              throw (IO.userError s!"stale exchange after {extra} replacements")
            expect v.mem ptr (UInt32.ofNat (extra+1))
            let later ← post (← post v.mem worker 20) worker 21
            expect later ptr (UInt32.ofNat (extra+1))
            count := count+1
  unless count == 120 do throw (IO.userError "incomplete interleaving matrix")
  IO.println s!"{count} linked publication schedules and 6 empty polls agree"
end RelayReplay
