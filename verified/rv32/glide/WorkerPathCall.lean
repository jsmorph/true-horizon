import rv32.glide.PathReturnProof
open P4
namespace GlideRV.Bridge.Glue.Flow.PathCall
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

abbrev M := WorkerReturn.M
abbrev R := Fin 32
def entry : W := 0x40104fd4
def target : W := 0x4001e34e
def body : Slice := ⟨entry,glideApp% 0x40104fd4 12,glideElf% 0x40104fd4 12⟩
def words := (Geo.splitWords entry body.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

inductive Op where
  | fcopy (d a : R)
  | move (d a : R)
  | stackArg (d : R) (k : W)
  | jal (pc : W)
  deriving DecidableEq

def decode (pc w : W) : Option Op := do
  let n := w.toNat
  let d := P4.field 32 (n/128)
  let a := P4.field 32 (n/32768)
  let b := P4.field 32 (n/1048576)
  if n%4 == 3 then
    if n%128 == 83 && n/33554432 == 16 && n/4096%8 == 0 && a == b then
      return .fcopy d a
    let .jal r i j k l ← P4.decode w | none
    guard (r == 1)
    return .jal (pc+jOffset i j k l)
  if n%4 == 0 && n/8192 == 0 && n < 65536 then
    let k := UInt32.ofNat (n/2048%4*16+n/128%16*64+n/64%2*4+n/32%2*8)
    guard (k != 0)
    return .stackArg (P4.field 32 (n/4%8+8)) k
  let .mv d a ← short w | none
  return .move d a

def schedule : List (W × Op) :=
  [(entry,.fcopy 10 18),(0x40104fd8,.move 11 9),(0x40104fda,.stackArg 10 28),(0x40104fdc,.jal target)]

theorem linked : body.ok 12 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind (decode row.1) = some row.2)) = true := by
  decide +kernel

def execute (m : M) : Op → M
  | .fcopy d a => ⟨{m.cpu with pc := m.cpu.pc+4},Clamp.put m.fp d (m.fp.reg a)⟩
  | .move d a => WorkerTime.set m d (m.cpu.x a) 2
  | .stackArg d k => WorkerTime.set m d (m.cpu.x 2+k) 2
  | .jal to => Span.enter m to

def tick (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let i ← decode m.cpu.pc w
  return execute m i
def run (code : Code) : Nat → M → Option M
  | 0,m => some m
  | n+1,m => (tick code m).bind (run code n)

theorem fetched {code : Code} {m : M} {pc w : W} {op : Op}
    (inst : Installed code) (loc : m.cpu.pc = pc) (word : image pc = some w)
    (row : (pc,op) ∈ schedule) : tick code m = some (execute m op) := by
  have h := of_decide_eq_true (List.all_eq_true.mp linked.2.2 _ row)
  change (image pc).bind (decode pc) = some op at h
  rw [word] at h
  change decode pc w = some op at h
  unfold tick
  rw [loc,inst _ _ word]
  simp only [Option.bind_eq_bind,Option.bind,h,pure]

def called (m : M) :=
  execute (execute (execute (execute m (.fcopy 10 18)) (.move 11 9)) (.stackArg 10 28)) (.jal target)

structure Entered (m t : M) : Prop where
  pc : t.cpu.pc = target
  link : t.cpu.x 1 = WorkerTime.entry
  stack : t.cpu.x 2 = m.cpu.x 2
  field : t.cpu.x 8 = m.cpu.x 8
  ask : t.cpu.x 11 = m.cpu.x 9
  pathObject : t.cpu.x 10 = m.cpu.x 2+28
  bearing : t.fp.reg 10 = m.fp.reg 18
  distance : t.fp.reg 8 = m.fp.reg 8
  mem : t.cpu.mem = m.cpu.mem

theorem complete {code : Code} {m : M} (inst : Installed code) (pc : m.cpu.pc = entry) :
    run code 4 m = some (called m) ∧ Entered m (called m) := by
  let a := execute m (.fcopy 10 18)
  let b := execute a (.move 11 9)
  let c := execute b (.stackArg 10 28)
  have h1 : tick code m = some a :=
    fetched (pc:=entry) (op:=.fcopy 10 18) (w:=0x21290553) inst pc (by decide +kernel) (by decide +kernel)
  have h2 : tick code a = some b :=
    fetched (pc:=0x40104fd8) (op:=.move 11 9) (w:=0x85a6) inst
      (by change m.cpu.pc+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  have h3 : tick code b = some c :=
    fetched (pc:=0x40104fda) (op:=.stackArg 10 28) (w:=0x0868) inst
      (by change m.cpu.pc+4+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  have h4 : tick code c = some (called m) :=
    fetched (pc:=0x40104fdc) (op:=.jal target) (w:=0xb72190ef) inst
      (by change m.cpu.pc+4+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · simp only [run,h1,Option.bind,h2,h3,h4]
  · change m.cpu.pc+4+2+2+4 = _
    rw [pc]
    decide +kernel

end GlideRV.Bridge.Glue.Flow.PathCall
