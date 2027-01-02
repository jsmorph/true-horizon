import rv32.glide.FlightTimeCopy
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

abbrev M := WorkerTime.M
abbrev R := Fin 32

def entry : W := 0x4001e5be
def body : Slice := ⟨entry,glideApp% 0x4001e5be 38,glideElf% 0x4001e5be 38⟩

inductive Op where
  | minimum (d a b : R)
  | lessEqual (d a b : R)
  | floatStore (v a : R) (k bytes : W)
  | store (v a : R) (k : W)
  | move (d a : R)
  | jal (pc : W)
  deriving DecidableEq

def decode (pc w : W) : Option Op := do
  let n := w.toNat
  let d := P4.field 32 (n/128)
  let a := P4.field 32 (n/32768)
  let b := P4.field 32 (n/1048576)
  if n%4 == 3 then
    if n%128 == 83 && n/33554432 == 20 && n/4096%8 == 0 then
      return .minimum d a b
    if n%128 == 83 && n/33554432 == 80 && n/4096%8 == 0 then
      return .lessEqual d a b
    if n%128 == 39 && n/4096%8 == 2 then
      return .floatStore b a (sext 12 (n/33554432*32+d.val)) 4
    let .jal r i j k l ← P4.decode w | none
    guard (r == 1)
    return .jal (pc+jOffset i j k l)
  if n < 65536 && n%4 == 0 then
    let v := P4.field 32 (n/4%8+8)
    let a := P4.field 32 (n/128%8+8)
    let k := UInt32.ofNat (n/32%2*64+n/1024%8*8+n/64%2*4)
    if n/8192 == 7 then return .floatStore v a k 2
    if n/8192 == 6 then return .store v a k
  let .mv d a ← short w | none
  return .move d a

def schedule : List (W × Op) :=
  [(entry,.minimum 15 21 8),(0x4001e5c2,.lessEqual 15 8 21),
   (0x4001e5c6,.floatStore 8 8 16 2),(0x4001e5c8,.floatStore 20 8 20 4),
   (0x4001e5cc,.floatStore 18 8 24 4),(0x4001e5d0,.floatStore 22 8 28 4),
   (0x4001e5d4,.floatStore 19 8 32 4),(0x4001e5d8,.floatStore 10 8 12 2),
   (0x4001e5da,.floatStore 15 8 36 2),(0x4001e5dc,.store 15 8 40),
   (0x4001e5de,.move 10 8),(0x4001e5e0,.jal Aircraft.address)]

def words := (Geo.splitWords entry body.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

theorem linked : body.ok 38 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind (decode row.1) = some row.2)) = true := by
  decide +kernel

def leWord (a b : W) := P4.flag (!Guard.nan a && !Guard.nan b && decide (Guard.ordered a ≤ Guard.ordered b))

def minimum (m : M) (d a b : R) :=
  WorkerTime.arithmetic m d (Clamp.pick true (m.fp.reg a) (m.fp.reg b))
    (Clamp.signaling (m.fp.reg a) || Clamp.signaling (m.fp.reg b))

def lessEqual (m : M) (d a b : R) : M :=
  ⟨{m.cpu.setX d (leWord (m.fp.reg a) (m.fp.reg b)) with pc := m.cpu.pc+4},
    {m.fp with invalid := m.fp.invalid || Guard.nan (m.fp.reg a) || Guard.nan (m.fp.reg b)}⟩

def save (m : M) (a v k bytes : W) : M :=
  ⟨{m.cpu with mem := store32 m.cpu.mem (a+k) v, pc := m.cpu.pc+bytes},m.fp⟩

def execute (m : M) : Op → M
  | .minimum d a b => minimum m d a b
  | .lessEqual d a b => lessEqual m d a b
  | .floatStore v a k bytes => save m (m.cpu.x a) (m.fp.reg v) k bytes
  | .store v a k => save m (m.cpu.x a) (m.cpu.x v) k 2
  | .move d a => WorkerTime.set m d (m.cpu.x a) 2
  | .jal pc => Span.enter m pc

def access (p : Platform) (m : M) : Op → Bool
  | .floatStore _ a k _ | .store _ a k => Span.normal p (m.cpu.x a+k) 4
  | _ => true

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let i ← decode m.cpu.pc w
  guard (access p m i)
  return execute m i
def run (p : Platform) (code : Code) : Nat → M → Option M
  | 0,m => some m
  | n+1,m => (tick p code m).bind (run p code n)

theorem fetched {p : Platform} {code : Code} {m : M} {pc : W} {op : Op}
    (inst : Installed code) (loc : m.cpu.pc = pc) (row : (pc,op) ∈ schedule)
    (mapped : access p m op = true) : tick p code m = some (execute m op) := by
  have h := of_decide_eq_true (List.all_eq_true.mp linked.2.2 _ row)
  cases img : image pc with
  | none => rw [img] at h;contradiction
  | some w =>
    have got := inst pc w img
    rw [img] at h
    change decode pc w = some op at h
    unfold tick
    rw [loc,got]
    simp only [Option.bind_eq_bind,Option.bind,h,mapped,guard,↓reduceIte,pure]

def follow : M → List (W × Op) → M
  | m, [] => m
  | m, (_,op)::xs => follow (execute m op) xs

def Ready (p : Platform) : M → List (W × Op) → Prop
  | _, [] => True
  | m, (pc,op)::xs => m.cpu.pc = pc ∧ access p m op = true ∧ Ready p (execute m op) xs

theorem trace {p : Platform} {code : Code} (inst : Installed code) (m : M) (xs : List (W × Op))
    (members : ∀ row, row ∈ xs → row ∈ schedule) (ok : Ready p m xs) :
    run p code xs.length m = some (follow m xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨pc,op⟩ := a
    obtain ⟨loc,map,next⟩ := ok
    simp only [List.length_cons,run]
    rw [fetched inst loc (members _ (by simp)) map]
    simp only [Option.bind,follow]
    exact ih _ (fun row h => members row (by simp [h])) next

end GlideRV.Bridge.Glue.Flow.PacketTail
