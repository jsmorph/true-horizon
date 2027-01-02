import rv32.glide.PacketTailMachine
import rv32.glide.WorkerReturnMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

abbrev R := Fin 32
-- Model all five fflags bits for this routine. Other CSR state is not
-- modified by these instructions; no rounding-mode-dependent arithmetic
-- occurs here.
structure M where
  base : WorkerTime.M
  low : W
abbrev pc (m : M) := m.base.cpu.pc

def entry : W := 0x4000b208
def body : Slice := ⟨entry,glideApp% 0x4000b208 26,glideElf% 0x4000b208 26⟩
def limit : Slice := ⟨0x401e08ac,glideApp% 0x401e08ac 4,dataWord% 0x401e08ac⟩

inductive Op where
  | abs (d a : R)
  | readFlags (d : R)
  | lui (d : R) (k : W)
  | flw (d a : R) (k : W)
  | le (d a b : R)
  | writeFlags (a : R)
  | ret (a : R)
  deriving DecidableEq

def decode (w : W) : Option Op := do
  let n := w.toNat
  let d := P4.field 32 (n/128)
  let a := P4.field 32 (n/32768)
  let b := P4.field 32 (n/1048576)
  if n%4 == 3 then
    if n%128 == 83 && n/33554432 == 16 && n/4096%8 == 2 && a == b then
      return .abs d a
    if n%128 == 115 && n/4096%8 == 2 && n/1048576 == 1 && a == 0 then
      return .readFlags d
    if n%128 == 115 && n/4096%8 == 1 && n/1048576 == 1 && d == 0 then
      return .writeFlags a
    if n%128 == 83 && n/33554432 == 80 && n/4096%8 == 0 then
      return .le d a b
    if n%128 == 7 && n/4096%8 == 2 then
      return .flw d a (sext 12 (n/1048576))
    let .lui d k ← P4.decode w | none
    return .lui d (UInt32.ofNat (4096*k.val))
  let .ret a ← WorkerReturn.decode w | none
  return .ret a

def schedule : List (W × Op) :=
  [(entry,.abs 10 10),(0x4000b20c,.readFlags 15),(0x4000b210,.lui 14 0x401e1000),
   (0x4000b214,.flw 15 14 0xfffff8ac),(0x4000b218,.le 10 10 15),
   (0x4000b21c,.writeFlags 15),(0x4000b220,.ret 1)]

def words := (Geo.splitWords entry body.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

theorem linked : body.ok 26 = true ∧ limit.ok 4 = true ∧ limit.word = some 0x7f7fffff ∧
    words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind decode = some row.2)) = true := by
  decide +kernel

def flags (m : M) : W := m.low + if m.base.fp.invalid then 16 else 0
def execute (m : M) : Op → M
  | .abs d a => ⟨⟨{m.base.cpu with pc := m.base.cpu.pc+4},
      Clamp.put m.base.fp d (m.base.fp.reg a &&& 0x7fffffff)⟩,m.low⟩
  | .readFlags d => ⟨WorkerTime.set m.base d (flags m) 4,m.low⟩
  | .lui d k => ⟨WorkerTime.set m.base d k 4,m.low⟩
  | .flw d a k => ⟨WorkerTime.flw m.base d (load32 m.base.cpu.mem (m.base.cpu.x a+k)),m.low⟩
  | .le d a b => ⟨PacketTail.lessEqual m.base d a b,m.low⟩
  | .writeFlags a =>
    let v := m.base.cpu.x a
    ⟨⟨{m.base.cpu with pc := m.base.cpu.pc+4},
      {m.base.fp with invalid := v &&& 16 != 0}⟩,v &&& 15⟩
  | .ret a => ⟨WorkerReturn.execute m.base (.ret a),m.low⟩

def access (p : Platform) (m : M) : Op → Bool
  | .flw _ a k => Span.normal p (m.base.cpu.x a+k) 4
  | _ => true

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code (pc m)
  let op ← decode w
  guard (access p m op)
  return execute m op

def run (p : Platform) (code : Code) : Nat → M → Option M
  | 0,m => some m
  | n+1,m => (tick p code m).bind (run p code n)

theorem fetched {p : Platform} {code : Code} {m : M} {loc : W} {op : Op}
    (inst : Installed code) (atPC : pc m = loc) (row : (loc,op) ∈ schedule)
    (mapped : access p m op = true) : tick p code m = some (execute m op) := by
  have h := of_decide_eq_true (List.all_eq_true.mp linked.2.2.2.2 _ row)
  cases img : image loc with
  | none => rw [img] at h;contradiction
  | some w =>
    have got := inst loc w img
    rw [img] at h
    change decode w = some op at h
    unfold tick
    rw [atPC,got]
    simp only [Option.bind_eq_bind,Option.bind,h,mapped,guard,↓reduceIte,pure]

def follow : M → List (W × Op) → M
  | m, [] => m
  | m, (_,op)::xs => follow (execute m op) xs

def Ready (p : Platform) : M → List (W × Op) → Prop
  | _, [] => True
  | m, (loc,op)::xs => pc m = loc ∧ access p m op = true ∧ Ready p (execute m op) xs

theorem trace {p : Platform} {code : Code} (inst : Installed code) (m : M) (xs : List (W × Op))
    (members : ∀ row, row ∈ xs → row ∈ schedule) (ok : Ready p m xs) :
    run p code xs.length m = some (follow m xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨loc,op⟩ := row
    obtain ⟨atPC,map,next⟩ := ok
    simp only [List.length_cons,run]
    rw [fetched inst atPC (members _ (by simp)) map]
    simp only [Option.bind,follow]
    exact ih _ (fun row h => members row (by simp [h])) next

end GlideRV.Bridge.Glue.Flow.Finite
