import rv32.glide.PacketFlight
import rv32.glide.WorkerScoreMachine
import rv32.glide.WorkerPathCall
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketHead
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

abbrev M := WorkerTime.M
abbrev R := Fin 32
def entry : W := 0x4001e598
def cosPC : W := 0x401b835a
def cosReturn : W := 0x4001e5ac
def sinPC : W := 0x401b8464
def body : Slice := ⟨entry,glideApp% 0x4001e598 38,glideElf% 0x4001e598 38⟩
inductive Op where
  | copy (d a : R)
  | store (v a : R) (k bytes : W)
  | auipc (d : R) (k : W)
  | jalr (d a : R) (k : W)
  deriving DecidableEq

def decode (pc w : W) : Option Op := do
  if let some (.fcopy d a) := PathCall.decode pc w then return .copy d a
  if let some (.floatStore v a k bytes) := PacketTail.decode pc w then return .store v a k bytes
  match ← WorkerScore.decode pc w with
  | .auipc d k => return .auipc d k
  | .jalr d a k => return .jalr d a k
  | _ => none

def first : List (W × Op) :=
  [(entry,.copy 10 9),(0x4001e59c,.store 24 8 0 4),(0x4001e5a0,.store 23 8 4 4),
   (0x4001e5a4,.auipc 1 0x19a000),(0x4001e5a8,.jalr 1 1 0xfffffdb6)]
def second : List (W × Op) :=
  [(cosReturn,.copy 15 10),(0x4001e5b0,.copy 10 9),(0x4001e5b4,.store 15 8 8 2),
   (0x4001e5b6,.auipc 1 0x19a000),(0x4001e5ba,.jalr 1 1 0xfffffeae)]
def schedule := first ++ second
def words := (Geo.splitWords entry body.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

theorem linked : body.ok 38 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind (decode row.1) = some row.2)) = true := by
  decide +kernel

def execute (m : M) : Op → M
  | .copy d a => PathCall.execute m (.fcopy d a)
  | .store v a k bytes => PacketTail.save m (m.cpu.x a) (m.fp.reg v) k bytes
  | .auipc d k => WorkerTime.set m d (m.cpu.pc+k) 4
  | .jalr d a k => WorkerTime.jump (WorkerTime.set m d (m.cpu.pc+4) 4)
      ((m.cpu.x a+k) &&& 0xfffffffe)

def access (p : Platform) (m : M) : Op → Bool
  | .store _ a k _ => Span.normal p (m.cpu.x a+k) 4
  | _ => true

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let op ← decode m.cpu.pc w
  guard (access p m op)
  return execute m op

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
  | cons row xs ih =>
    obtain ⟨pc,op⟩ := row
    obtain ⟨loc,map,next⟩ := ok
    simp only [List.length_cons,run]
    rw [fetched inst loc (members _ (by simp)) map]
    simp only [Option.bind,follow]
    exact ih _ (fun row h => members row (by simp [h])) next

end GlideRV.Bridge.Glue.Flow.PacketHead
