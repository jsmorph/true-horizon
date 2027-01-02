import rv32.glide.WorkerScoreEnd
import rv32.glide.WorkerReturnMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

abbrev M := WorkerTime.M
abbrev R := Fin 32
def entry : W := WorkerScore.exit
def body : Slice := ⟨entry,glideApp% 0x40104bce 28,glideElf% 0x40104bce 28⟩

inductive Op where
  | restore (op : WorkerReturn.Op)
  | floatStore (v a : R) (k : W)
  | byteStore (v a : R) (k : W)
  deriving DecidableEq

def decode (w : W) : Option Op := do
  let n := w.toNat
  if n%4 == 0 && n < 65536 && n/8192 == 7 then
    return .floatStore (P4.field 32 (n/4%8+8)) (P4.field 32 (n/128%8+8))
      (UInt32.ofNat (n/32%2*64+n/1024%8*8+n/64%2*4))
  if n%128 == 35 && n/4096%8 == 0 then
    return .byteStore (P4.field 32 (n/1048576)) (P4.field 32 (n/32768))
      (sext 12 (n/33554432*32+n/128%32))
  return .restore (← WorkerReturn.decode w)

def schedule : List (W × Op) :=
  [(entry,.restore (.restore 1 156)),(0x40104bd0,.restore (.restore 8 152)),
   (0x40104bd2,.floatStore 10 9 0),(0x40104bd4,.floatStore 15 9 4),
   (0x40104bd6,.byteStore 15 9 8),(0x40104bda,.restore (.restore 19 140)),
   (0x40104bdc,.restore (.floatRestore 8 124)),(0x40104bde,.restore (.floatRestore 9 120)),
   (0x40104be0,.restore (.floatRestore 18 116)),(0x40104be2,.restore (.move 10 9)),
   (0x40104be4,.restore (.restore 9 148)),(0x40104be6,.restore (.pop 160)),
   (0x40104be8,.restore (.ret 1))]

def words := (Geo.splitWords entry body.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

theorem linked : body.ok 28 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind decode = some row.2)) = true := by
  decide +kernel

def execute (m : M) : Op → M
  | .restore op => WorkerReturn.execute m op
  | .floatStore v a k =>
    ⟨{m.cpu with pc := m.cpu.pc+2,mem := store32 m.cpu.mem (m.cpu.x a+k) (m.fp.reg v)},m.fp⟩
  | .byteStore v a k =>
    ⟨{m.cpu with pc := m.cpu.pc+4,mem := patch m.cpu.mem (m.cpu.x a+k) (m.cpu.x v) 1},m.fp⟩

def access (p : Platform) (m : M) : Op → Bool
  | .restore op => WorkerReturn.access p m op
  | .floatStore _ a k => Span.normal p (m.cpu.x a+k) 4
  | .byteStore _ a k => Span.normal p (m.cpu.x a+k) 1

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let op ← decode w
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
    change decode w = some op at h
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

end GlideRV.Bridge.Glue.Flow.SpareReturn
