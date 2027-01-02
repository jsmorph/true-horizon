import rv32.glide.WorkerTimeEnd
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

abbrev M := WorkerTime.M
abbrev R := Fin 32
def entry : W := WorkerTime.exit
def body : Slice := ⟨entry,glideApp% 0x40105014 40,glideElf% 0x40105014 40⟩

inductive Op where
  | move (d a : R)
  | restore (d : R) (offset : W)
  | floatRestore (d : R) (offset : W)
  | pop (n : W)
  | ret (a : R)
  deriving DecidableEq

def decode (w : W) : Option Op := do
  let n := w.toNat
  guard (n < 65536)
  if n%4 == 2 && n/8192 == 3 then
    return .floatRestore (P4.field 32 (n/128))
      (UInt32.ofNat (n/4%4*64+n/4096%2*32+n/16%8*4))
  if n%4 == 1 && n/8192 == 3 && n/128%32 == 2 then
    return .pop (sext 10 (n/4096%2*512+n/8%4*128+n/32%2*64+n/4%2*32+n/64%2*16))
  if n%4 == 2 && n/4096 == 8 && n/4%32 == 0 && n/128%32 != 0 then
    return .ret (P4.field 32 (n/128))
  if let some (r,off) := stackOp w then return .restore r off
  let .mv d a ← short w | none
  return .move d a

def schedule : List (W × Op) :=
  [(entry,.move 10 8),
   (0x40105016,.restore 8 200), (0x40105018,.restore 9 196),
   (0x4010501a,.restore 18 192), (0x4010501c,.restore 19 188),
   (0x4010501e,.restore 20 184), (0x40105020,.restore 21 180),
   (0x40105022,.restore 22 176), (0x40105024,.restore 23 172),
   (0x40105026,.restore 24 168), (0x40105028,.restore 25 164),
   (0x4010502a,.restore 26 160), (0x4010502c,.restore 27 156),
   (0x4010502e,.floatRestore 8 140), (0x40105030,.floatRestore 9 136),
   (0x40105032,.floatRestore 18 132), (0x40105034,.floatRestore 19 128),
   (0x40105036,.floatRestore 20 124), (0x40105038,.pop 208),
   (0x4010503a,.ret 1)]

def words := (Geo.splitWords entry body.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

theorem linked : body.ok 40 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind decode = some row.2)) = true := by
  decide +kernel

def execute (m : M) : Op → M
  | .move d a => WorkerTime.set m d (m.cpu.x a) 2
  | .restore d k => WorkerTime.set m d (load32 m.cpu.mem (m.cpu.x 2+k)) 2
  | .floatRestore d k => ⟨{m.cpu with pc := m.cpu.pc+2},
      Clamp.put m.fp d (load32 m.cpu.mem (m.cpu.x 2+k))⟩
  | .pop n => WorkerTime.set m 2 (m.cpu.x 2+n) 2
  | .ret a => WorkerTime.jump m (m.cpu.x a &&& 0xfffffffe)
def access (p : Platform) (m : M) : Op → Bool
  | .restore _ k | .floatRestore _ k => Span.normal p (m.cpu.x 2+k) 4
  | _ => true

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let i ← decode w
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
  | none => rw [img] at h; contradiction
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
  | cons a xs ih =>
    obtain ⟨pc,op⟩ := a
    obtain ⟨loc,map,next⟩ := ok
    simp only [List.length_cons,run]
    rw [fetched inst loc (members _ (by simp)) map]
    simp only [Option.bind,follow]
    exact ih _ (fun row h => members row (by simp [h])) next

end GlideRV.Bridge.Glue.Flow.WorkerReturn
