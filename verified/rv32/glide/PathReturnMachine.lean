import rv32.glide.WorkerTimeCopy
open P4
namespace GlideRV.Bridge.Glue.Flow.PathReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

abbrev M := WorkerReturn.M
abbrev Op := WorkerReturn.Op
def accepted : W := 0x4001e5e4
def common : W := 0x4001e44c
def body : Slice := ⟨common,glideApp% 0x4001e44c 30,glideElf% 0x4001e44c 30⟩
def pathTail : Slice := ⟨accepted,glideApp% 0x4001e5e4 6,glideElf% 0x4001e5e4 6⟩
def words := ((Geo.splitWords common body.app).getD []) ++
    ((Geo.splitWords accepted pathTail.app).getD [])
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def sharedSchedule : List (W × Op) :=
  [(common,.restore 1 76), (0x4001e44e,.move 10 8),
   (0x4001e450,.restore 8 72), (0x4001e452,.restore 9 68),
   (0x4001e454,.restore 18 64), (0x4001e456,.restore 19 60),
   (0x4001e458,.floatRestore 8 44), (0x4001e45a,.floatRestore 9 40),
   (0x4001e45c,.floatRestore 18 36), (0x4001e45e,.floatRestore 19 32),
   (0x4001e460,.floatRestore 20 28), (0x4001e462,.floatRestore 21 24),
   (0x4001e464,.floatRestore 22 20), (0x4001e466,.pop 80),(0x4001e468,.ret 1)]
def extraSchedule : List (W × Op) :=
  [(accepted,.floatRestore 23 16),(0x4001e5e6,.floatRestore 24 12)]
def checkedOperations := sharedSchedule ++ extraSchedule

theorem linked : body.ok 30 = true ∧ pathTail.ok 6 = true ∧
    words.map Prod.fst = checkedOperations.map Prod.fst ++ [0x4001e5e8] ∧
    checkedOperations.all (fun row => decide ((image row.1).bind WorkerReturn.decode = some row.2)) = true ∧
    (image 0x4001e5e8).bind (Span.parse 0x4001e5e8) = some (.jump common) := by
  decide +kernel

theorem fetch {p : Platform} {code : Code} {m : M} {pc : W} {op : Op}
    (inst : Installed code) (loc : m.cpu.pc = pc) (row : (pc,op) ∈ checkedOperations)
    (mapped : WorkerReturn.access p m op = true) :
    WorkerReturn.tick p code m = some (WorkerReturn.execute m op) := by
  have h := of_decide_eq_true (List.all_eq_true.mp linked.2.2.2.1 _ row)
  cases img : image pc with
  | none => rw [img] at h;contradiction
  | some w =>
    have got := inst pc w img
    rw [img] at h
    change WorkerReturn.decode w = some op at h
    unfold WorkerReturn.tick
    rw [loc,got]
    simp only [Option.bind_eq_bind,Option.bind,h,mapped,guard,↓reduceIte,pure]

theorem trace {p : Platform} {code : Code} (inst : Installed code) (m : M) (xs : List (W × Op))
    (members : ∀ row, row ∈ xs → row ∈ checkedOperations) (ok : WorkerReturn.Ready p m xs) :
    WorkerReturn.run p code xs.length m = some (WorkerReturn.follow m xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨pc,op⟩ := a
    obtain ⟨loc,map,next⟩ := ok
    simp only [List.length_cons,WorkerReturn.run]
    rw [fetch inst loc (members _ (by simp)) map]
    simp only [Option.bind,WorkerReturn.follow]
    exact ih _ (fun row h => members row (by simp [h])) next

theorem jump {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (pc : m.cpu.pc = 0x4001e5e8) :
    Span.tick p code WorkerTime.quietEnv WorkerTime.quietCalls m = some (WorkerTime.jump m common) := by
  have w : image 0x4001e5e8 = some 0xb595 := by decide +kernel
  have installed := inst _ _ w
  unfold Span.tick
  rw [pc,installed]
  rfl

def sharedOffsets : List W := [76,72,68,64,60,44,40,36,32,28,24,20]
def Mapped (p : Platform) (m : M) := ∀ k, k ∈ sharedOffsets → Span.normal p (m.cpu.x 2+k) 4 = true

theorem sharedReady (p : Platform) (m : M) (pc : m.cpu.pc = common) (ok : Mapped p m) :
    WorkerReturn.Ready p m sharedSchedule := by
  apply WorkerReturn.ready_shape
  rw [pc]
  simp only [sharedSchedule,WorkerReturn.Shape]
  repeat' apply And.intro
  all_goals first | exact True.intro | (apply ok;decide +kernel) | decide +kernel

theorem extraReady (p : Platform) (m : M) (pc : m.cpu.pc = accepted)
    (x : Span.normal p (m.cpu.x 2+16) 4 = true) (y : Span.normal p (m.cpu.x 2+12) 4 = true) :
    WorkerReturn.Ready p m extraSchedule := by
  apply WorkerReturn.ready_shape
  rw [pc]
  simp only [extraSchedule,WorkerReturn.Shape]
  repeat' apply And.intro
  all_goals first | exact True.intro | exact x | exact y | decide +kernel

end GlideRV.Bridge.Glue.Flow.PathReturn
