import rv32.glide.WorkerTimeReturn
import rv32.glide.ThroughCopy
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerReturn
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

variable {p : Platform} {σ : Nat → W} {code : Code} {m : M} {listed : Bool} {dest : W}

def fieldOffset (listed : Bool) : W := if listed then 168 else 112
def expectedField (m : M) (listed : Bool) := m.cpu.x 2+208+fieldOffset listed

structure Frame (m : M) (listed : Bool) (dest : W) : Prop where
  stackFits : (m.cpu.x 2).toNat + 416 ≤ 2^32
  field : m.cpu.x 8 = expectedField m listed
  owner : load32 m.cpu.mem (m.cpu.x 2+200) = dest
  link : load32 m.cpu.mem (m.cpu.x 2+204) = Flow.returnPC listed

theorem savedOwner (frame : Frame m listed dest) :
    load32 (timeMemory m) (m.cpu.x 2+200) = dest := by
  have fit := frame.stackFits
  have atSp : (m.cpu.x 2+200).toNat = (m.cpu.x 2).toNat+200 := by
    rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by simp only [UInt32.reduceToNat];omega)]
    rfl
  have atField : (m.cpu.x 8+28).toNat =
      (m.cpu.x 2).toNat + (if listed then 404 else 348) := by
    rw [frame.field]
    cases listed with
    | true =>
      change (m.cpu.x 2+208+168+28).toNat = _
      rw [UInt32.add_assoc,UInt32.add_assoc]
      change (m.cpu.x 2+404).toNat = _
      rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by simp only [UInt32.reduceToNat];omega)]
      rfl
    | false =>
      change (m.cpu.x 2+208+112+28).toNat = _
      rw [UInt32.add_assoc,UInt32.add_assoc]
      change (m.cpu.x 2+348).toNat = _
      rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by simp only [UInt32.reduceToNat];omega)]
      rfl
  unfold timeMemory
  exact (Dwell.load_other (p:=m.cpu.x 8+28) (q:=m.cpu.x 2+200)
    (by rw [atField]; cases listed <;> simp <;> omega) (by rw [atSp];omega)
    (by rw [atSp,atField];cases listed <;> simp <;> omega) m.cpu.mem
      (WorkerTime.seconds (m.fp.reg 8) (WorkerTime.ground m))).trans frame.owner

theorem copyEntry {q : M} (frame : Frame m listed dest) (out : Returned m q) :
    q.cpu.pc = Flow.returnPC listed ∧ q.cpu.x 8 = dest ∧ Work.src q.cpu listed 7 = m.cpu.x 8+28 := by
  refine ⟨?_,out.savedOwner.trans (savedOwner frame),?_⟩
  · rw [out.pc,frame.link]
    cases listed <;> rfl
  · change q.cpu.x 2+UInt32.ofNat ((if listed then 168 else 112)+4*7) = _
    rw [out.sp,frame.field]
    cases listed <;> simp only [expectedField,fieldOffset,ite_true,Bool.false_eq_true,ite_false,UInt32.add_assoc] <;> rfl

-- The copy's entry state is the actual output of both linked phases.
-- The destination and layout conditions are independent of the seconds
-- value and the score. No arbitrary time-word premise is used.
theorem through_time_copy (listed : Bool) (dest : W)
    (timeCode : WorkerTime.Installed code) (returnCode : Installed code)
    (copyCode : if listed then Work.Listed.Loaded code else Work.Destination.Loaded code)
    (pc : m.cpu.pc = WorkerTime.entry) (timeAccess : WorkerTime.Access p m.cpu)
    (returnAccess : Mapped p m) (frame : Frame m listed dest)
    (ranges : ∀ q, Returned m q → Work.Ranges p q.cpu listed) :
    ∃ q t, timeThenReturn p code m = some q ∧ Returned m q ∧
      Work.Ranges p q.cpu listed ∧ Work.Stored p σ code q.cpu t listed (Flow.copyEnd listed) ∧
      q.cpu.x 8 = dest ∧ load32 t.mem (Work.dst q.cpu listed 7) =
        WorkerTime.seconds (m.fp.reg 8) (WorkerTime.ground m) := by
  obtain ⟨q,ran,out⟩ := time_and_return timeCode returnCode pc timeAccess returnAccess
  obtain ⟨qpc,owner,src⟩ := copyEntry frame out
  have ok := ranges q out
  have copied : ∃ t, Work.Stored p σ code q.cpu t listed (Flow.copyEnd listed) := by
    cases listed with
    | true => exact Work.Listed.copy_image σ copyCode qpc ok
    | false => exact Work.Destination.copy_image σ copyCode qpc ok
  obtain ⟨t,d⟩ := copied
  refine ⟨q,t,ran,out,ok,d,owner,?_⟩
  rw [(d.result ok).2.1 7 (by decide),Work.word,src,out.mem,timeMemory]
  exact Dwell.load_same _ _ _

end GlideRV.Bridge.Glue.Flow.WorkerReturn
