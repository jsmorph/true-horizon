import vsim.pair.proof.Spec
import Imu.Deadline
open P4 GlideRV Imu.Deadline
namespace VSIM.Pair
set_option maxHeartbeats 2000000

abbrev Packet := Record W
def present : List Packet → W | [] => 0 | _::_ => 1
def firstId : List Packet → W | [] => 0 | r::_ => r.data
def clean : List Packet → Bool | [] => true | [r] => r.valid | _ => false
def compress (e : Bool) (p c : List Packet) : Bag :=
  ⟨present p,firstId p,present c,firstId c,flag (e || !clean p || !clean c)⟩
def summaryOf (e : Epoch) (xs : List Packet) : Bag :=
  compress (xs.any (early e)) (xs.filter (windowed e .pvt)) (xs.filter (windowed e .cov))

theorem no_record (b : Bag) (a v p : Bool) (id : W) :
    ingest b false a v p id = b := by simp [ingest]

theorem add_early (a : Bool) (p c : List Packet) (v k : Bool) (id : W) :
    ingest (compress a p c) true true v k id = compress true p c := by
  simp [ingest,compress,flag]

theorem add_pvt (a : Bool) (p c : List Packet) (r : Packet) :
    ingest (compress a p c) true false r.valid true r.data = compress a (p ++ [r]) c := by
  cases p with
  | nil => cases v : r.valid <;> simp [ingest,compress,flag,present,firstId,clean,v]
  | cons p ps => cases ps <;> simp [ingest,compress,flag,present,firstId,clean]
theorem add_cov (a : Bool) (p c : List Packet) (r : Packet) :
    ingest (compress a p c) true false r.valid false r.data = compress a p (c ++ [r]) := by
  cases c with
  | nil => cases v : r.valid <;> simp [ingest,compress,flag,present,firstId,clean,v]
  | cons c cs => cases cs <;> simp [ingest,compress,flag,present,firstId,clean]

-- The three filters come from Imu.Deadline. Multiplicity matters even when
-- two records have identical payloads and IDs.
theorem extend (e : Epoch) (xs : List Packet) (r : Packet) :
    summaryOf e (xs ++ [r]) =
    ingest (summaryOf e xs) (decide (r.key = e.key ∧ r.arrival ≤ e.t + e.delay))
      (decide (r.arrival < e.t)) r.valid (decide (r.kind = .pvt)) r.data := by
  simp only [summaryOf,List.filter_append,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
  by_cases k : r.key = e.key
  · by_cases a : r.arrival < e.t
    · have d : r.arrival ≤ e.t + e.delay := by omega
      simp [early,windowed,k,a,d,Nat.not_le.mpr a,add_early]
    · have ge := Nat.le_of_not_lt a
      by_cases d : r.arrival ≤ e.t + e.delay
      · cases h : r.kind <;> simp [early,windowed,k,a,ge,d,h,add_pvt,add_cov]
      · simp [early,windowed,a,d,no_record]
  · simp [early,windowed,k,no_record]

def ids (b : Bag) : Option (W × W) :=
  if accepted b then some (b.pvt,b.cov) else none
def project : Decision W → Option (W × W)
  | .eligible p c => some (p.data,c.data)
  | _ => none

theorem summary_exact (e : Epoch) (closed : e.t + e.delay ≤ e.through) (xs : List Packet) :
    ids (summaryOf e xs) = project (observation e xs) := by
  rw [observation_closed closed]
  simp only [summaryOf,Imu.Deadline.any_eq_isEmpty,decided]
  generalize xs.filter (early e) = bad
  generalize xs.filter (windowed e .pvt) = p
  generalize xs.filter (windowed e .cov) = c
  rcases bad with _ | ⟨b,bs⟩
  · rcases p with _ | ⟨p, _ | ⟨p',ps⟩⟩ <;> rcases c with _ | ⟨c, _ | ⟨c',cs⟩⟩ <;>
      simp [ids,accepted,compress,present,clean,flag,project,firstId]
    cases hp : p.valid <;> cases hc : c.valid <;> simp
  · simp [ids,accepted,compress,flag,project]

theorem unaffected (e : Epoch) (xs : List Packet) (r : Packet)
    (h : r.key ≠ e.key ∨ e.t + e.delay < r.arrival) :
    summaryOf e (xs ++ [r]) = summaryOf e xs := by
  rw [extend]
  have : ¬ (r.key = e.key ∧ r.arrival ≤ e.t + e.delay) := by
    rintro ⟨k,t⟩
    rcases h with h|h
    · exact h k
    · omega
  simp [this,no_record]
end VSIM.Pair
