import vsim.pair.proof.State
import vsim.pair.proof.Reference

open P4 GlideRV
namespace VSIM.Pair
open Imu.Deadline (Epoch)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

-- A receiver handle is interpreted by an arbitrary injective name table.
structure Names where
  name : W → String
  unique : ∀ a b, name a = name b → a = b

def named (n : Names) (x : Words) (k : Key) : Imu.Deadline.Key :=
  ⟨n.name (x 2),(x 3).toNat,k.week.toNat,k.tow.toNat⟩
def epoch (n : Names) (x : Words) (s : Side) (through : Nat) : Epoch :=
  let z := readSlot x s
  ⟨named n x z.key,z.t.us,250000,through⟩
def packet (n : Names) (x : Words) : Packet :=
  ⟨⟨n.name (x 37),(x 38).toNat,(x 40).toNat,(x 41).toNat⟩,(now x).us,
    if x 39 == 2 then .pvt else .cov,x 44 == 1,x 45⟩
def packets (n : Names) (xs : List Words) := (xs.filter part).map (packet n)

theorem key_eq {n : Names} {x : Words} {k : Key} :
    (packet n x).key = named n x k ↔ mine x = true ∧ key x = k := by
  have inj (a b) : n.name a = n.name b ↔ a = b := ⟨n.unique a b,fun h => h ▸ rfl⟩
  cases k
  simp [packet,named,mine,key,inj,UInt32.toNat_inj,and_assoc]

theorem same_key {n : Names} {x s t} (b : busy x s = true) :
    (packet n x).key = (epoch n x s t).key ↔ mine x = true ∧ hit x s = true := by
  rw [epoch,key_eq]
  cases hk : (readSlot x s).key
  simp [hit,b,hk,key]

theorem binding {n : Names} {x y} (step : StepRule x y) (k : Key) :
    named n y k = named n x k := by simp [named,(fields step).rx,(fields step).boot]

-- A numeric rank distinguishes all week/tow pairs, including the transition
-- from the last millisecond of one expanded GPS week to zero in the next.
def rank (k : Key) := k.week.toNat * 4294967296 + k.tow.toNat
theorem ranked (a b : Key) : before a b = true ↔ rank a < rank b := by
  have := UInt32.toNat_lt a.tow
  have := UInt32.toNat_lt b.tow
  simp [before,rank,UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj]
  omega
def past (x : Words) (k : Key) := x 4 = 1 ∧ rank k ≤ rank (high x)

theorem advance {x y} (step : StepRule x y) (k : Key) (p : past x k) : past y k := by
  rw [past,(fields step).armed,(fields step).latest]
  cases a : opened x
  · simpa [chooseK,past] using p
  · have inc := (arm_ok a).1
    simp [future,p.1,ranked] at inc
    simp [chooseK]
    exact Nat.le_trans p.2 (Nat.le_of_lt inc)

theorem open_high {x y} (step : StepRule x y) (o : opened x = true) :
    past y (key x) := by
  simp [past,(fields step).armed,(fields step).latest,o,chooseK]
theorem future_new {x k} (o : opened x = true) (h : past x k) :
    rank k < rank (key x) := by
  have f := (arm_ok o).1
  simp [future,h.1,ranked] at f
  exact Nat.lt_of_le_of_lt h.2 f

-- Every observed key of this binding is bounded by the last scheduled key.
-- This includes keys whose slots have already been reused.
def NoFuture (n : Names) (x : Words) (xs : List Words) :=
  ∀ k, ∀ r ∈ packets n xs, r.key = named n x k → past x k

structure Sound (n : Names) (xs : List Words) (x : Words) (s : Side) : Prop where
  known : past x (readSlot x s).key
  exactTime : ((readSlot x s).t.plus 250000).us = (readSlot x s).t.us + 250000
  pending : seen x = true → (time x 10).us < (readSlot x s).t.us + 250000
  data : ∀ t, (readSlot x s).bag = summaryOf (epoch n x s t) (packets n xs)

structure Inv (n : Names) (xs : List Words) (x : Words) : Prop where
  range : NoFuture n x xs
  slots : ∀ s, busy x s = true → Sound n xs x s
  distinct : busy x .a = true → busy x .b = true →
    (readSlot x .a).key ≠ (readSlot x .b).key

theorem hit_key {x s} (h : hit x s = true) :
    busy x s = true ∧ key x = (readSlot x s).key := by
  simp [hit] at h
  exact ⟨h.1.1,by cases e : key x;cases g : (readSlot x s).key;simp [e,g] at h;grind⟩

theorem packet_past {x xs n} (inv : Inv n xs x) (a : ok x = true) (p : part x = true) :
    past x (key x) := by
  cases h : found x
  · have u := (safe a).2.2.2.2.1
    simp [unarmed,p,h,future] at u
    exact ⟨u.1,Nat.le_of_not_lt (fun lt => by have := (ranked _ _).mpr lt; simp [u.2] at this)⟩
  · have f (s : Side) (v : hit x s = true) : past x (key x) := by
      rw [(hit_key v).2]
      exact (inv.slots s (hit_key v).1).known
    rcases Bool.or_eq_true_iff.mp h with v|v
    · exact f .a v
    · exact f .b v

theorem packet_log (n : Names) (xs : List Words) (x : Words) :
    packets n (xs ++ [x]) = packets n xs ++ (if part x then [packet n x] else []) := by
  cases h : part x <;> simp [packets,h]

theorem range_step {x y xs n} (inv : Inv n xs x) (step : StepRule x y) (l : lock x = false) :
    NoFuture n y (xs ++ [x]) := by
  intro k r mem eq
  rw [binding step] at eq
  apply advance step
  rw [packet_log,List.mem_append] at mem
  rcases mem with h|h
  · exact inv.range k r h eq
  · split at h
    · rename_i p
      simp only [List.mem_singleton] at h
      subst r
      obtain ⟨m,rfl⟩ := key_eq.mp eq
      exact packet_past inv (by simp [ok,m,l]) p
    · contradiction

theorem summary_new {x xs n} (inv : Inv n xs x) (o : opened x = true) (t : Nat) :
    summaryOf ⟨named n x (key x),(now x).us,250000,t⟩ (packets n (xs ++ [x])) = empty := by
  have a : x 39 = 1 := by simpa [arm] using (Bool.and_eq_true_iff.mp o).2
  have none := fun r h => show (r : Packet).key ≠ named n x (key x) from fun eq =>
    Nat.lt_irrefl _ (future_new o (inv.range _ r h eq))
  rw [packet_log,show part x = false by simp [part,a]]
  simp only [Bool.false_eq_true,↓reduceIte,List.append_nil]
  generalize packets n xs = records at none ⊢
  induction records with
  | nil => rfl
  | cons r rs ih =>
    have k := none r (by simp)
    have tail := ih (fun q h => none q (by simp [h]))
    simpa [summaryOf,Imu.Deadline.early,Imu.Deadline.windowed,k] using tail

end VSIM.Pair
