import rv32.glide.TerrainSpec
import rv32.glide.Selection
open P4 GlideRV.Stream
namespace GlideRV.Bridge
set_option maxHeartbeats 2000000

-- Indexed packet loads in the chooser. The first 49 words must still
-- equal their values on entry, even after the stack saves and the scan.
theorem At.indexed {c pc n r m} (h : At c pc n r m) (layout : Layout c)
    (d a k : Nat) (idx : W)
    (found : (c.code pc).bind decode = some (.lw (reg d) (reg a) (field 4096 k)))
    (bounds : (0 < d ∧ d < 32) ∧ a < 32 ∧ c.words = 53 ∧ c.baseReg = 10 ∧ (k = 20 ∨ k = 72 ∨ k = 144))
    (addr : r a = some (regs c.entry 10 + (idx <<< 2)))
    (hi : idx.toNat ≤ 12) (same : ∀ j, j < 49 → m j = c.input j) :
    At c (pc+4) (n+1) (put r d (c.input (k/4+idx.toNat))) m := by
  have l : k/4+idx.toNat < c.words := by omega
  rw [←same _ (by omega)]
  apply h.read layout d a k _ (regs c.entry 10 + (idx <<< 2)) found
    ⟨bounds.1,bounds.2.1,by unfold Context.size;omega⟩ addr
  have shift : (idx <<< 2) = UInt32.ofNat (4*idx.toNat) := by
    apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]
  have off : sext 12 (k%4096) = UInt32.ofNat (4*(k/4)) := by
    rcases bounds.2.2.2.2 with rfl|rfl|rfl <;> rfl
  rw [Context.slot,ite_eq_left l,bounds.2.2.2.1,shift,off,UInt32.add_assoc,
    ←UInt32.ofNat_add,Nat.mul_add,Nat.add_comm (4*idx.toNat)]

namespace Rank
def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,6,4⟩

structure Record (i : Regs) where
  value : Pair
  score : Pair
  level : On pc_levels app_levels levels [i 0,0] value
  key : On pc_priority app_priority priority [value.1,i 1,i 2,i 3,1] score

def Returned (c : Context) (n : Nat) (r : Record c.input) :=
  Completed c n [c.input 0,c.input 1,c.input 2,c.input 3,r.value.1,r.score.1]
end Rank

namespace Choose
def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,53,8⟩

structure Keys (c : Context) (xs : List W) : Prop extends Stable c xs where
  count : (c.input 0).toNat = xs.length
  size : xs.length ≤ 12
  incumbent : (c.input 1).toNat ≤ xs.length

structure Record (i : Regs) (xs : List W) where
  top : Pair
  vote : Pair
  gate : Pair
  scan : ReadArgs pc_bestScan app_bestScan bestScan [0,0,0,0,0,0,i 0] xs top
  settle : On pc_settleChoice app_settleChoice settleChoice
    [top.1,i 1,i (5+top.1.toNat),i (5+(i 1).toNat),i 2,i 3,i 4] vote
  use : On pc_thresholds app_thresholds thresholds [i (5+vote.1.toNat),1] gate

def sent (i : Regs) {xs} (r : Record i xs) :=
  ((i (18+r.vote.1.toNat)+4294901761)*r.gate.1+65535,i (36+r.vote.1.toNat)*r.gate.1)

def Returned (c : Context) (n : Nat) {xs} (r : Record c.input xs) :=
  Completed c n ((List.range 31).map c.input ++
    [r.top.1,r.vote.1,r.vote.2,c.input (18+r.vote.1.toNat),c.input (18+r.top.1.toNat)] ++
    (List.range 13).map (fun j => c.input (36+j)) ++
    [c.input 4,c.input 50,(sent c.input r).1,(sent c.input r).2])

private theorem bound (xs : List W) (n : Nat) (p : Nat × Nat) (h : p.1 ≤ n) :
    (best xs n p).1 ≤ n+xs.length := by
  induction xs generalizing n p with
  | nil => exact h
  | cons x xs ih =>
    rw [best,List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega]
    apply ih
    split
    · exact Nat.le_refl _
    · omega

theorem bestBound {xs count y}
    (scan : ReadArgs pc_bestScan app_bestScan bestScan [0,0,0,0,0,0,count] xs y)
    (size : xs.length ≤ 12) : y.1.toNat ≤ xs.length := by
  obtain ⟨_,call,_⟩ := scan
  have eq := congrArg Prod.fst (readPost bestScan_file.2.2 call (by omega))
  change y.1.toNat = (best xs 0 (0,0)).1 at eq
  rw [eq]
  simpa only [Nat.zero_add] using bound xs 0 (0,0) (by decide)

theorem voteBound {b i u v p s t y n}
    (settle : On pc_settleChoice app_settleChoice settleChoice [b,i,u,v,p,s,t] y)
    (top : b.toNat ≤ n) (inc : i.toNat ≤ n) : y.1.toNat ≤ n := by
  obtain ⟨x,h,args⟩ := settle
  simp at args
  have e := post settleChoice_file.2.2 h
  simp only [SettleChoiceRule,args] at e
  rw [e]
  split
  · exact inc
  · exact top

-- The bit sent by the actual thresholds instruction sequence controls
-- both the identifier and the unrounded code in the shared watch.
theorem gate_image {i xs} (r : Record i xs) :
    sent i r = if 1600000 ≤ (i (5+r.vote.1.toNat)).toNat then
      (i (18+r.vote.1.toNat),i (36+r.vote.1.toNat)) else (65535,0) := by
  obtain ⟨x,call,args⟩ := r.use
  simp at args
  have h := post thresholds_file.2.2 call
  simp only [ThresholdsRule,args,ite_true] at h
  have gate := congrArg Prod.fst (h (by decide))
  unfold sent
  rw [gate]
  simp only [Stream.flag,ge_iff_le]
  split
  · simp only [UInt32.mul_one,UInt32.add_assoc,show (4294901761 : W)+65535 = 0 from rfl,
      UInt32.add_zero]
  · simp
end Choose
end GlideRV.Bridge
