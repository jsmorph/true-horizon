import rv32.glide.Coverage
namespace GlideRV
open GlideRV.Stream
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

-- The slot is its original position. A slot skipped by the caller is
-- represented by none and must leave a zero in the input array.
structure Offer where
  airport : W
  raw : W
  surface : W
  length : W
  fav : W
  valid : airport.toNat < 65535 ∧ raw.toNat ≤ 4800000 ∧ surface.toNat ≤ 2 ∧
    length.toNat ≤ 3 ∧ fav.toNat ≤ 1

def priorityOf : Option Offer → Nat
  | none => 0
  | some o => key o.raw.toNat o.surface.toNat o.length.toNat o.fav.toNat 1

def placed : Option Offer → W → Prop
  | none,w => w = 0
  | some o,w => ∃ y, On pc_priority app_priority priority
      [o.raw,o.surface,o.length,o.fav,1] y ∧ w = y.1

theorem placement {o w} (h : placed o w) : w.toNat = priorityOf o := by
  cases o with
  | none => change w = 0 at h;rw [h];rfl
  | some o =>
    obtain ⟨y,⟨x,h,args⟩,rfl⟩ := h
    simp at args
    have eq := post priority_file.2.2 h
    simp only [PriorityRule,args] at eq
    obtain ⟨_,a,b,c,d⟩ := o.valid
    exact (eq a b c d (by decide)).1

def rankings : List (Option Offer) → Nat → List Row
  | [],_ => []
  | o::os,n => (4294967296-priorityOf o,n+1)::rankings os (n+1)

inductive Entries : List (Option Offer) → List W → Prop where
  | nil : Entries [] []
  | cons {o w os ws} : placed o w → Entries os ws → Entries (o::os) (w::ws)

theorem table {os xs} (h : Entries os xs) (n : Nat) :
    rowKeys xs n = rankings os n := by
  induction h generalizing n with
  | nil => rfl
  | cons hw _ ih => rw [rowKeys,rankings,placement hw,ih]

def atRow (os : List (Option Offer)) (i : W) := ((none::os)[i.toNat]?).join
def raw (os : List (Option Offer)) (i : W) := ((atRow os i).map Offer.raw).getD 0

structure Election (os : List (Option Offer)) (now : W) where
  keys : List W
  r : Regs
  top : Pair
  result : Pair
  incumbent : W
  prior : W
  since : W
  fit : keys.length ≤ 65535
  inputs : Entries os keys
  scanCall : ReadCall pc_bestScan app_bestScan bestScan r keys top
  settleCall : On pc_settleChoice app_settleChoice settleChoice
    [top.1,incumbent,raw os top.1,raw os incumbent,prior,since,now] result

def ElectionRule {os now} (q : Election os now) :=
  let b := q.top.1
  let i := q.incumbent
  let contest := b ≠ 0 ∧ i ≠ 0 ∧ b ≠ i ∧
    ¬ ((raw os i).toNat < 1600000 ∧ (raw os b).toNat ≥ 1600000)
  Lowest ((4294967296,0)::rankings os 0) (invert (b.toNat,q.top.2.toNat)) ∧
  q.result = if contest ∧ ¬(b = q.prior ∧ age now q.since ≥ 3000)
      then (i,if b = q.prior then 1 else 2) else (b,0)

theorem election_image {os now} (q : Election os now) : ElectionRule q := by
  have h := best_image q.scanCall q.fit
  rw [table q.inputs] at h
  obtain ⟨x,c,args⟩ := q.settleCall
  simp at args
  have action := post settleChoice_file.2.2 c
  simp only [SettleChoiceRule,args] at action
  exact ⟨h,action⟩

-- Prove the public decision, including the timer bypass. This covers
-- arbitrary competing ranks and any other rows in the table.
theorem rank_member {os n a i} (h : (a,i) ∈ rankings os n) :
    ∃ o ∈ os, a = 4294967296-priorityOf o ∧ n < i ∧ os[i-(n+1)]? = some o := by
  induction os generalizing n with
  | nil => contradiction
  | cons o os ih =>
    rw [rankings] at h
    rcases List.mem_cons.mp h with eq|mem
    · cases eq;exact ⟨o,by simp,rfl,by omega,by simp⟩
    obtain ⟨u,m,b,g,atU⟩ := ih mem
    refine ⟨u,by simp [m],b,by omega,?_⟩
    rw [show i-(n+1) = (i-(n+1+1))+1 by omega,List.getElem?_cons_succ]
    exact atU

theorem listed {os : List (Option Offer)} {o} (h : o ∈ os) (n : Nat) :
    ∃ i, (4294967296-priorityOf o,i) ∈ rankings os n := by
  induction os generalizing n with
  | nil => contradiction
  | cons u os ih =>
    rw [rankings]
    rcases List.mem_cons.mp h with eq|mem
    · subst u;exact ⟨_,List.mem_cons_self⟩
    obtain ⟨i,m⟩ := ih mem (n+1)
    exact ⟨i,List.mem_cons_of_mem _ m⟩

theorem no_short_winner {os now} (q : Election os now)
    (o : Offer) (m : some o ∈ os) (ok : 1600000 ≤ o.raw.toNat) :
    1600000 ≤ (raw os q.result.1).toNat ∧ q.result.1 ≠ 0 := by
  obtain ⟨⟨least,first⟩,action⟩ := election_image q
  obtain ⟨i,mem⟩ := listed m 0
  have rank := least _ (List.mem_cons_of_mem _ mem)
  have chosen := List.mem_of_find?_eq_some first
  have threshold : 5000000 ≤ priorityOf (some o) := by
    simp only [priorityOf,key,Nat.not_lt.mpr ok,↓reduceIte];omega
  simp only [invert,List.mem_cons] at chosen rank
  rcases chosen with zero|chosen
  · have e := congrArg Prod.fst zero;dsimp at e;omega
  obtain ⟨u,_,eq,g,atU⟩ := rank_member chosen
  have top : 1600000 ≤ (raw os q.top.1).toNat := by
    cases u with
    | none => rw [priorityOf] at eq;omega
    | some a =>
      have enough : 1600000 ≤ a.raw.toNat := by
        have := a.valid.2.2.2.2
        apply Classical.byContradiction;intro bad
        have short : a.raw.toNat < 1600000 := by omega
        simp only [priorityOf,key,short,↓reduceIte] at eq
        omega
      have atTop : atRow os q.top.1 = some a := by
        unfold atRow
        rw [show q.top.1.toNat = (q.top.1.toNat-(0+1))+1 by omega,
            List.getElem?_cons_succ,atU];rfl
      simpa [raw,atTop] using enough
  have ne : q.top.1 ≠ 0 := by intro z;rw [z] at g;contradiction
  split at action
  · rename_i h
    rw [action]
    exact ⟨by dsimp;have := h.1.2.2.2;omega,h.1.2.1⟩
  · rw [action];exact ⟨top,ne⟩
end GlideRV
