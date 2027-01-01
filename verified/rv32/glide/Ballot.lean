import rv32.glide.ChooseRun
import rv32.glide.RankRun
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

structure Rank.Domain (i : Regs) (airport : W) : Prop where
  low : 1800000000 ≤ (i 0).toNat
  high : (i 0).toNat ≤ 2400000000
  valid : airport.toNat < 65535
  surface : (i 1).toNat ≤ 2
  length : (i 2).toNat ≤ 3
  incumbent : (i 3).toNat ≤ 1

def Rank.Matches (i : Regs) (airport : W) (r : Rank.Record i) (o : Offer) :=
  o.airport = airport ∧ o.raw = r.value.1 ∧ o.surface = i 1 ∧ o.length = i 2 ∧ o.fav = i 3 ∧
  1800000000 + 125*o.raw.toNat ≤ (i 0).toNat ∧ (i 0).toNat < 1800000000 + 125*(o.raw.toNat+1) ∧
  (1600000 ≤ o.raw.toNat ↔ 2000000000 ≤ (i 0).toNat) ∧
  placed (some o) r.score.1 ∧ r.score.1.toNat = priorityOf (some o)

theorem ranking_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Rank.Installed code) (entry : s.pc = Rank.address) (aligned : Address s)
    (layout : Layout (Rank.context p σ code s)) (airport : W)
    (d : Rank.Domain (Rank.context p σ code s).input airport) :
    let c := Rank.context p σ code s
    ∃ (r : Rank.Record c.input) (t : State) (o : Offer),
      Rank.Returned c Rank.steps r t ∧ Rank.Matches c.input airport r o := by
  obtain ⟨r,t,h⟩ := Rank.rank_image p σ code s inc entry aligned layout
  obtain ⟨x,call,args⟩ := r.level
  simp at args
  have eq := post levels_file.2.2 call
  simp only [LevelsRule,args] at eq
  obtain ⟨lo,hi,size,_⟩ := eq d.low d.high (by decide)
  let i := (Rank.context p σ code s).input
  let o : Offer := ⟨airport,r.value.1,i 1,i 2,i 3,d.valid,size,d.surface,d.length,d.incumbent⟩
  have placedKey : placed (some o) r.score.1 := ⟨r.score,r.key,rfl⟩
  refine ⟨r,t,o,h,rfl,rfl,rfl,rfl,rfl,lo,hi,?_,placedKey,placement placedKey⟩
  change 1600000 ≤ r.value.1.toNat ↔ _
  omega

def identifier (os : List (Option Offer)) (i : W) :=
  ((atRow os i).map Offer.airport).getD 65535

structure Choose.Table (i : Regs) (xs : List W) (os : List (Option Offer)) : Prop where
  rows : Entries os xs
  data : ∀ x : W, x.toNat ≤ xs.length → i (5+x.toNat) = raw os x ∧
    i (18+x.toNat) = identifier os x

def Choose.Decision (i : Regs) {xs} (r : Choose.Record i xs) (os : List (Option Offer)) :=
  r.top.1.toNat ≤ xs.length ∧ r.vote.1.toNat ≤ xs.length ∧
  i (18+r.vote.1.toNat) = identifier os r.vote.1 ∧
  i (18+r.top.1.toNat) = identifier os r.top.1 ∧
  (∀ o, some o ∈ os → 1600000 ≤ o.raw.toNat →
    1600000 ≤ (raw os r.vote.1).toNat ∧ r.vote.1 ≠ 0 ∧ identifier os r.vote.1 ≠ 65535) ∧
  ∃ q : Election os (i 4), q.top = r.top ∧ q.result = r.vote ∧
    q.incumbent = i 1 ∧ q.prior = i 2 ∧ q.since = i 3 ∧ ElectionRule q

theorem selection_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Choose.Installed code) (entry : s.pc = Choose.address) (aligned : Address s)
    (layout : Layout (Choose.context p σ code s)) (xs : List W)
    (keys : Choose.Keys (Choose.context p σ code s) xs) (os : List (Option Offer))
    (table : Choose.Table (Choose.context p σ code s).input xs os) :
    let c := Choose.context p σ code s
    ∃ (r : Choose.Record c.input xs) (t : State),
      Choose.Returned c (Choose.steps xs.length) r t ∧ Choose.Decision c.input r os := by
  obtain ⟨r,t,h⟩ := Choose.choose_image p σ code s inc entry aligned layout xs keys
  have top := Choose.bestBound r.scan keys.size
  have pick := Choose.voteBound r.settle top keys.incumbent
  obtain ⟨x,call,_⟩ := r.scan
  have settled := r.settle
  rw [(table.data _ top).1,(table.data _ keys.incumbent).1] at settled
  let i := (Choose.context p σ code s).input
  let q : Election os (i 4) := ⟨xs,x,r.top,r.vote,i 1,i 2,i 3,
    Nat.le_trans keys.size (by decide),table.rows,call,settled⟩
  refine ⟨r,t,h,top,pick,(table.data _ pick).2,(table.data _ top).2,?_,
    q,rfl,rfl,rfl,rfl,rfl,election_image q⟩
  intro o present ok
  obtain ⟨high,valid⟩ := no_short_winner q o present ok
  refine ⟨high,valid,?_⟩
  change 1600000 ≤ (raw os r.vote.1).toNat at high
  unfold raw at high
  unfold identifier
  cases eq : atRow os r.vote.1 with
  | none => rw [eq] at high;exact False.elim ((by decide : ¬1600000 ≤ (0 : W).toNat) high)
  | some u =>
    simp only [Option.map_some,Option.getD_some]
    intro bad
    have lt := u.valid.1
    rw [bad] at lt
    exact (by decide : ¬(65535 : W).toNat < 65535) lt
end GlideRV.Bridge
