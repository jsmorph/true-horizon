import rv32.glide.Fill
import rv32.glide.Batch
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

-- A present offer comes from a real invocation in the row loop. To
-- attach a route to that offer, only the upstream field score is needed.
inductive Represents (c : Context) : List Row → List Cell → List (Option Offer) → Prop where
  | nil : Represents c [] [] []
  | skip {x xs ys os} : ¬ Allowed (regs c.entry 12) x → Represents c xs ys os →
      Represents c (x::xs) (blank::ys) (none::os)
  | used {x xs ys os k} {o : Offer} : Allowed (regs c.entry 12) x →
      o.airport = x.airport → o.surface = x.surface → o.length = x.length →
      o.fav = fav x.airport (regs c.entry 13) → placed (some o) k →
      (∀ j : Trip c.p c.σ c.code, Carries j.score x.score →
        ∃ a : Admission c.p c.σ c.code o k x.score, a.trip = j) →
      Represents c xs ys os →
      Represents c (x::xs) (⟨o.raw,o.airport,x.score,k⟩::ys) (some o::os)

variable {c : Context} {xs : List Row} {ys : List Cell} {os : List (Option Offer)}

theorem offers (seq : Sequence c xs ys) : ∃ os, Represents c xs ys os := by
  induction seq with
  | nil => exact ⟨[],.nil⟩
  | @cons x y xs ys h _ ih =>
    obtain ⟨os,rest⟩ := ih
    cases h with
    | omitted bad => exact ⟨none::os,.skip bad rest⟩
    | @used v k ok inv =>
      let q := Rank.context c.p c.σ c.code inv.s
      have idcopy := ok
      obtain ⟨id,_,lo,hi,surf,len⟩ := idcopy
      obtain ⟨m,s,l,b⟩ := inv.args
      have dom : Rank.Domain q.input x.airport := by
        constructor
        · rw [m];omega
        · rw [m];exact hi
        · exact id
        · rw [s];exact surf
        · rw [l];exact len
        · rw [b,fav_rule]; split <;> decide
      have level := inv.record.level
      obtain ⟨a,call,args⟩ := level
      simp at args
      have eq := post levels_file.2.2 call
      simp only [LevelsRule,args] at eq
      have size := (eq dom.low dom.high (by decide)).2.2.1
      rw [inv.out.1] at size
      let o : Offer := ⟨x.airport,v,x.surface,x.length,fav x.airport (regs c.entry 13),
        id,size,surf,len,by rw [←b];exact dom.incumbent⟩
      have pk : placed (some o) k := by
        refine ⟨inv.record.score,?_,inv.out.2.symm⟩
        have key := inv.record.key
        rw [inv.out.1,s,l,b] at key
        exact key
      refine ⟨some o::os,.used ok rfl rfl rfl rfl pk ?_ rest⟩
      intro j hj
      refine ⟨⟨j,inv.s,inv.program,inv.entry,inv.address,inv.layout,dom,hj,m,s,l,b,?_,?_⟩,rfl⟩
      all_goals
        have w := inv.ran.saved
        change [_,_,_,_,_,_] = [_,_,_,_,_,_] at w
        simp only [List.cons.injEq] at w
        obtain ⟨_,_,_,_,r4,r5,_⟩ := w
        intro z hz
        rw [observed inv.ran.ran] at hz
        cases hz
      · exact r4.trans inv.out.1
      · exact r5.trans inv.out.2

theorem Represents.entries (r : Represents c xs ys os) : Entries os (ys.map Cell.key) := by
  induction r with
  | nil => exact .nil
  | skip _ _ ih => exact .cons rfl ih
  | used _ _ _ _ _ pk _ _ ih => exact .cons pk ih

theorem Represents.lookup (r : Represents c xs ys os) (i : Nat) (y : Cell) (atY : ys[i]? = some y) :
    ((os[i]?).join.map Offer.raw).getD 0 = y.raw ∧
    ((os[i]?).join.map Offer.airport).getD 65535 = y.id := by
  induction r generalizing i with
  | nil => simp at atY
  | skip _ _ ih | used _ _ _ _ _ _ _ _ ih =>
    cases i with
    | zero => simp at atY;subst y;exact ⟨rfl,rfl⟩
    | succ i => exact ih i atY

def Origins (c : Context) (xs : List Row) :=
  ∀ x ∈ xs, Allowed (regs c.entry 12) x → ∃ j : Trip c.p c.σ c.code, Carries j.score x.score

theorem Represents.batch (r : Represents c xs ys os) (source : Origins c xs) :
    ∃ js, Batch c.p c.σ c.code os (ys.map Cell.key) (ys.map Cell.margin) js := by
  induction r with
  | nil => exact ⟨[],.nil⟩
  | skip _ _ ih =>
    obtain ⟨js,rest⟩ := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
    exact ⟨none::js,.skip rest⟩
  | used ok _ _ _ _ _ origin _ ih =>
    obtain ⟨js,rest⟩ := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
    obtain ⟨j,hj⟩ := source _ (by simp) ok
    obtain ⟨a,rfl⟩ := origin j hj
    exact ⟨some a.trip::js,.row a rest⟩

end GlideRV.Bridge.Fill
