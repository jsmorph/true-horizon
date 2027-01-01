import rv32.glide.Trip
import rv32.glide.Ballot
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

-- A host copy condition alone never asserts success or termination.
-- The machine proof must first produce an actual return and stored word.
def Carries (source : Option W) (destination : W) :=
  ∀ w, source = some w → w = destination

-- A present row in the alternate table. The field and ranking controllers
-- have separate entry states. Only word transfers cross this boundary.
structure Admission (p : Platform) (σ : Nat → W) (code : Code) (o : Offer) (key margin : W) where
  trip : Trip p σ code
  rank : State
  program : Rank.Installed code
  entry : rank.pc = Rank.address
  ra : Address rank
  mem : Layout (Rank.context p σ code rank)
  bounds : Rank.Domain (Rank.context p σ code rank).input o.airport
  source : Carries trip.score margin
  copies : let c := Rank.context p σ code rank
           c.input 0 = margin ∧ c.input 1 = o.surface ∧ c.input 2 = o.length ∧ c.input 3 = o.fav ∧
           Carries (output c Rank.steps 4) o.raw ∧ Carries (output c Rank.steps 5) key

variable {p : Platform} {σ : Nat → W} {code : Code} {o : Offer} {key margin : W}

def Present (a : Admission p σ code o key margin) :=
  let c := Rank.context p σ code a.rank
  placed (some o) key ∧ key.toNat = priorityOf (some o) ∧
  (∃ (r : Rank.Record c.input) (t : State), Rank.Returned c Rank.steps r t ∧
    r.value.1 = o.raw ∧ r.score.1 = key) ∧
  ∃ route, Derived a.trip route ∧ route.out.1 = margin ∧ LevelCall margin o.raw

theorem admission_image (a : Admission p σ code o key margin) : Present a := by
  obtain ⟨route,derived⟩ := trip_image a.trip
  obtain ⟨r,t,_,h,_⟩ := ranking_image p σ code a.rank a.program a.entry a.ra a.mem o.airport a.bounds
  obtain ⟨m,s,l,b,v,k⟩ := a.copies
  have w := h.saved
  change [_,_,_,_,_,_] = [_,_,_,_,_,_] at w
  simp only [List.cons.injEq] at w
  obtain ⟨_,_,_,_,r4,r5,_⟩ := w
  have raw := r4.symm.trans (v _ (observed h.ran 4))
  have score := r5.symm.trans (k _ (observed h.ran 5))
  have placedKey : placed (some o) key := by
    refine ⟨r.score,?_,score.symm⟩
    rw [←s,←l,←b,←raw]
    exact r.key
  refine ⟨placedKey,placement placedKey,⟨r,t,h,raw,score⟩,route,derived,
    a.source _ derived.result,?_⟩
  rw [←m]
  exact ⟨a.bounds.low,a.bounds.high,r.value,r.level,raw⟩

-- The same position is retained across skipped rows. IDs may include zero.
inductive Batch (p : Platform) (σ : Nat → W) (code : Code) :
    List (Option Offer) → List W → List W → List (Option (Trip p σ code)) → Prop where
  | nil : Batch p σ code [] [] [] []
  | skip {os xs ms js} : Batch p σ code os xs ms js →
      Batch p σ code (none::os) (0::xs) (0::ms) (none::js)
  | row {o k m os xs ms js} (a : Admission p σ code o k m) : Batch p σ code os xs ms js →
      Batch p σ code (some o::os) (k::xs) (m::ms) (some a.trip::js)

variable {os : List (Option Offer)} {xs ms : List W} {js : List (Option (Trip p σ code))}
theorem batch_image (b : Batch p σ code os xs ms js) :
    Entries os xs ∧ os.length = xs.length ∧ ms.length = xs.length ∧
    ∀ (i : Nat) (o : Offer), os[i]? = some (some o) →
      ∃ key margin, xs[i]? = some key ∧ ms[i]? = some margin ∧
        ∃ a : Admission p σ code o key margin, js[i]? = some (some a.trip) ∧ Present a := by
  induction b with
  | nil => exact ⟨.nil,rfl,rfl,by simp⟩
  | skip _ ih =>
    refine ⟨.cons rfl ih.1,by simp [ih.2.1],by simp [ih.2.2.1],?_⟩
    intro i o h
    cases i with
    | zero => simp at h
    | succ i => exact ih.2.2.2 i o h
  | row a _ ih =>
    have v := admission_image a
    refine ⟨.cons v.1 ih.1,by simp [ih.2.1],by simp [ih.2.2.1],?_⟩
    intro i o h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst o
      exact ⟨_,_,rfl,rfl,a,rfl,v⟩
    | succ i => exact ih.2.2.2 i o h

def codeAt (ms : List W) (i : W) := ((0::ms)[i.toNat]?).getD 0

theorem picked_image (b : Batch p σ code os xs ms js) (i : W) (h : atRow os i = some o) :
    ∃ (j : Trip p σ code) (route : Profile), (none::js)[i.toNat]? = some (some j) ∧
      Derived j route ∧ route.out.1 = codeAt ms i ∧
      LevelCall route.out.1 o.raw := by
  unfold atRow at h
  unfold codeAt
  cases e : i.toNat with
  | zero => simp [e] at h
  | succ n =>
    rw [e,List.getElem?_cons_succ] at h
    have row : os[n]? = some (some o) := by
      cases eq : os[n]? with
      | none => simp [eq] at h
      | some u => rw [eq] at h;exact congrArg some h
    obtain ⟨_,m,_,got,a,src,_,_,_,route,q,sc,l⟩ := (batch_image b).2.2.2 n o row
    simp only [List.getElem?_cons_succ,got,Option.getD_some]
    exact ⟨a.trip,route,src,q,sc,by rw [sc];exact l⟩
end GlideRV.Bridge
