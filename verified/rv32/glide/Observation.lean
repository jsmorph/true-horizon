import rv32.glide.Batch
import rv32.glide.RouteError
import rv32.glide.TileChain
import rv32.glide.Through
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 4400000
set_option maxRecDepth 32000

-- The two entries use the same object. The host may set the watched
-- margin and seconds, but the twelve bytes below must not be clobbered.
structure Shared (p : Platform) (σ : Nat → W) (code : Code) (b s : State) (n : Nat) : Prop where
  address : regs s 11 = regs b 10 + 196
  stable : ∀ t, run p σ code n b = some t → ∀ j : Nat, j = 0 ∨ j = 2 ∨ j = 3 →
    ∀ k : W, k < 4 → s.mem ((Choose.context p σ code b).slot (49+j)+k) =
      t.mem ((Choose.context p σ code b).slot (49+j)+k)

theorem Shared.load {p σ code b s n} (h : Shared p σ code b s n) {t}
    (ran : run p σ code n b = some t) (j : Nat) (hj : j = 0 ∨ j = 2 ∨ j = 3) :
    (context p σ code s).input j = load32 t.mem ((Choose.context p σ code b).slot (49+j)) := by
  have slots : (context p σ code s).slot j = (Choose.context p σ code b).slot (49+j) := by
    rcases hj with rfl|rfl|rfl <;>
      simp [Context.slot,context,Choose.context,h.address,UInt32.add_assoc]
  have m := h.stable _ ran j hj
  have m0 := m 0 (by decide)
  rw [UInt32.add_zero] at m0
  rw [Context.input,slots,show (context p σ code s).entry = s from rfl,load32,load32,m0,m 1 (by decide),m 2 (by decide),m 3 (by decide)]

-- Only the host copies across entry points are hypotheses. The internal
-- argument lists, register files, votes and effect on history are derived.
structure Observation (p : Platform) (σ : Nat → W) (code : Code) where
  current : Trip p σ code
  offers : List (Option Offer)
  keys : List W
  margins : List W
  sources : List (Option (Trip p σ code))
  admitted : Batch p σ code offers keys margins sources
  ballot : State
  selection : Choose.Installed code
  which : ballot.pc = Choose.address
  returnPC : Address ballot
  tableMem : Layout (Choose.context p σ code ballot)
  array : Choose.Keys (Choose.context p σ code ballot) keys
  rows : ∀ x : W, x.toNat ≤ keys.length →
    let c := Choose.context p σ code ballot
    c.input (5+x.toNat) = raw offers x ∧ c.input (18+x.toNat) = identifier offers x
  notice : State
  controller : Installed code
  setup : Includes setupCode code
  body : Includes restCode code
  here : notice.pc = address
  layout : Layout (context p σ code notice)
  storage : (Board.read notice.mem 20).toNat < 5000 → Storage (context p σ code notice)
  privateRAM : Private (context p σ code notice)
  low : 1800000125 ≤ ((context p σ code notice).input 1).toNat
  high : ((context p σ code notice).input 1).toNat ≤ 2400000000
  seconds : ((context p σ code notice).input 4).toNat ≤ 240
  shared : Shared p σ code ballot notice (Choose.steps keys.length)
  watched : Carries current.score ((context p σ code notice).input 1)
  codes : ∀ x : W, x.toNat ≤ keys.length →
    (Choose.context p σ code ballot).input (36+x.toNat) = codeAt margins x

variable {p : Platform} {σ : Nat → W} {code : Code}
def Observation.vote (b : Observation p σ code) := Choose.context p σ code b.ballot
def Observation.watch (b : Observation p σ code) := context p σ code b.notice

def Report (b : Observation p σ code) (slot : W) (f : Frame) (id : W) :=
  (id ≠ 65535 →
    ∃ (o : Offer) (j : Trip p σ code) (r : Profile),
      atRow b.offers slot = some o ∧ id = o.airport ∧
      (none::b.sources)[slot.toNat]? = some (some j) ∧ Derived j r ∧
      r.out.1 = codeAt b.margins slot ∧ r.out.1 = f.other ∧
      1600000 ≤ o.raw.toNat ∧ 2000000000 ≤ r.out.1.toNat ∧
      f.current.toNat+1000000 ≤ r.out.1.toNat ∧ 20000001 ∉ j.heights ∧
      (∀ reads : Reads j, ∀ i, KnownPeak (reads i)) ∧
      ∀ a : Comparison r,
        (∀ row ∈ entries r, max 2000000000 (f.current.toNat+1000000)*(a.k*a.k) ≤ a.ideal row) ∧
        ∃ row ∈ entries r, a.ideal row ≤ (f.other.toNat+allowance r)*(a.k*a.k))

def Judged (b : Observation p σ code) (u t : State) : Prop :=
    ∃ (route : Profile) (r : Choose.Record b.vote.input b.keys) (v : State)
      (w : Record b.watch.input) (a : Interpretation b.watch.input w)
      (n : Nat),
      Derived b.current route ∧
      Choose.Returned b.vote (Choose.steps b.keys.length) r v ∧
      Choose.Decision b.vote.input r b.offers ∧
      Result b.watch w a u t n ∧ a.f.now = b.vote.input 4 ∧
      (1600000 ≤ a.f.margin.toNat ↔ 2000000000 ≤ route.out.1.toNat) ∧
      (∀ o, some o ∈ b.offers → 1600000 ≤ o.raw.toNat → a.f.airport ≠ 65535) ∧
      Report b r.vote.1 a.f (Board.read (Board.passed u) 0)

theorem observation_image (b : Observation p σ code) (ready : Ready b.watch.input)
    (age : (Board.read b.notice.mem 20).toNat < 5000) : ∃ u t, Judged b u t := by
  obtain ⟨route,trip⟩ := trip_image b.current
  obtain ⟨r,v,h,q⟩ := selection_image p σ code b.ballot b.selection b.which b.returnPC
    b.tableMem b.keys b.array b.offers ⟨(batch_image b.admitted).1,b.rows⟩
  have saved := h.saved
  have clock : (context p σ code b.notice).input 0 =
      (Choose.context p σ code b.ballot).input 4 := by
    rw [b.shared.load h.ran 0 (by decide)]
    exact Option.some.inj (congrArg (fun l : List W => l[49]?) saved)
  have pass : ((context p σ code b.notice).input 2,(context p σ code b.notice).input 3) =
      Choose.sent (Choose.context p σ code b.ballot).input r := by
    rw [b.shared.load h.ran 2 (by decide),b.shared.load h.ran 3 (by decide)]
    exact Prod.ext (Option.some.inj (congrArg (fun l : List W => l[51]?) saved))
      (Option.some.inj (congrArg (fun l : List W => l[52]?) saved))
  rw [Choose.gate_image,(b.rows _ q.2.1).1,q.2.2.1,b.codes _ q.2.1] at pass
  have valid : Valid b.watch.input := by
    refine ⟨ready,b.low,b.high,?_,b.seconds⟩
    have hd := congrArg Prod.fst pass
    change (b.watch.input 2).toNat ≤ 65535
    split at hd
    · unfold identifier at hd
      cases eq : atRow b.offers r.vote.1 with
      | none => rw [eq] at hd;rw [show b.watch.input 2 = 65535 from hd];decide
      | some o => rw [eq] at hd;rw [show b.watch.input 2 = o.airport from hd];exact Nat.le_of_lt o.valid.1
    · rw [show b.watch.input 2 = 65535 from hd];decide
  obtain ⟨w,a,u,t,n,result⟩ := through_image p σ code b.notice b.controller b.setup b.body
    b.here b.layout (b.storage age) b.privateRAM valid
  refine ⟨u,t,route,r,v,w,a,n,trip,h,q,result,a.now.trans clock,?_,?_,?_⟩
  · have eq := b.watched _ trip.result
    rw [a.margin,eq];exact (levels_image (w.levels valid)).2.2
  · intro o m reachable
    obtain ⟨sel,_,ne⟩ := q.2.2.2.2.1 o m reachable
    rw [ite_eq_left sel] at pass
    exact (a.airport.trans (congrArg Prod.fst pass)) ▸ ne
  intro sent
  have msg := result.id
  unfold chosen at msg
  split at msg
  · rename_i eligible
    have id := msg.trans a.airport
    split at pass
    · rename_i positive
      have name := id.trans (congrArg Prod.fst pass)
      have out := a.other.trans (congrArg Prod.snd pass)
      unfold raw at positive
      cases eq : atRow b.offers r.vote.1 with
      | none => rw [eq] at positive;exact False.elim ((by decide : ¬1600000 ≤ (0 : W).toNat) positive)
      | some o =>
        obtain ⟨j,other,source,derived,precise,_⟩ := picked_image b.admitted r.vote.1 eq
        unfold identifier at name
        rw [eq] at name positive
        have alt : other.out.1 = a.f.other := precise.trans out.symm
        have reach : 2000000000 ≤ other.out.1.toNat := alt.symm ▸ eligible.1
        have better : a.f.current.toNat+1000000 ≤ other.out.1.toNat := by
          rw [alt,a.q.currentCode];exact eligible.2.1
        refine ⟨o,j,other,rfl,name,source,derived,precise,alt,positive,reach,better,?_,
          reachable_tiles derived reach,?_⟩
        · intro miss
          have z := gap_image other.planner other.scanCall other.domain (derived.samples.symm ▸ miss)
          rw [z] at reach
          contradiction
        · intro cmp
          obtain ⟨m,got,lower,row,member,upper⟩ := route_error derived cmp
          have eq := Option.some.inj (got.symm.trans derived.result)
          subst m
          refine ⟨fun x mem => Nat.le_trans (Nat.mul_le_mul_right _ (Nat.max_le.mpr ⟨reach,better⟩))
            (lower x mem),row,member,?_⟩
          rw [←alt]
          exact upper
    · exact False.elim (sent (id.trans (congrArg Prod.fst pass)))
  · exact False.elim (sent msg)
end GlideRV.Bridge
