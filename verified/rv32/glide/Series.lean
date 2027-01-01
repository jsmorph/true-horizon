import rv32.glide.Observation
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {p : Platform} {σ : Nat → W} {code : Code}
variable {a b : Observation p σ code} {u t : State} {xs : List UInt64}

-- The environment may change the current measurements. It must preserve
-- these words from branch entry through the next notification entry.
structure Retained (a b : Observation p σ code) (t : State) : Prop where
  same : regs b.notice 11 = regs a.notice 11
  watch : ∀ j, 5 ≤ j → j < 13 →
    load32 b.notice.mem (a.watch.slot j) = load32 t.mem (a.watch.slot j)
  dwell : ∀ i : W, i = 12 ∨ i = 16 ∨ i = 20 →
    Board.read b.notice.mem i = Board.read t.mem i
  history : ∀ j : W, j.toNat < 65536 →
    load32 b.notice.mem (Board.cell Board.B j) = load32 t.mem (Board.cell Board.B j)

-- The chooser runs in the middle of the interval. Only the intervals
-- on either side of that run require a host preservation condition.
def Persistent (a : Observation p σ code) (addr : W) :=
  (∃ j, 5 ≤ j ∧ j < 13 ∧ addr = a.watch.slot j) ∨
  (∃ i : W, (i = 12 ∨ i = 16 ∨ i = 20) ∧ addr = Board.B+i) ∨
  (∃ j : W, j.toNat < 65536 ∧ addr = Board.cell Board.B j)

structure Interval (a b : Observation p σ code) (t : State) : Prop where
  same : regs b.notice 11 = regs a.notice 11
  before : ∀ z, Persistent a z → load32 b.ballot.mem z = load32 t.mem z
  apart : ∀ z, Persistent a z → ∀ k : W, k < 4 →
    ∀ j, j < b.vote.size → ¬ (z+k)-b.vote.slot j < 4
  after : ∀ v, run p σ code (Choose.steps b.keys.length) b.ballot = some v →
    ∀ z, Persistent a z → load32 b.notice.mem z = load32 v.mem z

theorem interval_image (k : Interval a b t) : Retained a b t := by
  obtain ⟨_,v,endVote,_⟩ := selection_image p σ code b.ballot b.selection b.which b.returnPC
    b.tableMem b.keys b.array b.offers ⟨(batch_image b.admitted).1,b.rows⟩
  have kept (z : W) (hz : Persistent a z) : load32 b.notice.mem z = load32 t.mem z := by
    rw [k.after v endVote.ran z hz,←k.before z hz]
    have e (j : W) (h : j < 4) : v.mem (z+j) = b.ballot.mem (z+j) :=
      endVote.outside (z+j) (k.apart z hz j h)
    have e0 := e 0 (by decide)
    rw [UInt32.add_zero] at e0
    rw [load32,load32,e0,e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  exact ⟨k.same,fun j l h => kept _ (.inl ⟨j,l,h,rfl⟩),
    fun i h => kept _ (.inr (.inl ⟨i,h,rfl⟩)),
    fun j h => kept _ (.inr (.inr ⟨j,h,rfl⟩))⟩

-- The premise mentions only the external interval. It does not assert
-- a successful execution, a reached branch, or the next filter state.
def Follows (a b : Observation p σ code) : Prop :=
  ∀ n t, run p σ code n a.notice = some t →
    (t.pc = Board.p53 ∨ t.pc = Board.p54 ∨ t.pc = Board.p55 ∨ t.pc = Board.p56) →
    Interval a b t

structure Initial (a : Observation p σ code) (xs : List UInt64) : Prop where
  valid : Ready a.watch.input
  age : (Board.read a.notice.mem 20).toNat < 5000
  seen : Board.Represents a.notice.mem xs

def later (a : Observation p σ code) (u : State) (xs : List UInt64) :=
  let m := Board.passed u
  Horizon.remember xs (Board.read a.notice.mem 16).toUInt64
    (Board.read a.notice.mem 20).toUInt64 (Board.elapsed m).toUInt64
    (Board.candidate m).toUInt64 (Board.shortFlag m)

theorem Retained.state (k : Retained a b t)
    (valid : Ready (fun j => load32 t.mem (a.watch.slot j)))
    (age : (Board.read t.mem 20).toNat < 5000) (seen : Board.Represents t.mem xs) :
    Initial b xs := by
  have get (j : Nat) (lo : 5 ≤ j) (hi : j < 13) :
      b.watch.input j = load32 t.mem (a.watch.slot j) := by
    have eq : b.watch.slot j = a.watch.slot j := by
      simp only [Observation.watch,context,Context.slot,hi,ite_true,k.same]
    rw [Context.input,eq]
    exact k.watch j lo hi
  constructor
  · constructor <;> simp only [get 6 (by decide) (by decide),get 7 (by decide) (by decide),
      get 8 (by decide) (by decide),get 9 (by decide) (by decide),get 11 (by decide) (by decide)]
    exact valid.last
    exact valid.smooth
    exact valid.trend
    exact valid.cold
    exact valid.short
    exact valid.shrink
  · rw [k.dwell 20 (by decide)]
    exact age
  · refine ⟨seen.1,fun j hj => ?_⟩
    rw [Board.Seen,k.history j hj]
    exact seen.2 j hj

theorem carry_image (h : Judged a u t) (input : Initial a xs) :
    Board.Represents t.mem (later a u xs) ∧
    (∀ j ∈ xs, j ∈ later a u xs) ∧
    ∀ b, Follows a b → Retained a b t ∧ Initial b (later a u xs) := by
  obtain ⟨_,_,_,_,_,n,_,_,_,result,_⟩ := h
  have hist : Board.Represents t.mem (later a u xs) := (result.history _ input.seen).2
  refine ⟨hist,(Horizon.remember_once xs _ _ _ _ _ input.seen.1).2,?_⟩
  intro b preserve
  obtain ⟨_,_,_,_,age,exit⟩ := result.decision
  have k := interval_image (preserve _ _ result.ran (by
    rw [exit]
    split
    · exact .inr (.inr (.inr rfl))
    split
    · exact .inr (.inr (.inl rfl))
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl))
  exact ⟨k,k.state result.ready age hist⟩

-- A reached Better continuation has a previously unseen, nonzero key.
-- The final bitmap now represents a history containing exactly that key
-- in addition to the old ones. No assumption about which exit was taken.
def Fresh (a : Observation p σ code) (u t : State) (xs : List UInt64) :=
  t.pc = Board.p56 →
    let key := (Board.candidate (Board.passed u)).toUInt64
    key ≠ 0 ∧ key ∉ xs ∧ later a u xs = key :: xs

theorem fresh_image (h : Judged a u t) (input : Initial a xs) : Fresh a u t xs := by
  intro pc
  let m := Board.passed u
  let key := (Board.candidate m).toUInt64
  have after := (carry_image h input).1
  obtain ⟨_,_,_,_,_,_,_,_,_,result,_⟩ := h
  obtain ⟨_,_,_,out,_,exit⟩ := result.decision
  have better : (Board.reference m).2.2 = 1 := by
    rw [pc] at exit
    split at exit
    · assumption
    split at exit
    · exact False.elim ((by decide : Board.p56 ≠ Board.p55) exit)
    split at exit
    · exact False.elim ((by decide : Board.p56 ≠ Board.p54) exit)
    · exact False.elim ((by decide : Board.p56 ≠ Board.p53) exit)
  have ok : key ≠ 0 ∧ (if key ∈ xs then (1 : UInt64) else 0) ≠ 1 :=
    (((result.history _ input.seen).1).1.mp better).1
  have fresh : key ∉ xs := fun mem => ok.2 (ite_eq_left mem)
  have mem : key ∈ later a u xs := by
    have bits := out.2.2.2.2.2.2.2.2.2 (Board.candidate m) (Board.key_bound _)
    apply (after.2 (Board.candidate m) (Board.key_bound _)).mp
    apply bits.mpr
    exact .inr ⟨decide_eq_true (by rw [better];decide),rfl⟩
  refine ⟨ok.1,fresh,?_⟩
  have step : later a u xs = xs ∨ later a u xs = key :: xs := by
    unfold later Horizon.remember
    dsimp only
    repeat first | exact .inl rfl | exact .inr rfl | split
  exact step.resolve_left (fun same => fresh (same ▸ mem))

-- No implicit reset between two updates in the same declaration.
def LinkedAfter (a : Observation p σ code) : List (Observation p σ code) → Prop
  | [] => True
  | b::bs => Follows a b ∧ LinkedAfter b bs

-- Every list member has a compiled execution with the actual previous
-- history. The final key list is the fold of those same branch decisions.
def Executed (a : Observation p σ code) (xs : List UInt64) :
    List (Observation p σ code) → List UInt64 → Prop
  | [], ys => ∃ u t, Judged a u t ∧ Fresh a u t xs ∧ Board.Represents t.mem ys ∧ ys = later a u xs
  | b::bs, ys => ∃ u t, Judged a u t ∧ Fresh a u t xs ∧ Board.Represents t.mem (later a u xs) ∧
      Retained a b t ∧ Executed b (later a u xs) bs ys

theorem series_image (bs : List (Observation p σ code)) (start : Initial a xs)
    (links : LinkedAfter a bs) :
    ∃ ys, Executed a xs bs ys ∧ ys.Nodup ∧ ∀ j ∈ xs, j ∈ ys := by
  induction bs generalizing a xs with
  | nil =>
    obtain ⟨u,t,run⟩ := observation_image a start.valid start.age
    obtain ⟨after,kept,_⟩ := carry_image run start
    exact ⟨_,⟨u,t,run,fresh_image run start,after,rfl⟩,after.1,kept⟩
  | cons b bs ih =>
    obtain ⟨u,t,run⟩ := observation_image a start.valid start.age
    obtain ⟨after,kept,step⟩ := carry_image run start
    obtain ⟨holds,tail⟩ := links
    obtain ⟨k,valid⟩ := step b holds
    obtain ⟨ys,rest,unique,all⟩ := ih valid tail
    exact ⟨ys,⟨u,t,run,fresh_image run start,after,k,rest⟩,unique,fun j hj => all j (kept j hj)⟩

-- Reset values of the watch fields consumed by Ready. The reset itself
-- and clearing the notice bitmap are external to the controller region.
theorem cold_series (bs : List (Observation p σ code)) (links : LinkedAfter a bs)
    (zero : ∀ i : W, i.toNat < 65536 → load32 a.notice.mem (Board.cell Board.B i) = 0)
    (age : Board.read a.notice.mem 20 = 0)
    (reset : ∀ j, j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 11 → a.watch.input j = 0)
    (rate : a.watch.input 8 = 65536) :
    ∃ ys, Executed a [] bs ys ∧ ys.Nodup := by
  have ready : Ready a.watch.input := by
    constructor <;> simp only [reset 6 (by decide),reset 7 (by decide),reset 9 (by decide),
      reset 11 (by decide),rate] <;> decide
  obtain ⟨ys,h,unique,_⟩ := series_image bs
    ⟨ready,by rw [age];decide,Board.empty_history _ zero⟩ links
  exact ⟨ys,h,unique⟩

end GlideRV.Bridge
