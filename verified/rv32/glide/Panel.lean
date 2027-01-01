import rv32.glide.Dispatch
import rv32.glide.Selection
namespace GlideRV
open GlideRV.Stream
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

-- A terrain-checked field. No-store and early-rejection estimates do
-- not inhabit this trace unless the scan was actually invoked.
structure Profile where
  a : Air
  s : Pair
  w : Pair
  wind : WindInput a
  flight : Solve a s w
  d : W
  ground : W
  arrival : Pair
  pointCall : On pc_point app_point point [s.1,w.1,d,ground,a.reserve,1,1] arrival
  fit : d.toNat ≤ 80000 ∧ d.toNat*w.1.toNat ≤ 750000000 ∧ ground.toNat ≤ 20000000
  e : W
  cutoff : e.toNat = if d.toNat > 250 then d.toNat-250 else 1
  xs : List W
  r : Regs
  planner : Planned r xs e
  wires : r 10 = s.1 ∧ r 11 = w.1 ∧ r 12 = a.reserve ∧ r 14 = arrival.1
  domain : ∀ x ∈ xs, x.toNat ≤ 20000001
  out : Pair
  scanCall : ReadCall pc_fieldScan app_fieldScan (scan false) r xs out

def FieldRule (p : Profile) :=
  let rate := p.w.1.toNat
  let d := p.d.toNat
  let start := p.s.1.toNat
  let reserve := min d 2000*p.a.reserve.toNat
  let loss := 20*p.ground.toNat+2*(d*rate)+reserve
  let c : Config := ⟨start,rate,p.a.reserve.toNat,(p.r 13).toNat⟩
  WindComponents p.wind ∧ p.a.accept ∧ p.w.2.toNat = p.a.ground ∧
  rate = (607612*p.a.tas.toNat+p.a.ratio.toNat*p.a.ground-1)/(p.a.ratio.toNat*p.a.ground) ∧
  start+100*((p.a.bank+10000*p.a.ratio.toNat-1)/(10000*p.a.ratio.toNat)+
    (p.a.pitch+1000000-1)/1000000) = p.a.altitude.toNat ∧
  (∀ i, i ≤ p.xs.length ↔ i*c.stride < p.e.toNat) ∧
  p.arrival.1.toNat + loss = 2000000000+20*start ∧
  Lowest ((p.arrival.1.toNat,0)::scores c p.xs 0) (p.out.1.toNat,p.out.2.toNat) ∧
  (2000000000 ≤ p.out.1.toNat ↔ loss ≤ 20*start ∧ Clear c p.xs 0) ∧
  (20000001 ∈ p.xs → p.out.1 = 0)

theorem profile_image (p : Profile) : FieldRule p := by
  obtain ⟨accepted,speed,rate,t,e,total⟩ := solve_image p.flight
  rw [t,e] at total
  obtain ⟨hd,loss,hg⟩ := p.fit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,reserve⟩ := p.a.valid
  obtain ⟨x,h,args⟩ := p.pointCall
  simp at args
  have pointEq := post point_file.2.2 h
  simp only [PointRule,args,UInt32.reduceToNat,↓reduceIte] at pointEq
  have equation := (pointEq p.flight.useStart p.flight.useRate.2 hd hg reserve loss
    (by decide) (by decide)).1
  have fit : p.e.toNat*(p.r 11).toNat ≤ 750000000 := by
    rw [p.wires.2.1,p.cutoff]
    have := p.flight.useRate.2
    split
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) loss
    · rw [Nat.one_mul];omega
  obtain ⟨grid,low⟩ := field_image p.planner fit p.scanCall p.domain
  have clear := clearance_image p.planner p.scanCall p.domain
  simp only [params,p.wires] at low clear
  exact ⟨components_image p.wind,accepted,speed,rate,total,grid,by omega,low,
    by rw [clear];exact and_congr_left' (by omega),gap_image p.planner p.scanCall p.domain⟩

-- The caller passes the selected airport and retains the two original
-- integer margins across task boundaries. Both conversions are native.
structure Judged (f : Frame) where
  current : Profile
  other : Profile
  offers : List (Option Offer)
  election : Election offers f.now
  selected : Offer
  picked : atRow offers election.result.1 = some selected
  airport : f.airport = selected.airport
  watched : LevelCall current.out.1 f.margin
  alternate : LevelCall other.out.1 selected.raw
  passed : f.other = other.out.1

open LeanExe.RV32 in
theorem panel_image {P : Platform} {s : State} (σ : Nat → UInt32) {f : Frame} {q : Watch f}
    (j : Judged f) (entry : Dwell.Call P s) (wire : Handoff f q s) :
    FieldRule j.current ∧ FieldRule j.other ∧ ElectionRule j.election ∧ WatchRule f q ∧
    (1600000 ≤ f.margin.toNat ↔ 2000000000 ≤ j.current.out.1.toNat) ∧
    (1600000 ≤ j.selected.raw.toNat ↔ 2000000000 ≤ j.other.out.1.toNat) ∧
    (q.candidate.1 ≠ 65535 →
      q.candidate.1 = j.selected.airport ∧ 2000000000 ≤ j.other.out.1.toNat ∧
      f.current.toNat+1000000 ≤ j.other.out.1.toNat ∧ 20000001 ∉ j.other.xs) ∧
    Delivered P σ s f.now (chosen f q.value.1.toNat q.sh q.shr) (fallback q.sh q.shr) := by
  obtain ⟨watch,done⟩ := dispatch_image σ q entry wire
  have current := (levels_image j.watched).1
  unfold MarginAt at current
  refine ⟨profile_image _,profile_image _,election_image _,watch,by omega,(levels_image j.alternate).2.2,?_,done⟩
  intro issued
  have candidate := watch.2.2.2.2
  unfold chosen at candidate
  split at candidate
  · rename_i conditions
    have := congrArg UInt32.toNat j.passed
    have code := q.currentCode
    refine ⟨candidate.trans j.airport,by omega,by omega,?_⟩
    intro missing
    have z := gap_image j.other.planner j.other.scanCall j.other.domain missing
    rw [z] at this
    simp at this
    omega
  · contradiction

open LeanExe.RV32 in
theorem unopposed_image {P : Platform} {s : State} (σ : Nat → UInt32) {f : Frame} {q : Watch f}
    (p : Profile) (m : LevelCall p.out.1 f.margin) (none : f.airport = 65535)
    (entry : Dwell.Call P s) (wire : Handoff f q s) :
    FieldRule p ∧ WatchRule f q ∧ (1600000 ≤ f.margin.toNat ↔ 2000000000 ≤ p.out.1.toNat) ∧
    q.candidate.1 = 65535 ∧ Delivered P σ s f.now 65535 (fallback q.sh q.shr) := by
  obtain ⟨watch,done⟩ := dispatch_image σ q entry wire
  have id := watch.2.2.2.2
  have absent : chosen f q.value.1.toNat q.sh q.shr = 65535 := by simp [chosen,none]
  rw [absent] at done id
  exact ⟨profile_image p,watch,(levels_image m).2.2,id,done⟩
end GlideRV
