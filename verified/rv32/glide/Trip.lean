import rv32.glide.Performance
import rv32.glide.Survey
import rv32.glide.Panel
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000

-- The value observed at a return boundary. There is no default on a failed run.
def output (c : Context) (n k : Nat) : Option W :=
  (run c.p c.σ c.code n c.entry).map (fun t => load32 t.mem (c.slot k))

theorem observed {c n t} (ran : run c.p c.σ c.code n c.entry = some t) (k : Nat) :
    output c n k = some (load32 t.mem (c.slot k)) := by rw [output,ran];rfl

-- Words 12..14 of the flight object are words 0..2 of the scan packet.
-- Require frame stability across the worker's asynchronous environment,
-- without supplying any arithmetic result or asserting that flight ran.
structure PathMemory (p : Platform) (σ : Nat → W) (code : Code) (plane scan : State) : Prop where
  base : regs scan 10 = regs plane 10 + 48
  stable : ∀ u, run p σ code Aircraft.steps plane = some u →
    ∀ j : Nat, j < 3 → ∀ k : W, k < 4 →
    scan.mem ((Aircraft.context p σ code plane).slot (12+j)+k) =
    u.mem ((Aircraft.context p σ code plane).slot (12+j)+k)

theorem PathMemory.load {p σ code plane scan} (h : PathMemory p σ code plane scan) {u}
    (ran : run p σ code Aircraft.steps plane = some u)
    (c : Context) (entry : c.entry = scan) (ptr : c.baseReg = 10) (size : 3 ≤ c.words)
    (j : Nat) (hj : j < 3) :
    c.input j = load32 u.mem ((Aircraft.context p σ code plane).slot (12+j)) := by
  have slots : c.slot j = (Aircraft.context p σ code plane).slot (12+j) := by
    rw [Context.slot,ite_eq_left (by omega),entry,ptr,h.base]
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [Context.slot,Aircraft.context,UInt32.add_assoc]
  have m := h.stable _ ran j hj
  have m0 := m 0 (by decide)
  rw [UInt32.add_zero] at m0
  rw [Context.input,slots,entry,load32,load32,m0,m 1 (by decide),m 2 (by decide),m 3 (by decide)]

-- Two machine entries with a single shared path object.
-- No internal calls, access to a symbolic register file or accepted flight
-- solution are supplied to this contract.
structure Trip (p : Platform) (σ : Nat → W) (code : Code) where
  plane : State
  terrain : State
  heights : List W
  flightCode : Aircraft.Installed code
  fieldCode : Field.Installed code
  airPC : plane.pc = Aircraft.address
  airRA : Address plane
  airMem : Layout (Aircraft.context p σ code plane)
  domain : Aircraft.Domain (Aircraft.context p σ code plane).input
  fieldPC : terrain.pc = Field.address
  fieldRA : Address terrain
  fieldMem : Layout (Field.context p σ code terrain)
  samples : Samples (Field.context p σ code terrain) heights
  limits : FieldDomain (Field.context p σ code terrain).input heights
  path : PathMemory p σ code plane terrain

variable {p : Platform} {σ : Nat → W} {code : Code}
def Trip.air (j : Trip p σ code) := Aircraft.context p σ code j.plane
def Trip.field (j : Trip p σ code) := Field.context p σ code j.terrain
def Trip.score (j : Trip p σ code) := output j.field (Field.steps j.heights.length) 7

structure Derived (j : Trip p σ code) (route : Profile) : Prop where
  source : ∃ (r : Aircraft.Record j.air.input) (t : State), Aircraft.Returned j.air Aircraft.steps r t ∧
    Aircraft.Performance r j.domain ∧ Aircraft.usable (r.air j.domain) ∧ route.a = r.air j.domain
  field : ∃ (r : Field.Record j.field.input j.heights) (t : State),
    Field.Returned j.field (Field.steps j.heights.length) r t ∧ Judgement j.field.input j.heights r ∧
    route.out = r.margin
  result : j.score = some route.out.1
  location : output j.field (Field.steps j.heights.length) 8 = some route.out.2
  samples : route.xs = j.heights
  rule : FieldRule route

-- Positive rate at either scan entry rules out a rejected flight. No
-- acceptance bit or solved wind triangle is required from the caller.
theorem PathMemory.accepted {plane scan} (h : PathMemory p σ code plane scan)
    (c : Context) (entry : c.entry = scan) (ptr : c.baseReg = 10) (size : 3 ≤ c.words)
    (positive : 0 < (c.input 1).toNat)
    {u : State} {a : Aircraft.Record (Aircraft.context p σ code plane).input}
    {d : Aircraft.Domain (Aircraft.context p σ code plane).input}
    (flight : Aircraft.Returned (Aircraft.context p σ code plane) Aircraft.steps a u)
    (perf : Aircraft.Performance a d)
    (good : load32 u.mem ((Aircraft.context p σ code plane).slot 13) ≠ 0 ↔ Aircraft.usable (a.air d)) :
    Aircraft.usable (a.air d) ∧ Nonempty (Solve (a.air d) a.start a.wind) ∧
    c.input 0 = a.start.1 ∧ c.input 1 = a.wind.1 ∧ c.input 2 = (a.air d).reserve := by
  have transfer := h.load flight.ran c entry ptr size
  have alt := transfer 0 (by decide)
  have rate := transfer 1 (by decide)
  have reserve := transfer 2 (by decide)
  change c.input 1 = load32 u.mem ((Aircraft.context p σ code plane).slot 13) at rate
  have ok := good.mp (by rw [← rate];intro z;rw [z] at positive;contradiction)
  obtain ⟨_,solve,out,_⟩ := perf.2.2.2.2.2.resolve_right (fun bad => bad.1 ok)
  have saved := flight.saved
  change [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] = _ at saved
  simp only [Aircraft.updated,List.cons.injEq] at saved
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,u12,u13,u14,_⟩ := saved
  exact ⟨ok,solve,alt.trans (u12.trans (congrArg Prod.fst out)),
    rate.trans (u13.trans (congrArg (fun x => x.2.1) out)),
    reserve.trans (u14.trans (congrArg (fun x => x.2.2.2) out))⟩

theorem path_reach (plane scan : State) (xs : List W) (path : PathMemory p σ code plane scan)
    (air : Aircraft.Installed code) (ap : plane.pc = Aircraft.address) (ar : Address plane)
    (al : Layout (Aircraft.context p σ code plane)) (d : Aircraft.Domain (Aircraft.context p σ code plane).input)
    (ray : Ray.Installed code) (rp : scan.pc = Ray.address) (rr : Address scan)
    (rl : Layout (Ray.context p σ code scan)) (samples : Ray.Extent (Ray.context p σ code scan) xs)
    (v : RouteDomain (Ray.context p σ code scan).input xs) :
    let ca := Aircraft.context p σ code plane
    let c := Ray.context p σ code scan
    ∃ (a : Aircraft.Record ca.input) (f : Ray.Record c.input xs) (u t : State),
      Aircraft.Returned ca Aircraft.steps a u ∧ Aircraft.Performance a d ∧ Aircraft.usable (a.air d) ∧
      Ray.Returned c (Ray.steps xs.length) f t ∧ output c (Ray.steps xs.length) 5 = some f.reach.1 ∧
      (∀ j : Nat, 0 < j → (j ≤ xs.length ↔ j*(c.input 3).toNat < 80000 ∧
        j*(c.input 3).toNat*a.wind.1.toNat+65136000 ≤ 10*a.start.1.toNat)) ∧
      f.reach.1.toNat = furthest ⟨a.start.1.toNat,a.wind.1.toNat,(a.air d).reserve.toNat,
        (c.input 3).toNat⟩ xs 0 := by
  obtain ⟨a,u,flight,perf,good⟩ := Aircraft.solution_image p σ code plane air ap ar al d
  obtain ⟨f,t,h,_,reach,_⟩ := reach_image p σ code scan ray rp rr rl xs samples v
  obtain ⟨ok,_,alt,rate,reserve⟩ := path.accepted (Ray.context p σ code scan)
    rfl rfl (show 3 ≤ 6 by decide) samples.rate flight perf good
  obtain ⟨x,call,args⟩ := f.scanCall
  simp at args
  have planCall := f.planCall
  have endEq := samples.computed f.cut
  rw [endEq] at planCall
  obtain ⟨plan⟩ := connect samples.toSamples v planCall x
    ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1⟩
  obtain ⟨z,cut,arg⟩ := f.cut
  simp at arg
  have grid := (radial_image plan cut (arg.1.trans args.1.symm) (arg.2.trans args.2.1.symm)
    endEq.symm call v.heights).1
  simp only [args,alt,rate] at grid
  simp only [config,alt,rate,reserve] at reach
  refine ⟨a,f,u,t,flight,perf,ok,h,?_,grid,reach⟩
  rw [observed h.ran]
  exact congrArg (fun l : List W => l[5]?) h.saved

theorem trip_image (j : Trip p σ code) : ∃ route, Derived j route := by
  obtain ⟨a,u,flight,perf,good⟩ := Aircraft.solution_image p σ code j.plane j.flightCode j.airPC
    j.airRA j.airMem j.domain
  obtain ⟨f,t,field,judged⟩ := clearance_image p σ code j.terrain j.fieldCode j.fieldPC
    j.fieldRA j.fieldMem j.heights j.samples j.limits
  obtain ⟨ok,⟨solve⟩,h0,h1,h2⟩ := j.path.accepted (Field.context p σ code j.terrain)
    rfl rfl (show 3 ≤ 9 by decide) j.samples.rate flight perf good
  obtain ⟨x,scan,args⟩ := f.scanCall
  simp at args
  obtain ⟨plan⟩ := connect j.samples j.limits.toRouteDomain f.planCall x
    ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1⟩
  have point := f.pointCall
  have fit := j.limits.fit
  rw [h0,h1,h2] at point
  rw [h1] at fit
  let i := j.field.input
  let route : Profile := ⟨a.air j.domain,a.start,a.wind,a.vector j.domain,solve,i 5,i 6,
    f.arrival,point,⟨j.limits.distance,fit,j.limits.ground⟩,i 4,j.limits.cutoff,j.heights,x,plan,
    ⟨args.1.trans h0,args.2.1.trans h1,args.2.2.1.trans h2,args.2.2.2.2.1⟩,
    j.limits.heights,f.margin,scan⟩
  have w := field.saved
  change [_,_,_,_,_,_,_,_,_] = [_,_,_,_,_,_,_,_,_] at w
  simp only [List.cons.injEq] at w
  obtain ⟨_,_,_,_,_,_,_,score,whereAt,_⟩ := w
  refine ⟨route,⟨a,u,flight,perf,ok,rfl⟩,⟨f,t,field,judged,rfl⟩,?_,?_,rfl,profile_image route⟩
  · exact (observed field.ran 7).trans (congrArg some score)
  · exact (observed field.ran 8).trans (congrArg some whereAt)
end GlideRV.Bridge
