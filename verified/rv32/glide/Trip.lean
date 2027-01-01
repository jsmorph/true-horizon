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

-- Two real machine entries with one external obligation for each copied word.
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
  copies : let a := Aircraft.context p σ code plane
           let i := (Field.context p σ code terrain).input
           output a Aircraft.steps 11 = some (i 0) ∧ output a Aircraft.steps 12 = some (i 1) ∧
           output a Aircraft.steps 14 = some (i 2)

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

theorem trip_image (j : Trip p σ code) : ∃ route, Derived j route := by
  obtain ⟨a,u,flight,perf,good⟩ := Aircraft.solution_image p σ code j.plane j.flightCode j.airPC
    j.airRA j.airMem j.domain
  obtain ⟨f,t,field,judged⟩ := clearance_image p σ code j.terrain j.fieldCode j.fieldPC
    j.fieldRA j.fieldMem j.heights j.samples j.limits
  obtain ⟨alt,rate,reserve⟩ := j.copies
  rw [observed flight.ran] at alt rate reserve
  have positive := j.samples.rate
  have ok := good.mp (by rw [Option.some.inj rate];intro z;rw [z] at positive;contradiction)
  obtain ⟨_,⟨solve⟩,out,_⟩ := perf.2.2.2.2.2.resolve_right (fun bad => bad.1 ok)
  have saved := flight.saved
  change [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] = _ at saved
  simp only [Aircraft.updated,List.cons.injEq] at saved
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u11,u12,_,u14,_⟩ := saved
  have h0 := (Option.some.inj alt).symm.trans (u11.trans (congrArg Prod.fst out))
  have h1 := (Option.some.inj rate).symm.trans (u12.trans (congrArg (fun x => x.2.1) out))
  have h2 := (Option.some.inj reserve).symm.trans (u14.trans (congrArg (fun x => x.2.2.2) out))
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
