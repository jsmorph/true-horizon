import rv32.glide.FieldScore
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

variable {p : Platform} {σ : Nat → W} {code : Code}
def displayAlong (score along : W) := if score = 0 then 0 else WorkerScore.alongValue along
def displayGround (score along : W) := if score = 0 then 0 else WorkerScore.groundValue along

-- The only unexecuted gap in these two branches is the nonzero-score
-- external ROM conversion. Its result, ABI and frame retention are
-- represented separately in the witness; the zero branch has no such call.
inductive ScoreTrace (p : Platform) (code : Code) (m t : M) (field : W) : Prop where
  | zero : WorkerScore.score m = 0 → WorkerScore.Steps p code m t 13 → ScoreTrace p code m t field
  | nonzero (a b : M) : WorkerScore.score m ≠ 0 → WorkerScore.Steps p code m a 10 →
      WorkerScore.RomEntry m a → WorkerScore.Converted a b → RomFrame a b field →
      WorkerScore.Steps p code b t 13 → ScoreTrace p code m t field

theorem field_to_second_path (s : State) (fp : Guard.FP) (field : W)
    (frame : Frame ⟨s,fp⟩ field) (arg : regs s 10 = regs s 2+76)
    (link : s.x 1 = WorkerScore.entry)
    (fieldCode : Field.Installed code) (pc : s.pc = Field.address) (aligned : Address s)
    (layout : Layout (Field.context p σ code s)) (xs : List W)
    (samples : Samples (Field.context p σ code s) xs)
    (domain : FieldDomain (Field.context p σ code s).input xs)
    (scoreCode : WorkerScore.Installed code)
    (scoreAccess : ∀ m, m.cpu.pc = WorkerScore.entry → Frame m field →
      Span.normal p (m.cpu.x 2+104) 4 = true ∧ Span.normal p (m.cpu.x 2+108) 4 = true ∧ WorkerScore.Access p m)
    (library : ∀ m a, WorkerScore.RomEntry m a →
      ∃ b, WorkerScore.Converted a b ∧ WorkerScore.Access p b ∧ RomFrame a b field)
    (inst : Installed code) (spareAccess : ∀ t, t.cpu.pc = entry → Mapped p t)
    (jump : BackInstalled code) (call : PathCall.Installed code) :
    let c := Field.context p σ code s
    ∃ (r : Field.Record c.input xs) (u : State) (t v a : M),
      Field.Returned c (Field.steps xs.length) r u ∧ Judgement c.input xs r ∧
      ScoreTrace p code ⟨u,fp⟩ t field ∧
      run p code 13 t = some v ∧ Done t v ∧
      backTick code v = some (WorkerTime.jump v PathCall.entry) ∧
      PathCall.run code 4 (WorkerTime.jump v PathCall.entry) = some a ∧
      Fields v (field+12) (WorkerScore.feetOf r.margin.1)
        (displayAlong r.margin.1 r.margin.2) (displayGround r.margin.1 r.margin.2) r.margin.1 ∧
      a.cpu.x 8 = field ∧ a.cpu.x 2 = s.x 2+160 ∧ a.cpu.mem = v.cpu.mem := by
  obtain ⟨r,u,ret,judge,atScore,frameU,score,along⟩ :=
    field_to_score s fp field frame arg link fieldCode pc aligned layout xs samples domain
  let m : M := ⟨u,fp⟩
  have score' : WorkerScore.score m = r.margin.1 := score
  have along' : WorkerScore.along m = r.margin.2 := along
  have atPC : m.cpu.pc = WorkerScore.entry := atScore
  obtain ⟨input,range,access⟩ := scoreAccess m atPC frameU
  by_cases zero : WorkerScore.score m = 0
  · obtain ⟨t,v,a,ran,_,ext,out,j,c,fields,owner,sp,mem⟩ :=
      zero_to_path field frameU scoreCode atPC input zero access inst (fun t r => spareAccess t r.pc) jump call
    have z := score'.symm.trans zero
    refine ⟨r,u,t,v,a,ret,judge,ScoreTrace.zero zero ran,ext,out,j,c,?_,owner,?_,mem⟩
    · rw [z]
      simpa [WorkerScore.feetOf,displayAlong,displayGround] using fields
    · exact sp.trans (congrArg (·+160) ret.stack)
  · obtain ⟨e,b,t,v,a,pre,ent,conv,retained,ran,ext,out,j,c,fields,owner,sp,mem⟩ :=
      nonzero_to_path field frameU scoreCode atPC input range zero (library m) inst
        (fun _ t r => spareAccess t r.pc) jump call
    have nz : r.margin.1 ≠ 0 := fun h => zero (score'.trans h)
    rw [score',along'] at fields
    refine ⟨r,u,t,v,a,ret,judge,ScoreTrace.nonzero e b zero pre ent conv retained ran,ext,out,j,c,?_,owner,?_,mem⟩
    · simpa only [displayAlong,displayGround,ite_eq_right nz] using fields
    · exact sp.trans (congrArg (·+160) ret.stack)

end GlideRV.Bridge.Glue.Flow.SpareReturn
