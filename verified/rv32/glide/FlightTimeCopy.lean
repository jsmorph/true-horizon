import rv32.glide.PathFlight
open P4
namespace GlideRV.Bridge.Glue.Flow.PathReturn
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

variable {p : Platform} {σ : Nat → W} {code : Code}

-- From the native flight controller entry, the path frame is 80 bytes,
-- the judge frame 208 bytes, and a field record belongs to its caller.
structure WorkerFrame (plane : State) (listed : Bool) (dest : W) : Prop where
  fits : (plane.x 2).toNat+496 ≤ 2^32
  field : load32 plane.mem (plane.x 2+72) = plane.x 2+288+WorkerReturn.fieldOffset listed
  owner : load32 plane.mem (plane.x 2+280) = dest
  link : load32 plane.mem (plane.x 2+284) = Flow.returnPC listed

theorem worker_frame {plane : State} {r : Aircraft.Record (Aircraft.context p σ code plane).input}
    {u : State} {t : M} {fp : Guard.FP} {listed : Bool} {dest : W}
    (ret : Aircraft.Returned (Aircraft.context p σ code plane) Aircraft.steps r u)
    (arg : regs plane 10 = regs plane 2+108)
    (out : Done ⟨u,fp⟩ t) (sp : t.cpu.x 2 = plane.x 2+80)
    (field : t.cpu.x 8 = load32 plane.mem (plane.x 2+72))
    (f : WorkerFrame plane listed dest) : WorkerReturn.Frame t listed dest := by
  have fits := f.fits
  refine ⟨?_,?_,?_,?_⟩
  · rw [sp,UInt32.toNat_add,Nat.mod_eq_of_lt (by simp only [UInt32.reduceToNat];omega)]
    simp only [UInt32.reduceToNat]
    omega
  · rw [field,f.field,WorkerReturn.expectedField,sp]
    simp only [UInt32.add_assoc]
    rw [←UInt32.add_assoc (80 : W) 208,show (80+208 : W) = 288 by decide +kernel]
  · rw [out.memory,sp,UInt32.add_assoc]
    change load32 u.mem (regs plane 2+280) = _
    exact (frame_word ret arg 280 (by decide)).trans f.owner
  · rw [out.memory,sp,UInt32.add_assoc]
    change load32 u.mem (regs plane 2+284) = _
    exact (frame_word ret arg 284 (by decide)).trans f.link

-- Access conditions do not supply any arithmetic output. The controller
-- output, the path return, time calculation, judge return and worker copy
-- all share the exact intermediate memory and CPU state.
theorem flight_to_copy (plane : State) (fp : Guard.FP) (listed : Bool) (dest : W)
    (call : CallFrame plane) (frame : WorkerFrame plane listed dest)
    (flightCode : Aircraft.Installed code) (pathCode : Installed code)
    (timeCode : WorkerTime.Installed code) (returnCode : WorkerReturn.Installed code)
    (copyCode : if listed then Work.Listed.Loaded code else Work.Destination.Loaded code)
    (pc : plane.pc = Aircraft.address) (aligned : Address plane)
    (layout : Layout (Aircraft.context p σ code plane))
    (domain : Aircraft.Domain (Aircraft.context p σ code plane).input)
    (mapped : Mapped p ⟨plane,fp⟩)
    (map7 : Span.normal p (plane.x 2+16) 4 = true)
    (map8 : Span.normal p (plane.x 2+12) 4 = true)
    (timeAccess : ∀ t, t.cpu.pc = WorkerTime.entry → t.cpu.x 2 = plane.x 2+80 →
      t.cpu.x 8 = load32 plane.mem (plane.x 2+72) →
      WorkerTime.Access p t.cpu ∧ WorkerReturn.Mapped p t)
    (copyRanges : ∀ t q, WorkerReturn.Frame t listed dest → WorkerReturn.Returned t q →
      Work.Ranges p q.cpu listed) :
    let c := Aircraft.context p σ code plane
    ∃ (r : Aircraft.Record c.input) (u : State) (t q : M) (v : State),
      Aircraft.Returned c Aircraft.steps r u ∧ Aircraft.Performance r domain ∧
      acceptedRun p code ⟨u,fp⟩ = some t ∧
      WorkerReturn.timeThenReturn p code t = some q ∧
      Work.Stored p σ code q.cpu v listed (Flow.copyEnd listed) ∧
      q.cpu.x 8 = dest ∧
      load32 v.mem (Work.dst q.cpu listed 7) =
        WorkerTime.seconds (load32 plane.mem (plane.x 2+44)) (r.permit.1*r.wind.2) := by
  obtain ⟨r,u,t,ret,perf,path,out,tpc,ground,distance,field,sp⟩ :=
    flight_return plane fp call flightCode pathCode pc aligned layout domain mapped map7 map8
  have fit := worker_frame ret call.arg out sp field frame
  obtain ⟨time,restore⟩ := timeAccess t tpc sp field
  obtain ⟨q,v,ran,_,_,stored,owner,seconds⟩ :=
    WorkerReturn.through_time_copy (m:=t) (σ:=σ) listed dest timeCode returnCode copyCode tpc time restore fit
      (fun q returned => copyRanges t q fit returned)
  refine ⟨r,u,t,q,v,ret,perf,path,ran,stored,owner,?_⟩
  rw [seconds,distance,ground]

end GlideRV.Bridge.Glue.Flow.PathReturn
