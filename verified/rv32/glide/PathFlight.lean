import rv32.glide.PathReturnProof
open P4
namespace GlideRV.Bridge.Glue.Flow.PathReturn
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {p : Platform} {σ : Nat → W} {code : Code} {plane : State}
abbrev AirContext := Aircraft.context p σ code plane

-- The actual flight controller has 15 packet words and eight scratch
-- words below sp. The Ask::path saved frame is the interval [sp,sp+80).
theorem frame_apart (arg : regs plane 10 = regs plane 2+108)
    (k : W) (live : k.toNat < 80 ∨ (168 ≤ k.toNat ∧ k.toNat < 496)) (i : Nat)
    (hi : i < (Aircraft.context p σ code plane).size) :
    ¬regs plane 2+k-(Aircraft.context p σ code plane).slot i < 4 := by
  change i < 23 at hi
  by_cases h : i < 15
  · simp only [Aircraft.context,Context.slot,h,ite_true,arg,UInt32.add_assoc,delta]
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat,
      UInt32.toNat_ofNat']
    omega
  · simp only [Aircraft.context,Context.slot,h,ite_false,UInt32.add_assoc,delta]
    change ¬k-(4294967264+UInt32.ofNat (4*(i-15))) < 4
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat,
      UInt32.toNat_ofNat']
    omega

theorem frame_word {r : Aircraft.Record (Aircraft.context p σ code plane).input} {u : State}
    (ret : Aircraft.Returned (Aircraft.context p σ code plane) Aircraft.steps r u)
    (arg : regs plane 10 = regs plane 2+108) (k : W) (live : k.toNat+4 ≤ 80 ∨ (168 ≤ k.toNat ∧ k.toNat+4 ≤ 496)) :
    load32 u.mem (regs plane 2+k) = load32 plane.mem (regs plane 2+k) := by
  have same (j : W) (hj : j.toNat < 4) :
      u.mem (regs plane 2+(k+j)) = plane.mem (regs plane 2+(k+j)) := by
    apply ret.outside
    intro i hi
    apply frame_apart (p:=p) (σ:=σ) (code:=code) arg _ _ i hi
    rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have h0 := same 0 (by decide)
  rw [UInt32.add_zero] at h0
  simp only [load32,UInt32.add_assoc,h0,same 1 (by decide),same 2 (by decide),same 3 (by decide)]

theorem speed_word {r : Aircraft.Record (Aircraft.context p σ code plane).input} {u : State}
    (ret : Aircraft.Returned (Aircraft.context p σ code plane) Aircraft.steps r u)
    (arg : regs plane 10 = regs plane 2+108) :
    load32 u.mem (regs plane 2+152) = r.permit.1*r.wind.2 := by
  have h := ret.saved
  change [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] = _ at h
  simp only [Aircraft.updated,List.cons.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,speed,_,_,_⟩ := h
  have address : (Aircraft.context p σ code plane).slot 11 = regs plane 2+152 := by
    change regs plane 10+44 = _
    rw [arg,UInt32.add_assoc]
    rfl
  rw [address] at speed
  exact speed

structure CallFrame (plane : State) : Prop where
  link : plane.x 1 = accepted
  arg : regs plane 10 = regs plane 2+108
  base : regs plane 8 = regs plane 10
  savedLink : load32 plane.mem (regs plane 2+76) = WorkerTime.entry

-- A shared actual CPU state joins the native controller return and the
-- compiled C++ Ask::path return. Only the FP state at the integer routine's
-- return is supplied; the distance used by the worker is restored from
-- the actual stack word, independent of that FP state.
theorem flight_return (plane : State) (fp : Guard.FP) (frame : CallFrame plane)
    (flightCode : Aircraft.Installed code) (returnCode : Installed code)
    (pc : plane.pc = Aircraft.address) (aligned : Address plane)
    (layout : Layout (Aircraft.context p σ code plane))
    (domain : Aircraft.Domain (Aircraft.context p σ code plane).input)
    (mapped : Mapped p ⟨plane,fp⟩)
    (map7 : Span.normal p (plane.x 2+16) 4 = true)
    (map8 : Span.normal p (plane.x 2+12) 4 = true) :
    let c := Aircraft.context p σ code plane
    ∃ (r : Aircraft.Record c.input) (u : State) (t : M),
      Aircraft.Returned c Aircraft.steps r u ∧ Aircraft.Performance r domain ∧
      acceptedRun p code ⟨u,fp⟩ = some t ∧ Done ⟨u,fp⟩ t ∧
      t.cpu.pc = WorkerTime.entry ∧
      WorkerTime.ground t = r.permit.1*r.wind.2 ∧
      t.fp.reg 8 = load32 plane.mem (plane.x 2+44) ∧
      t.cpu.x 8 = load32 plane.mem (plane.x 2+72) ∧
      t.cpu.x 2 = plane.x 2+80 := by
  obtain ⟨r,u,ret,perf,_⟩ := Aircraft.solution_image p σ code plane flightCode pc aligned layout domain
  have stack : u.x 2 = plane.x 2 := ret.stack
  have atPC := ret.pc.trans frame.link
  have ready : Mapped p ⟨u,fp⟩ := by
    intro k h
    change Span.normal p (u.x 2+k) 4 = true
    rw [stack]
    exact mapped k h
  obtain ⟨t,ran,out,_,_⟩ := accepted_return returnCode atPC ready
    (by change Span.normal p (u.x 2+16) 4 = true;rw [stack];exact map7)
    (by change Span.normal p (u.x 2+12) 4 = true;rw [stack];exact map8)
  have sp : t.cpu.x 2 = plane.x 2+80 := out.stack.trans (congrArg (·+80) stack)
  have linkWord := frame_word ret frame.arg 76 (by decide)
  have fieldWord := frame_word ret frame.arg 72 (by decide)
  have distanceWord := frame_word ret frame.arg 44 (by decide)
  refine ⟨r,u,t,ret,perf,ran,out,?_,?_,?_,?_,sp⟩
  · rw [out.pc]
    change load32 u.mem (u.x 2+76) &&& 0xfffffffe = _
    rw [stack]
    change load32 u.mem (regs plane 2+76) &&& 0xfffffffe = _
    rw [linkWord,frame.savedLink]
    decide +kernel
  · unfold WorkerTime.ground
    rw [out.memory,sp,UInt32.add_assoc]
    change load32 u.mem (regs plane 2+152) = _
    exact speed_word ret frame.arg
  · rw [out.distance]
    change load32 u.mem (u.x 2+44) = _
    rw [stack]
    exact distanceWord
  · rw [out.field]
    change load32 u.mem (u.x 2+72) = _
    rw [stack]
    exact fieldWord

end GlideRV.Bridge.Glue.Flow.PathReturn
