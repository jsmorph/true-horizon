import rv32.glide.FlightRun
import rv32.glide.Instrument

namespace GlideRV.Bridge.Aircraft
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
variable {i : Regs}

def turnLoss (a : Air) := (a.bank+10000*a.ratio.toNat-1)/(10000*a.ratio.toNat)
def speedLoss (a : Air) := (a.pitch+999999)/1000000
def rate (a : Air) :=
  (607612*a.tas.toNat+a.ratio.toNat*a.ground-1)/(a.ratio.toNat*a.ground)

def usable (a : Air) :=
  a.accept ∧ 0 < rate a ∧ rate a ≤ 50000 ∧
    (turnLoss a+speedLoss a)*100 ≤ a.altitude.toNat

def Record.outputs (r : Record i) :=
  (r.start.1*r.permit.1,r.wind.1*r.permit.1,r.permit.1*r.wind.2,r.permit.1*r.reserve.2)

def Performance (r : Record i) (d : Domain i) :=
  let a := r.air d
  Scaled i r ∧ WindComponents (r.vector d) ∧
  RootRule a.tas.toNat a.cross.toNat a.forward.toNat ∧
  r.cost.1.toNat = turnLoss a ∧ r.cost.2.toNat = speedLoss a ∧
  ((usable a ∧ Nonempty (Solve a r.start r.wind) ∧
    r.outputs = (r.start.1,r.wind.1,r.wind.2,a.reserve) ∧
    r.start.1.toNat+(turnLoss a+speedLoss a)*100 = a.altitude.toNat ∧
    r.wind.1.toNat = rate a ∧ r.wind.2.toNat = a.ground)
   ∨ (¬ usable a ∧ r.outputs = (0,0,0,0)))

-- In particular, an invalid path cannot leave a stale nonzero rate or
-- ground speed behind. Acceptance and rejection are both covered.
theorem performance (r : Record i) (d : Domain i) : Performance r d := by
  let a := r.air d
  have wc : On pc_wind app_wind wind [a.tas,a.cross,a.forward,a.head,a.tail,a.ratio] r.wind :=
    r.windCall
  have cc : On pc_costs app_costs costs [a.speed,a.initial,a.turn,a.ratio] r.cost :=
    r.costCall
  have sc : On pc_start app_start GlideRV.start [a.altitude,r.cost.1,r.cost.2] r.start :=
    r.startCall
  obtain ⟨hv,hw,ht,lo,hi,ha,t,c,f,h,j,_⟩ := a.valid
  have windEq : (a.accept → r.wind.1.toNat = rate a ∧ r.wind.2.toNat = a.ground) ∧
      (¬ a.accept → r.wind = (0,0)) := by
    obtain ⟨x,call,args⟩ := wc
    simp at args
    have eq := post wind_file.2.2 call
    simp only [WindRule,args] at eq
    specialize eq t c f h j lo hi
    split at eq
    · rename_i ok
      exact ⟨fun _ => eq,fun no => False.elim (no ok)⟩
    · rename_i no
      exact ⟨fun ok => False.elim (no ok),fun _ => eq⟩
  have costEq : r.cost.1.toNat = turnLoss a ∧ r.cost.2.toNat = speedLoss a ∧
      r.cost.1.toNat + r.cost.2.toNat ≤ 200000 := by
    obtain ⟨x,call,args⟩ := cc
    simp at args
    have eq := post costs_file.2.2 call
    simp only [CostsRule,args] at eq
    exact eq hv hw ht lo hi
  obtain ⟨turn,pitch,lim⟩ := costEq
  have startEq : if (turnLoss a+speedLoss a)*100 ≤ a.altitude.toNat then
        r.start.1.toNat = a.altitude.toNat - (turnLoss a+speedLoss a)*100
      else 20000000 < r.start.1.toNat := by
    obtain ⟨x,call,args⟩ := sc
    simp at args
    have eq := post start_file.2.2 call
    simp only [StartRule,args,turn,pitch] at eq
    exact eq ha (by omega)
  have enabled := r.permitCall
  obtain ⟨x,call,args⟩ := enabled
  simp at args
  have gate := post permit_file.2.2 call
  simp only [PermitRule,args] at gate
  refine ⟨conversions r d,components_image (r.vector d),proposal r d,turn,pitch,?_⟩
  split at gate
  · rename_i yes
    have solve : Solve a r.start r.wind := ⟨r.cost,wc,cc,sc,yes.2,yes.1⟩
    have accepted := (solve_image solve).1
    obtain ⟨rateEq,groundEq⟩ := windEq.1 accepted
    split at startEq
    · rename_i enough
      left
      refine ⟨⟨accepted,by rw [←rateEq];exact yes.2.1,by rw [←rateEq];exact yes.2.2,enough⟩,
        ⟨solve⟩,?_,by rw [startEq];exact Nat.sub_add_cancel enough,rateEq,groundEq⟩
      simp only [Record.outputs,gate,UInt32.one_mul,UInt32.mul_one]
      rfl
    · omega
  · rename_i no
    right
    refine ⟨?_,by simp [Record.outputs,gate]⟩
    intro ok
    obtain ⟨accepted,lower,upper,enough⟩ := ok
    have e := (windEq.1 accepted).1
    rw [ite_eq_left enough] at startEq
    exact no ⟨by omega,by rw [e];exact lower,by rw [e];exact upper⟩

-- One execution from the raw input words through the caller's return.
-- Includes every scalar conversion and both invalid and accepted outputs.
theorem solution_image (p : P4.Platform) (σ : Nat → W) (code : Code) (s : P4.State)
    (inc : Installed code) (entry : s.pc = address) (aligned : Address s)
    (layout : Layout (context p σ code s)) (d : Domain (context p σ code s).input) :
    let c := context p σ code s
    ∃ (r : Record c.input) (t : P4.State), Returned c steps r t ∧ Performance r d ∧
      (P4.load32 t.mem (c.slot 13) ≠ 0 ↔ usable (r.air d)) := by
  obtain ⟨r,t,h⟩ := flight_image p σ code s inc entry aligned layout
  have eq := performance r d
  refine ⟨r,t,h,eq,?_⟩
  have save := h.saved
  change [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] = _ at save
  simp only [updated,List.cons.injEq] at save
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rateMem,_⟩ := save
  change P4.load32 t.mem ((context p σ code s).slot 13) ≠ 0 ↔ _
  rw [rateMem]
  rcases eq.2.2.2.2.2 with ⟨ok,⟨q⟩,out,_⟩ | ⟨bad,out⟩
  · have val : r.wind.1*r.permit.1 = r.wind.1 := congrArg (fun x => x.2.1) out
    rw [val]
    exact ⟨fun _ => ok,fun _ => by have := q.useRate.1;intro z;rw [z] at this;contradiction⟩
  · have val : r.wind.1*r.permit.1 = 0 := congrArg (fun x => x.2.1) out
    simp [val,bad]
end GlideRV.Bridge.Aircraft
