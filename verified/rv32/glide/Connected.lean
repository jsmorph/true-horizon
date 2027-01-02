import rv32.glide.Transit
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000

variable {p : Platform} {σ : Nat → W} {code : Code} {s a u z w : State}
    {m r : Bytes} {b : Channel.Box Bytes} {off : Nat} {e : Environment}
    {ys : List Fill.Cell} {os : List (Option Offer)}

-- Recover the precise interval needed by the observation proof. In
-- particular no vote equality or second snapshot is a caller premise.
theorem Transit.interval {via : State → State → Prop} (h : Transit p σ code e m r s off a ys os u z w via)
    {d : State} (mem : d.mem = w.mem) (base : regs d 10 = regs w 21) :
    Interval p σ code u d (Choose.steps (ys.map Fill.Cell.key).length) := by
  refine ⟨base.trans h.base,?_⟩
  intro t ran i hi
  rw [h.chooser] at ran
  cases Option.some.inj ran
  have loc : (Choose.context p σ code u).slot (49+i) = regs w 21 + UInt32.ofNat (4*i) := by
    rcases hi with rfl|rfl|rfl <;> simp [Context.slot,Choose.context,h.base,UInt32.add_assoc]
  dsimp only
  rw [mem,loc,load32,load32]
  simp only [UInt32.add_assoc]
  rw [h.same _ (by rcases hi with rfl|rfl|rfl <;> decide),
      h.same _ (by rcases hi with rfl|rfl|rfl <;> decide),
      h.same _ (by rcases hi with rfl|rfl|rfl <;> decide),
      h.same _ (by rcases hi with rfl|rfl|rfl <;> decide)]

theorem Transit.saved {via : State → State → Prop} (h : Transit p σ code e m r s off a ys os u z w via)
    (selected : Choose.Installed code) (memory : SourceMemory p σ code s (load32 m current)) :
    let i := (Choose.context p σ code u).input
    let addr := regs s 27+1244
    ∃ q : Choose.Record i (ys.map Fill.Cell.key), Choose.Decision i q os ∧
      half w.mem addr = i (18+q.vote.1.toNat) &&& 65535 ∧
      half w.mem (addr+2) = (if q.vote.2 = 0 then 65535 else i (18+q.top.1.toNat) &&& 65535) ∧
      load32 w.mem (addr+4) = (if q.vote.2 = 2 then regs s 9 else load32 z.mem (addr+4)) := by
  obtain ⟨q,t,_,ret,decision⟩ := h.vote.decision selected
    (memory.choose a u h.built h.vote.base h.vote.keys h.vote.sp).1
  have eq : run p σ code (Choose.steps (ys.map Fill.Cell.key).length) u = some t := ret.ran
  rw [h.chooser] at eq
  cases Option.some.inj eq
  have reg : regs z 27 = regs s 27 :=
    (ret.preserved 27 (by decide) (by decide)).trans (h.vote.panel.trans h.built.panel)
  have clock : regs z 9 = regs s 9 := ((ret.preserved 9 (by decide) (by decide))).trans (h.vote.clock.trans h.built.clock)
  have buffer : regs u 10 = regs z 27+packet false := by
    rw [h.vote.base,h.built.target,reg];rfl
  obtain ⟨n,save,cur,other,time,_⟩ := remember_image false q ret buffer (ret.pc.trans h.vote.ret)
  obtain ⟨m',saved,kept⟩ := h.writeback
  rw [save] at saved
  have same := (Option.some.inj saved)
  cases Prod.mk.inj same |>.2
  have loc : regs u 10+296 = regs s 27+1244 := by rw [buffer,reg,UInt32.add_assoc];rfl
  rw [loc] at cur other time
  rw [clock] at time
  refine ⟨q,decision,?_,?_,?_⟩
  · rw [←cur,half,half,kept 1 (by decide)]
    have first := kept 0 (by decide)
    rw [UInt32.add_zero] at first
    rw [first]
  · rw [←other,half,half,UInt32.add_assoc _ 2 1,kept 2 (by decide),kept _ (by decide)]
  · rw [←time,load32,load32,UInt32.add_assoc _ 4 1,UInt32.add_assoc _ 4 2,
        UInt32.add_assoc _ 4 3,kept 4 (by decide),kept _ (by decide),kept _ (by decide),kept _ (by decide)]

def InRange (v : W) := 1800000125 ≤ v.toNat ∧ v.toNat ≤ 2400000000

theorem Transit.reject {via : State → State → Prop} (h : Transit p σ code e m r s off a ys os u z w via)
    (held : Held m b r) (place : Place r off)
    (args : WatchArgs.Loaded code) (program : WatchCode code)
    (watch : WatchMemory p σ code w (load32 m current) (load32 r (UInt32.ofNat off+24)))
    (bad : ¬InRange (load32 r (UInt32.ofNat off+24))) :
    ∃ t, Path p σ code w t ∧ t.pc = rejected ∧
      load32 t.mem (regs w 21+4) = 0 ∧ load32 t.mem (regs w 21+16) = 0 := by
  exact (held_target (σ:=σ) held h.source args h.pc program off place h.field watch.source).2
    (fun ok => bad ⟨ok.1,ok.2.1⟩)

theorem Transit.judged {via : State → State → Prop} (h : Transit p σ code e m r s off a ys os u z w via)
    (held : Held m b r) (place : Place r off)
    (args : WatchArgs.Loaded code) (program : WatchCode code)
    (watch : WatchMemory p σ code w (load32 m current) (load32 r (UInt32.ofNat off+24)))
    (ok : InRange (load32 r (UInt32.ofNat off+24)))
    (selected : Choose.Installed code) (memory : SourceMemory p σ code s (load32 m current))
    (trip : Trip p σ code) (score : Carries trip.score (load32 r (UInt32.ofNat off+24)))
    (sources : ∀ x ∈ fields r, Fill.Allowed (regs s 12) x →
      ∃ j : Trip p σ code, Carries j.score x.score)
    (controller : Installed code) (setup : Includes setupCode code) (body : Includes restCode code) :
    ∃ (obs : Observation p σ code) (i t : State),
      obs.current = trip ∧ obs.keys = ys.map Fill.Cell.key ∧ obs.ballot = u ∧
      Path p σ code s obs.ballot ∧ run p σ code (Choose.steps obs.keys.length) obs.ballot = some z ∧
      via z w ∧ Path p σ code w t ∧ Judged obs i t := by
  obtain ⟨d,n,mem,base,entry,delivered,path,_⟩ := (held_target (σ:=σ) held h.source args h.pc
    program off place h.field watch.source).1 ⟨ok.1,ok.2,h.time.2.2⟩
  have origin : Fill.Origins (Fill.context p σ code (entered (gate false).post a)) (fields r) := by
    intro x hx allowed
    apply sources x hx
    rw [←show _ = regs s 12 from h.built.except]
    exact allowed
  obtain ⟨layout,store,own,ready,age⟩ := watch.state d n entry delivered
  have table := (memory.choose a u h.built h.vote.base h.vote.keys h.vote.sp).1
  obtain ⟨obs,i,t,cur,_,keys,_,vote,notice,_,_,judged⟩ := joined_image h.vote origin selected table
    delivered (h.interval mem base) trip score controller setup body layout (fun _ => store) own ready age
  refine ⟨obs,i,t,cur,keys,vote,?_,?_,h.body,?_,judged⟩
  · rw [vote];exact h.toVote
  · rw [vote,keys];exact h.chooser
  · obtain ⟨_,_,_,_,_,_,_,_,_,result,_⟩ := judged
    rw [←notice] at path
    exact path.join (.full result.ran)
end GlideRV.Bridge.Glue.Flow
