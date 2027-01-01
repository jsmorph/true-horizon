import rv32.glide.Held
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3800000
set_option maxRecDepth 9500

-- What remains external for an alert-eligible observation. The scheduler
-- delivers a retained slot to both call windows. The intervening code
-- can change other bytes, but must keep the three chooser outputs.
variable {p : Platform} {σ : Nat → W} {code : Code} {s w : State}
    {m : Bytes} {b : Channel.Box Bytes} {r : Bytes}

structure BallotMemory (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (f : Bool) (ptr : W) : Prop where
  build : ∀ a, Prepared p σ code s a f ptr →
    let c := Fill.context p σ code (entered (gate f).post a)
    Layout c ∧ Pool ptr c
  choose : ∀ a u, Prepared p σ code s a f ptr →
    regs u 10 = regs a 10 → regs u 11 = regs a 10+248 → regs u 2 = regs a 2 →
    Layout (Choose.context p σ code u) ∧ Fill.Clearance (Choose.context p σ code u)

structure WatchMemory (p : Platform) (σ : Nat → W) (code : Code) (w : State)
    (ptr : W) (score : W) : Prop where
  source : ∀ a, regs a 10 = regs w 21 →
    let c := Target.context p σ code (entered forward.watch a)
    Layout c ∧ Pool ptr c
  state : ∀ a v, Path p σ code w a → Delivered p σ code a v score →
    let c := context p σ code v
    Layout c ∧ Storage c ∧ Private c ∧ Ready c.input ∧ (Board.read v.mem 20).toNat < 5000

def RetainedVote (p : Platform) (σ : Nat → W) (code : Code) (s w : State)
    (f : Bool) (ptr : W) (r : Bytes) :=
  ∀ a ys os u, Prepared p σ code s a f ptr → Ballot p σ code (gate f) a (fields r) ys os u →
    regs w 21 = regs u 10 + 196 ∧
    ∀ z, run p σ code (Choose.steps (ys.map Fill.Cell.key).length) u = some z →
      ∀ i : Nat, i = 0 ∨ i = 2 ∨ i = 3 →
        let loc := (Choose.context p σ code u).slot (49+i)
        load32 w.mem loc = load32 z.mem loc

private theorem represents_length {c rows ys os} (rep : Fill.Represents c rows ys os) :
    ys.length = rows.length := by induction rep <;> simp_all

-- The only origin requirements concern field scores in the payload.
-- Every downstream argument, list and transfer in the checked windows
-- follows from the code and address / retention conditions.
theorem update_image (held : Held m b r) (stable : Kept m s) (watchStable : Kept m w)
    (f : Bool) (inputs : Inputs p code s f (load32 m Glue.current))
    (win : Loaded (gate f) code) (inc : Fill.Installed code) (rank : Rank.Installed code)
    (selected : Choose.Installed code) (memory : BallotMemory p σ code s f (load32 m Glue.current))
    (args : WatchArgs.Loaded code) (pc : w.pc = forward.watch.pc-6) (program : WatchCode code)
    (off : Nat) (location : off = 920 ∨ ∃ i : Nat, i < length r ∧ off = 416+40*i)
    (ptr : regs w 20 = load32 m Glue.current + UInt32.ofNat off)
    (valid : Target.valid (load32 r (UInt32.ofNat off+24)) (regs w 11))
    (watch : WatchMemory p σ code w (load32 m Glue.current) (load32 r (UInt32.ofNat off+24)))
    (gap : RetainedVote p σ code s w f (load32 m Glue.current) r)
    (current : Trip p σ code) (score : Carries current.score (load32 r (UInt32.ofNat off+24)))
    (sources : ∀ x ∈ fields r, Fill.Allowed (if f then 65535 else regs s 12) x →
      ∃ j : Trip p σ code, Carries j.score x.score)
    (controller : Installed code) (setup : Includes setupCode code) (body : Includes restCode code) :
    ∃ (z : Observation p σ code) (u t : State),
      z.current = current ∧ z.keys.length = length r ∧ Path p σ code s z.ballot ∧
      Path p σ code w t ∧ Judged z u t := by
  obtain ⟨a,ys,os,v,built,ballot,_,_,_,_,_⟩ := held_ballot held stable f inputs win inc rank
    memory.build selected memory.choose
  obtain ⟨d,n,mem,base,start,delivered,path,_⟩ := (held_target (σ:=σ) held watchStable args pc
    program off location ptr watch.source).1 valid
  obtain ⟨addr,keep⟩ := gap a ys os v built ballot
  have shared : Interval p σ code v d (Choose.steps (ys.map Fill.Cell.key).length) := by
    refine ⟨base.trans addr,?_⟩
    intro t ran i hi
    rw [mem]
    exact keep t ran i hi
  have origin : Fill.Origins (Fill.context p σ code (entered (gate f).post a)) (fields r) := by
    intro x hx ok
    apply sources x hx
    rw [←built.except]
    exact ok
  obtain ⟨layout,store,own,ready,age⟩ := watch.state d n start delivered
  have table := (memory.choose a v built ballot.base ballot.keys ballot.sp).1
  obtain ⟨z,u,t,cur,_,keys,_,vote,notice,_,_,judged⟩ := joined_image ballot origin selected table
    delivered shared current score controller setup body layout (fun _ => store) own ready age
  refine ⟨z,u,t,cur,?_,?_,?_,judged⟩
  · have count : ys.length = (fields r).length := by
      have rep := ballot.represents
      clear keys vote judged
      exact represents_length rep
    rw [keys,List.length_map,count,fields,List.length_map,List.length_range]
  · rw [vote];exact built.path.join ballot.path
  · obtain ⟨_,_,_,_,_,_,_,_,_,result,_⟩ := judged
    rw [←notice] at path
    exact path.join (.full result.ran)
end GlideRV.Bridge.Glue
