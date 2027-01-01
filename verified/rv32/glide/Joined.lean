import rv32.glide.TargetGate
import rv32.glide.Octets
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

variable {p : Platform} {σ : Nat → W} {code : Code} {s b a v : State} {m : W} {n : Nat}

-- Only the interval from the chooser's return to the target call is open.
-- The target stores, conditional branch and notification call are executed.
structure Interval (p : Platform) (σ : Nat → W) (code : Code) (b a : State) (n : Nat) : Prop where
  watch : regs a 10 = regs b 10+196
  keep : ∀ u, run p σ code n b = some u → ∀ i : Nat, i = 0 ∨ i = 2 ∨ i = 3 →
    let loc := (Choose.context p σ code b).slot (49+i)
    load32 a.mem loc = load32 u.mem loc

theorem Delivered.shared (d : Delivered p σ code a v m) (gap : Interval p σ code b a n) :
    Shared p σ code b v n := by
  have addr := d.ptr.trans gap.watch
  refine ⟨addr,?_⟩
  intro u hu i hi
  apply octets
  have target : (context p σ code v).slot i = (Choose.context p σ code b).slot (49+i) := by
    rcases hi with rfl|rfl|rfl <;> simp [Context.slot,context,Choose.context,addr,UInt32.add_assoc]
  have read := d.same i (by omega) (by omega) (by omega)
  have source : regs a 10 + UInt32.ofNat (4*i) = (Choose.context p σ code b).slot (49+i) := by
    rcases hi with rfl|rfl|rfl <;> simp [Context.slot,Choose.context,gap.watch,UInt32.add_assoc]
  rw [Context.input,target,source] at read
  exact read.trans (gap.keep u hu i hi)

-- Build every table, key, return address and linked delivery premise of
-- observation_image from the two actual C++ call windows.
theorem joined_image {g xs ys os}
    (ballot : Ballot p σ code g s xs ys os b)
    (sources : Fill.Origins (Fill.context p σ code (entered g.post s)) xs)
    (selected : Choose.Installed code) (memory : Layout (Choose.context p σ code b))
    (delivered : Delivered p σ code a v m)
    (gap : Interval p σ code b a (Choose.steps (ys.map Fill.Cell.key).length))
    (current : Trip p σ code) (score : Carries current.score m)
    (controller : Installed code) (setup : Includes setupCode code) (body : Includes restCode code)
    (layout : Layout (context p σ code v))
    (store : (Board.read v.mem 20).toNat < 5000 → Storage (context p σ code v))
    (own : Private (context p σ code v)) (ready : Ready (context p σ code v).input)
    (age : (Board.read v.mem 20).toNat < 5000) :
    ∃ (z : Observation p σ code) (u t : State),
      z.current = current ∧ z.offers = os ∧ z.keys = ys.map Fill.Cell.key ∧
      z.margins = ys.map Fill.Cell.margin ∧ z.ballot = b ∧ z.notice = v ∧
      Path p σ code s z.ballot ∧ Path p σ code a z.notice ∧ Judged z u t := by
  obtain ⟨js,admitted⟩ := ballot.represents.batch sources
  obtain ⟨lo,hi,sec⟩ := delivered.ready
  rw [←delivered.margin] at lo hi score
  rw [←delivered.seconds] at sec
  let z : Observation p σ code :=
    ⟨current,os,ys.map Fill.Cell.key,ys.map Fill.Cell.margin,js,admitted,
     b,selected,ballot.address,ballot.ra,memory,ballot.supplied.keys,ballot.supplied.table.data,
     v,controller,setup,body,delivered.here,layout,store,own,lo,hi,sec,delivered.shared gap,
     score,ballot.supplied.codes⟩
  obtain ⟨u,t,ok⟩ := observation_image z ready age
  exact ⟨z,u,t,rfl,rfl,rfl,rfl,rfl,rfl,ballot.path,delivered.path,ok⟩

end GlideRV.Bridge.Glue
