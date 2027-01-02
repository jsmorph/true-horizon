import rv32.glide.WorkerReturnProof
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerReturn
set_option maxHeartbeats 6000000

-- The phases use a single code map and the intermediate full modeled
-- state is produced by the first phase, not supplied by the caller.
def timeThenReturn (p : Platform) (code : Code) (m : M) : Option M :=
  (WorkerTime.run p code (if 10 < (WorkerTime.ground m).toNat then 15 else 14) m).bind
    (run p code 20)

def timeMemory (m : M) :=
  store32 m.cpu.mem (m.cpu.x 8+28) (WorkerTime.seconds (m.fp.reg 8) (WorkerTime.ground m))

structure Returned (m t : M) : Prop where
  pc : t.cpu.pc = load32 m.cpu.mem (m.cpu.x 2+204) &&& 0xfffffffe
  result : t.cpu.x 10 = m.cpu.x 8
  sp : t.cpu.x 2 = m.cpu.x 2+208
  savedOwner : t.cpu.x 8 = load32 (timeMemory m) (m.cpu.x 2+200)
  mem : t.cpu.mem = timeMemory m

theorem time_and_return {p : Platform} {code : Code} {m : M}
    (timeCode : WorkerTime.Installed code) (returnCode : Installed code)
    (pc : m.cpu.pc = WorkerTime.entry) (timeAccess : WorkerTime.Access p m.cpu)
    (returnAccess : Mapped p m) :
    ∃ t, timeThenReturn p code m = some t ∧ Returned m t := by
  obtain ⟨q,n,ran,steps,done⟩ := WorkerTime.complete timeCode pc timeAccess
  have access : Mapped p q := by
    intro k h
    rw [done.stack]
    exact returnAccess k h
  obtain ⟨t,ret,endState⟩ := complete returnCode done.pc access
  refine ⟨t,?_,⟨?_,?_,?_,?_,endState.mem.trans done.memory⟩⟩
  · unfold timeThenReturn
    rw [←steps]
    change WorkerTime.Steps p code m q n at ran
    rw [WorkerTime.Steps] at ran
    rw [ran]
    exact ret
  · rw [endState.pc,done.link]
  · rw [endState.regs,show savedInteger q 10 = q.cpu.x 8 by rfl,done.field]
  · rw [endState.regs,show savedInteger q 2 = q.cpu.x 2+208 by rfl,done.stack]
  · rw [endState.regs,show savedInteger q 8 = load32 q.cpu.mem (q.cpu.x 2+200) by rfl,
      done.stack,done.memory]
    rfl

end GlideRV.Bridge.Glue.Flow.WorkerReturn
