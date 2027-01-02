import rv32.glide.PathReturnMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.PathReturn
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

structure Done (m t : M) : Prop where
  pc : t.cpu.pc = load32 m.cpu.mem (m.cpu.x 2+76) &&& 0xfffffffe
  stack : t.cpu.x 2 = m.cpu.x 2+80
  arg : t.cpu.x 10 = m.cpu.x 8
  field : t.cpu.x 8 = load32 m.cpu.mem (m.cpu.x 2+72)
  ask : t.cpu.x 9 = load32 m.cpu.mem (m.cpu.x 2+68)
  s2 : t.cpu.x 18 = load32 m.cpu.mem (m.cpu.x 2+64)
  s3 : t.cpu.x 19 = load32 m.cpu.mem (m.cpu.x 2+60)
  distance : t.fp.reg 8 = load32 m.cpu.mem (m.cpu.x 2+44)
  fs1 : t.fp.reg 9 = load32 m.cpu.mem (m.cpu.x 2+40)
  fs2 : t.fp.reg 18 = load32 m.cpu.mem (m.cpu.x 2+36)
  fs3 : t.fp.reg 19 = load32 m.cpu.mem (m.cpu.x 2+32)
  fs4 : t.fp.reg 20 = load32 m.cpu.mem (m.cpu.x 2+28)
  fs5 : t.fp.reg 21 = load32 m.cpu.mem (m.cpu.x 2+24)
  fs6 : t.fp.reg 22 = load32 m.cpu.mem (m.cpu.x 2+20)
  memory : t.cpu.mem = m.cpu.mem
  invalid : t.fp.invalid = m.fp.invalid

theorem sharedDone (m : M) : Done m (WorkerReturn.follow m sharedSchedule) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem common_return {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (pc : m.cpu.pc = common) (ok : Mapped p m) :
    ∃ t, WorkerReturn.run p code 15 m = some t ∧ Done m t := by
  refine ⟨WorkerReturn.follow m sharedSchedule,?_,sharedDone m⟩
  exact trace inst m sharedSchedule (fun row h => List.mem_append_left _ h) (sharedReady p m pc ok)

def acceptedPrefix (m : M) := WorkerReturn.follow m extraSchedule
def acceptedCommon (m : M) := WorkerTime.jump (acceptedPrefix m) common

def acceptedRun (p : Platform) (code : Code) (m : M) : Option M := do
  let q ← WorkerReturn.run p code 2 m
  let u ← Span.tick p code WorkerTime.quietEnv WorkerTime.quietCalls q
  WorkerReturn.run p code 15 u

theorem accepted_return {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (pc : m.cpu.pc = accepted) (ok : Mapped p m)
    (map7 : Span.normal p (m.cpu.x 2+16) 4 = true)
    (map8 : Span.normal p (m.cpu.x 2+12) 4 = true) :
    ∃ t, acceptedRun p code m = some t ∧ Done m t ∧
      t.fp.reg 23 = load32 m.cpu.mem (m.cpu.x 2+16) ∧
      t.fp.reg 24 = load32 m.cpu.mem (m.cpu.x 2+12) := by
  let q := acceptedPrefix m
  let u := acceptedCommon m
  have extra : WorkerReturn.run p code 2 m = some q :=
    trace inst m extraSchedule (fun row h => List.mem_append_right _ h) (extraReady p m pc map7 map8)
  have qpc : q.cpu.pc = 0x4001e5e8 := by
    change m.cpu.pc+2+2 = _
    rw [pc]
    decide +kernel
  have j : Span.tick p code WorkerTime.quietEnv WorkerTime.quietCalls q = some u := jump inst qpc
  have mapped : Mapped p u := ok
  let t := WorkerReturn.follow u sharedSchedule
  have ran : WorkerReturn.run p code 15 u = some t :=
    trace inst u sharedSchedule (fun row h => List.mem_append_left _ h) (sharedReady p u rfl mapped)
  refine ⟨t,?_,?_,rfl,rfl⟩
  · unfold acceptedRun
    rw [extra]
    simp only [Option.bind_eq_bind,Option.bind,j,ran]
  · have h := sharedDone u
    exact ⟨h.pc,h.stack,h.arg,h.field,h.ask,h.s2,h.s3,h.distance,h.fs1,h.fs2,h.fs3,h.fs4,h.fs5,h.fs6,h.memory,h.invalid⟩

end GlideRV.Bridge.Glue.Flow.PathReturn
