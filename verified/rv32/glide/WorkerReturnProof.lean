import rv32.glide.WorkerReturnReady
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
-- Full exit requirements, including every callee-saved register of the
-- function, not just the live result pointer consumed by the copy.
def savedInteger (m : M) (r : R) : W :=
  match r.val with
  | 8 => load32 m.cpu.mem (m.cpu.x 2+200)
  | 9 => load32 m.cpu.mem (m.cpu.x 2+196)
  | 18 => load32 m.cpu.mem (m.cpu.x 2+192)
  | 19 => load32 m.cpu.mem (m.cpu.x 2+188)
  | 20 => load32 m.cpu.mem (m.cpu.x 2+184)
  | 21 => load32 m.cpu.mem (m.cpu.x 2+180)
  | 22 => load32 m.cpu.mem (m.cpu.x 2+176)
  | 23 => load32 m.cpu.mem (m.cpu.x 2+172)
  | 24 => load32 m.cpu.mem (m.cpu.x 2+168)
  | 25 => load32 m.cpu.mem (m.cpu.x 2+164)
  | 26 => load32 m.cpu.mem (m.cpu.x 2+160)
  | 27 => load32 m.cpu.mem (m.cpu.x 2+156)
  | 2 => m.cpu.x 2+208
  | 10 => m.cpu.x 8
  | _ => m.cpu.x r

def savedFloat (m : M) (r : R) : W :=
  match r.val with
  | 8 => load32 m.cpu.mem (m.cpu.x 2+140)
  | 9 => load32 m.cpu.mem (m.cpu.x 2+136)
  | 18 => load32 m.cpu.mem (m.cpu.x 2+132)
  | 19 => load32 m.cpu.mem (m.cpu.x 2+128)
  | 20 => load32 m.cpu.mem (m.cpu.x 2+124)
  | _ => m.fp.reg r

structure Done (m t : M) : Prop where
  pc : t.cpu.pc = m.cpu.x 1 &&& 0xfffffffe
  mem : t.cpu.mem = m.cpu.mem
  regs : ∀ r, t.cpu.x r = savedInteger m r
  fps : ∀ r, t.fp.reg r = savedFloat m r
  invalid : t.fp.invalid = m.fp.invalid
  reads : t.cpu.reads = m.cpu.reads
  events : t.cpu.trace = m.cpu.trace

theorem properties (m : M) : Done m (follow m schedule) := by
  refine ⟨rfl,rfl,?_,?_,rfl,rfl,rfl⟩
  · intro r
    -- The finite register domain makes every restore and frame property
    -- explicit. All loaded memory and original registers stay symbolic.
    have h : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 ∨ r.val = 16 ∨ r.val = 17 ∨ r.val = 18 ∨ r.val = 19 ∨ r.val = 20 ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨ r.val = 24 ∨ r.val = 25 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 28 ∨ r.val = 29 ∨ r.val = 30 ∨ r.val = 31 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals rcases r with ⟨v,hv⟩; change v = _ at h; subst v; rfl
  · intro r
    have h : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 ∨ r.val = 16 ∨ r.val = 17 ∨ r.val = 18 ∨ r.val = 19 ∨ r.val = 20 ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨ r.val = 24 ∨ r.val = 25 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 28 ∨ r.val = 29 ∨ r.val = 30 ∨ r.val = 31 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals rcases r with ⟨v,hv⟩; change v = _ at h; subst v; rfl

theorem complete {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (pc : m.cpu.pc = entry) (ok : Mapped p m) :
    ∃ t, run p code 20 m = some t ∧ Done m t := by
  exact ⟨follow m schedule,trace inst m schedule (fun _ h => h) (ready p m pc ok),properties m⟩

end GlideRV.Bridge.Glue.Flow.WorkerReturn
