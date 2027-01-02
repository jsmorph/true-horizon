import rv32.glide.SpareReturnReady
import rv32.glide.WorkerPathCall
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

def values (m : M) : Flow.Values := ⟨m.fp.reg 10,m.fp.reg 15,m.cpu.x 15,0,m.cpu.mem⟩
def memory (m : M) := Flow.saveSpare m.cpu.mem (m.cpu.x 9) (values m) 0 4 8

def savedInteger (m : M) (r : R) : W :=
  match r.val with
  | 1 => load32 m.cpu.mem (m.cpu.x 2+156)
  | 2 => m.cpu.x 2+160
  | 8 => load32 m.cpu.mem (m.cpu.x 2+152)
  | 9 => load32 (memory m) (m.cpu.x 2+148)
  | 10 => m.cpu.x 9
  | 19 => load32 (memory m) (m.cpu.x 2+140)
  | _ => m.cpu.x r

def savedFloat (m : M) (r : R) : W :=
  match r.val with
  | 8 => load32 (memory m) (m.cpu.x 2+124)
  | 9 => load32 (memory m) (m.cpu.x 2+120)
  | 18 => load32 (memory m) (m.cpu.x 2+116)
  | _ => m.fp.reg r

structure Done (m t : M) : Prop where
  pc : t.cpu.pc = load32 m.cpu.mem (m.cpu.x 2+156) &&& 0xfffffffe
  mem : t.cpu.mem = memory m
  regs : ∀ r, t.cpu.x r = savedInteger m r
  fps : ∀ r, t.fp.reg r = savedFloat m r
  invalid : t.fp.invalid = m.fp.invalid
  reads : t.cpu.reads = m.cpu.reads
  events : t.cpu.trace = m.cpu.trace

theorem properties (m : M) : Done m (follow m schedule) := by
  refine ⟨rfl,?_,?_,?_,rfl,rfl,rfl⟩
  · change patch (store32 (store32 m.cpu.mem (m.cpu.x 9+0) (m.fp.reg 10))
        (m.cpu.x 9+4) (m.fp.reg 15)) (m.cpu.x 9+8) (m.cpu.x 15) 1 = memory m
    rfl
  · intro r
    have h : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 ∨ r.val = 16 ∨ r.val = 17 ∨ r.val = 18 ∨ r.val = 19 ∨ r.val = 20 ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨ r.val = 24 ∨ r.val = 25 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 28 ∨ r.val = 29 ∨ r.val = 30 ∨ r.val = 31 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals rcases r with ⟨v,hv⟩; change v = _ at h; subst v; rfl
  · intro r
    have h : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ r.val = 12 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 15 ∨ r.val = 16 ∨ r.val = 17 ∨ r.val = 18 ∨ r.val = 19 ∨ r.val = 20 ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨ r.val = 24 ∨ r.val = 25 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 28 ∨ r.val = 29 ∨ r.val = 30 ∨ r.val = 31 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals rcases r with ⟨v,hv⟩; change v = _ at h; subst v; rfl

theorem complete {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (pc : m.cpu.pc = entry) (ok : Mapped p m) :
    ∃ t, run p code 13 m = some t ∧ Done m t := by
  exact ⟨follow m schedule,trace inst m schedule (fun _ h => h) (ready p m pc ok),properties m⟩

end GlideRV.Bridge.Glue.Flow.SpareReturn
