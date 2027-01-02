import rv32.glide.ClampLink
import rv32.glide.CommitLink
open P4
namespace GlideRV.Bridge.Glue.Flow.Clamp
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {e : Environment} {z w : State} {m n : Bytes}

-- Literal mapping at the chooser return. Prove preservation across the
-- linked writeback and all modeled schedules, then use the actual FLW.
structure Literal (p : Platform) (e : Environment) (z : State) : Prop where
  mapped : Stream.Readable p cap.pc
  loaded : some (load32 z.mem cap.pc) = cap.word
  privateSlot : ∀ j : W, j.toNat < 4 → ¬cap.pc+j-(regs z 27+1244) < 8
  protectedSlot : ∀ j : W, j.toNat < 4 →
    Protected e (regs z 27) (regs z 2) (cap.pc+j)

theorem preserved (h : Literal p e z)
    (saved : applySave false z = some (start,m))
    (body : graph.map (fun t => walk e (regs z 27) (regs z 2) t m) = some n) :
    some (load32 n cap.pc) = cap.word := by
  have pc : z.pc = (gate false).vote.pc+4 := by
    unfold applySave at saved
    split at saved
    · assumption
    · contradiction
  obtain ⟨n',other,quiet⟩ := corridor_image e (regs z 27) (regs z 2) m
  have eq := Option.some.inj (body.symm.trans other)
  have same := (Prod.mk.inj (Option.some.inj (saved.symm.trans (timer_image false z pc)))).2
  have keep (j : W) (hj : j.toNat < 4) : n (cap.pc+j) = z.mem (cap.pc+j) := by
    rw [eq,quiet _ (h.protectedSlot j hj),same]
    apply (persist_image _ _ _ _ _ _).2.2.2
    rw [UInt32.add_assoc]
    exact h.privateSlot j hj
  have first := keep 0 (by decide)
  rw [UInt32.add_zero] at first
  rw [←h.loaded,load32,load32,first,keep 1 (by decide),keep 2 (by decide),keep 3 (by decide)]

def Through (p : Platform) (σ : Nat → W) (code : Code) (e : Environment) (z w : State) :=
  ∃ t n, Commit.Steps p σ code z t (Commit.cost z false) ∧ t.pc = start ∧ Commit.Fixed z t ∧
    graph.map (fun tree => walk e (regs t 27) (regs t 2) tree t.mem) = some n ∧
    (∀ f, Steps p σ code ⟨before z n,f⟩
      ⟨arguments z n,output f (load32 n (regs z 20+28))⟩ 10) ∧
    Arrived p σ code z n w ∧
    ∀ k : W, k.toNat < 8 → w.mem (regs t 27+1244+k) = t.mem (regs t 27+1244+k)

theorem bridge (input : Commit.Handoff p σ code e z w) (save : Between p σ code e z w)
    (inst : Installed code) (literal : Literal p e z)
    (field : Stream.Readable p (regs w 20+28)) :
    Through p σ code e z w := by
  obtain ⟨t,n,run,here,fixed,body,arrived,kept⟩ := input
  refine ⟨t,n,run,here,fixed,body,?_,arrived,kept⟩
  obtain ⟨m,n',saved,walked,again⟩ := save.trace
  have eq := preserved literal saved walked
  rw [←again.stable,arrived.stable] at eq
  intro f
  rw [arrived.target] at field
  have ok : Access p (before z n) := ⟨literal.mapped,eq,field⟩
  exact setup σ f inst rfl ok

end GlideRV.Bridge.Glue.Flow.Clamp
