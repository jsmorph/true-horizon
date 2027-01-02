import rv32.glide.CommitResult
open P4
namespace GlideRV.Bridge.Glue.Flow.Commit
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- The abstract corridor is fed precisely the memory produced by the
-- linked sequence. Only the register projections shown here are retained.
def Handoff (p : Platform) (σ : Nat → W) (code : Code) (e : Environment) (z w : State) :=
  ∃ t n, Steps p σ code z t (cost z false) ∧ t.pc = start ∧ Fixed z t ∧
    graph.map (fun tree => walk e (regs t 27) (regs t 2) tree t.mem) = some n ∧
    Arrived p σ code z n w ∧
    ∀ k : W, k.toNat < 8 → w.mem (regs t 27+1244+k) = t.mem (regs t 27+1244+k)

theorem handoff {e : Environment} {m r : Bytes} {off : Nat} {a z w : State}
    {ys : List Fill.Cell} {os : List (Option Offer)}
    (tr : Transit p σ code e m r s off a ys os u z w)
    (inst : Installed false code) (map : Access p false (regs s 27)) :
    Handoff p σ code e z w := by
  obtain ⟨mem,n,saved,graphOK,arrived⟩ := tr.body.trace
  have pc : z.pc = (gate false).vote.pc+4 := by
    unfold applySave at saved
    split at saved
    · assumption
    · contradiction
  have base := arrived.panel.symm.trans tr.panel
  obtain ⟨t,steps,fix,pos,same⟩ := refinement σ inst pc (by rw [base];exact map)
  obtain ⟨mem',record,kept⟩ := tr.writeback
  have eq := (Prod.mk.inj (Option.some.inj (same.symm.trans saved))).2
  have eq' := (Prod.mk.inj (Option.some.inj (same.symm.trans record))).2
  refine ⟨t,n,steps,pos,fix,?_,arrived,?_⟩
  · rw [fix.pane,fix.sp,eq];exact graphOK
  · rw [fix.pane,base,eq'];exact kept

end GlideRV.Bridge.Glue.Flow.Commit
