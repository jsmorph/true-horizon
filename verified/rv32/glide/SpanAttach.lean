import rv32.glide.SpanRun
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {e : Environment} {c : Calls} {f : Guard.FP} {z w : State}

-- The final floating-register state of the comparison is the initial
-- state for the clamp. All integer registers are handed on as well.
def Passage (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (c : Calls) (f : Guard.FP) (z w : State) :=
  ∃ (t : State) (v : M) (k : Nat),
    Commit.Steps p σ code z t (Commit.cost z false) ∧ t.pc = start ∧
    Commit.Fixed z t ∧ applySave false z = some (start,t.mem) ∧
    k ≤ 153 ∧ run p code e c k ⟨t,f⟩ = some v ∧ v.cpu.pc = stop ∧ Fixed e t v.cpu ∧
    Clamp.Steps p σ code v ⟨Clamp.called v.cpu,Clamp.output v.fp (Clamp.source v.cpu)⟩ 10 ∧
    Arrived p σ code v.cpu v.cpu.mem w

structure Mapping (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (c : Calls) (f : Guard.FP) (z : State) : Prop where
  constant : Clamp.Literal p e z
  span : ∀ t, Commit.Steps p σ code z t (Commit.cost z false) → t.pc = start →
    Mapped p code e c ⟨t,f⟩

theorem saved (commit : Commit.Fixed z t) (save : applySave false z = some (start,t.mem))
    (keep : Fixed e t u) (x : W) (safe : Protected e (regs z 27) (regs z 2) x)
    (far : ¬x-(regs z 27+1244) < 8) : u.mem x = z.mem x := by
  have pc : z.pc = (gate false).vote.pc+4 := by
    unfold applySave at save
    split at save
    · assumption
    · contradiction
  have same := (Prod.mk.inj (Option.some.inj (save.symm.trans (timer_image false z pc)))).2
  have quiet : Protected e (regs t 27) (regs t 2) x := by rw [commit.pane,commit.sp];exact safe
  rw [keep.bytes x quiet,same]
  apply (persist_image _ _ _ _ _ _).2.2.2
  rw [UInt32.add_assoc]
  exact far

theorem constant (commit : Commit.Fixed z t) (save : applySave false z = some (start,t.mem))
    (keep : Fixed e t u) (literal : Clamp.Literal p e z) :
    some (load32 u.mem cap.pc) = cap.word := by
  have eq (i : W) (hi : i.toNat < 4) := saved commit save keep (cap.pc+i)
    (literal.protectedSlot i hi) (literal.privateSlot i hi)
  have base := eq 0 (by decide)
  rw [UInt32.add_zero] at base
  rw [←literal.loaded,load32,load32,base,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem attached (pc : z.pc = (gate false).vote.pc+4) (write : Commit.Installed false code)
    (record : Commit.Access p false (regs z 27)) (inst : Installed code)
    (map : Mapping p σ code e c f z) (read : Stream.Readable p (regs z 20+28))
    (clamp : Clamp.Installed code) (quant : QuantCode code) :
    ∃ w, Passage p σ code e c f z w := by
  obtain ⟨t,steps,commit,pos,store⟩ := Commit.refinement σ write pc record
  change t.pc = start at pos
  rw [pos] at store
  obtain ⟨v,k,lim,ran,done,keep⟩ := complete inst (map.span t steps pos) pos
  have target : regs v.cpu 20 = regs z 20 := (keep.live 20 (by decide)).trans commit.target
  have ok : Clamp.Access p v.cpu :=
    ⟨map.constant.mapped,constant commit store keep map.constant,by rw [target];exact read⟩
  obtain ⟨w,arrived⟩ := arrival_image p σ quant v.cpu v.cpu.mem
  exact ⟨w,t,v,k,steps,pos,commit,store,lim,ran,done,keep,
    Clamp.setup σ v.fp clamp done ok,arrived⟩

end GlideRV.Bridge.Glue.Flow.Span
