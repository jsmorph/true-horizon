import rv32.glide.SpanAttach
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {e : Environment} {c : Calls} {f : Guard.FP} {z w : State}
    {ptr : W} {m : Bytes}

structure Retained (z w : State) (ptr : W) : Prop where
  ready : w.pc = forward.watch.pc-6
  watch : regs w 21 = regs z 27+1144
  panel : regs w 27 = regs z 27
  watched : regs w 20 = regs z 20
  seconds : Ceiling (load32 z.mem (regs z 20+28)) (regs w 11)
  previous : ∀ k : W, k.toNat < 52 → w.mem (regs z 27+1144+k) = z.mem (regs z 27+1144+k)
  record : ∃ n, applySave false z = some (start,n) ∧
    ∀ k : W, k.toNat < 8 → w.mem (regs z 27+1244+k) = n (regs z 27+1244+k)
  result : ∀ k : W, k.toNat < 960 → w.mem (ptr+k) = z.mem (ptr+k)

theorem retained (path : Passage p σ code e c f z w)
    (regions : IsolatedUI e (regs z 27) (regs z 2) ptr)
    (off : W) (bound : off.toNat ≤ 920) (location : regs z 20 = ptr+off) :
    Retained z w ptr := by
  obtain ⟨t,v,k,_,_,commit,store,_,_,_,keep,_,arrived⟩ := path
  have panel : regs v.cpu 27 = regs z 27 := (keep.live 27 (by decide)).trans commit.pane
  have target : regs v.cpu 20 = regs z 20 := (keep.live 20 (by decide)).trans commit.target
  have hold (i : W) (hi : i.toNat < 960) : v.cpu.mem (ptr+i) = z.mem (ptr+i) :=
    saved commit store keep _ (regions.result i hi) (regions.disjoint i hi)
  refine ⟨arrived.atWatch,by rw [arrived.watch,panel],arrived.panel.trans panel,
    arrived.target.trans target,?_,?_,⟨t.mem,store,?_⟩,fun i hi => by rw [arrived.stable];exact hold i hi⟩
  · have time := arrived.time
    rw [target,location,load32] at time
    rw [location,load32]
    simp only [UInt32.add_assoc] at time ⊢
    rw [hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega),
        hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega),
        hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega),
        hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega)] at time
    exact time
  · intro j hj
    rw [arrived.stable]
    have outside := regions.watch j hj
    rw [UInt32.add_assoc] at outside ⊢
    apply saved commit store keep _ (outsidePanel ?_ ?_ outside)
    · rw [delta]
      simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat]
      omega
    all_goals simp only [UInt32.toNat_add,UInt32.reduceToNat];omega
  · intro j hj
    rw [arrived.stable]
    have outside := regions.record j hj
    rw [UInt32.add_assoc] at outside ⊢
    apply keep.bytes
    change Protected e (regs t 27) (regs t 2) _
    rw [commit.pane,commit.sp]
    exact outsidePanel (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega)
      (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega) outside

end GlideRV.Bridge.Glue.Flow.Span
