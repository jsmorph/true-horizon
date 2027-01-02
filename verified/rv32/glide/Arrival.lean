import rv32.glide.Seconds
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 4700000
set_option maxRecDepth 11000

structure QuantCode (code : Code) : Prop where
  site : here site_1074807506 code
  function : Includes (fetch pc_quant app_quant) code

-- Include the actual LUI scratch register as well as the four live
-- argument registers. Clamp.setup proves this entire call state.
def arguments (z : State) (n : Bytes) :=
  let raw := load32 n (regs z 20+28)
  let s := ((((z.setX 15 0x401e1000).setX 12 0).setX 11 1).setX 21 (regs z 27+1144)).setX 10 (clamp raw)
  {s with pc := site_1074807506.pc, mem := n}

variable {p : Platform} {σ : Nat → W} {code : Code}

structure Arrived (p : Platform) (σ : Nat → W) (code : Code) (z : State) (n : Bytes)
    (w : State) : Prop where
  executed : run p σ code (quant.length+2) (arguments z n) = some w
  atWatch : w.pc = forward.watch.pc-6
  stable : w.mem = n
  panel : regs w 27 = regs z 27
  sp : regs w 2 = regs z 2
  target : regs w 20 = regs z 20
  watch : regs w 21 = regs z 27+1144
  time : Ceiling (load32 n (regs z 20+28)) (regs w 11)

theorem arrival_image (p : Platform) (σ : Nat → W) (q : QuantCode code) (z : State) (n : Bytes) :
    ∃ w, Arrived p σ code z n w := by
  obtain ⟨_,_,_,_,_,_,_,after,_⟩ := seconds_code
  obtain ⟨w,ran,pc,same,rule⟩ :=
    return_image site_1074807506_good quant_file.2.2 p σ code (arguments z n) rfl q.site q.function
  refine ⟨w,ran,pc.trans after,same.1.symm,(same.2.2.2 27 (by decide)).symm,
    (same.2.2.2 2 (by decide)).symm,(same.2.2.2 20 (by decide)).symm,
    (same.2.2.2 21 (by decide)).symm,?_⟩
  exact time_rule rule _ rfl rfl rfl

-- The combined projection starts at the chooser's actual return and
-- ends at the compiled watch setup. Its two control checks are closed
-- properties of this image. Callee-private storage and all branch and
-- direct-store values are explicit inputs.
structure Between (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (z w : State) : Prop where
  trace : ∃ m n,
    applySave false z = some (start,m) ∧
    graph.map (fun t => walk e (regs z 27) (regs z 2) t m) = some n ∧
    Arrived p σ code z n w

structure IsolatedUI (e : Environment) (panel sp ptr : W) : Prop where
  watch : ∀ k : W, k.toNat < 52 → Outside e panel sp (panel+1144+k)
  record : ∀ k : W, k.toNat < 8 → Outside e panel sp (panel+1244+k)
  result : ∀ k : W, k.toNat < 960 → Protected e panel sp (ptr+k)
  disjoint : ∀ k : W, k.toNat < 960 → ¬ptr+k-(panel+1244) < 8

structure Handoff (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (z w : State) (ptr : W) (m : Bytes)
    (via : State → State → Prop := Between p σ code e) : Prop where
  trace : via z w
  ready : w.pc = forward.watch.pc-6
  watch : regs w 21 = regs z 27+1144
  panel : regs w 27 = regs z 27
  watched : regs w 20 = regs z 20
  seconds : Ceiling (load32 z.mem (regs z 20+28)) (regs w 11)
  retained : ∀ k : W, k.toNat < 52 → w.mem (regs z 27+1144+k) = z.mem (regs z 27+1144+k)
  record : ∀ k : W, k.toNat < 8 → w.mem (regs z 27+1244+k) = m (regs z 27+1244+k)
  result : ∀ k : W, k.toNat < 960 → w.mem (ptr+k) = z.mem (ptr+k)

theorem outsidePanel {e : Environment} {b sp k : W} (lo : 1000 ≤ k.toNat) (hi : k.toNat < 1252)
    (h : Outside e b sp (b+k)) : Protected e b sp (b+k) := by
  have off : b+k-b = k := by rw [UInt32.add_comm,UInt32.add_sub_cancel]
  exact ⟨h,.inr (by rw [off];omega),.inl (by rw [off];omega)⟩

theorem handoff (p : Platform) (σ : Nat → W) (q : QuantCode code)
    (e : Environment) (z : State) (ptr : W) (off : W) (bound : off.toNat ≤ 920)
    (location : regs z 20 = ptr+off) (regions : IsolatedUI e (regs z 27) (regs z 2) ptr)
    (m : Bytes) (saved : applySave false z = some (start,m))
    (keep : ∀ x, ¬x-(regs z 27+1244) < 8 → m x = z.mem x) :
    ∃ w, Handoff p σ code e z w ptr m := by
  obtain ⟨n,body,quiet⟩ := corridor_image e (regs z 27) (regs z 2) m
  obtain ⟨w,entered⟩ := arrival_image p σ q z n
  have hold (k : W) (hk : k.toNat < 960) : n (ptr+k) = z.mem (ptr+k) :=
    (quiet _ (regions.result k hk)).trans (keep _ (regions.disjoint k hk))
  refine ⟨w,⟨m,n,saved,body,entered⟩,entered.atWatch,entered.watch,entered.panel,entered.target,
    ?_,?_,?_,fun k hk => by rw [entered.stable]; exact hold k hk⟩
  · have t := entered.time
    rw [location,load32] at t ⊢
    simp only [UInt32.add_assoc] at t ⊢
    rw [hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega),
        hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega),
        hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega),
        hold _ (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega)] at t
    exact t
  · intro k hk
    rw [entered.stable]
    have outside := regions.watch k hk
    rw [UInt32.add_assoc] at outside ⊢
    refine (quiet _ (outsidePanel ?_ ?_ outside)).trans (keep _ ?_)
    · simp only [UInt32.toNat_add,UInt32.reduceToNat];omega
    · simp only [UInt32.toNat_add,UInt32.reduceToNat];omega
    · rw [delta]
      simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat]
      omega
  · intro k hk
    rw [entered.stable]
    have outside := regions.record k hk
    rw [UInt32.add_assoc] at outside ⊢
    exact quiet _ (outsidePanel (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega)
      (by simp only [UInt32.toNat_add,UInt32.reduceToNat];omega) outside)
end GlideRV.Bridge.Glue.Flow
