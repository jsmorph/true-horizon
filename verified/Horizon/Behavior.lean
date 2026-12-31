module
public import Horizon.Interface
@[expose] public section
namespace Horizon
open Wasm LeanExe.Pipeline

-- Reachability, conservative recovery, advisory priority, airspace contact
-- and a rejected correction, stated directly on the decoded program.
structure Behavior (m : Wasm.Module) : Prop where
  chooser : Selection m
  recovery : ∀ env store (v d : UInt64), v.toNat ≤ 10000 → d.toNat ≤ 60000 →
    ∃ z : UInt64, Call m env store "loss" (v,d) z ∧
      let a := v.toNat*d.toNat*196133 + 400*v.toNat*v.toNat*1000
      a ≤ z.toNat*196133000 ∧ z.toNat*196133000 < a+392266000
  alert : ∀ env store (s b a p e t n : UInt64),
    ∃ cause : UInt64, Call m env store "live" ((1 : UInt64),s,b,a) cause ∧
      Call m env store "banner" (cause,p,e,t,n) (1 : UInt64)
  contact : ∀ env store (a b lo hi : UInt64),
    (∃ x : Nat, lo.toNat ≤ x ∧ x ≤ hi.toNat ∧ min a.toNat b.toNat ≤ x ∧
      x ≤ max a.toNat b.toNat) →
    Call m env store "passage" ((1 : UInt64),a,b,lo,hi) (2 : UInt64)
  withheld : ∀ env store (s t n o : UInt64), s < t → t ≤ n → o ≠ 0 →
    Call m env store "epoch" (s,t,n,(0 : UInt64),o) (t,(1 : UInt64))

theorem Interface.behavior {m : Wasm.Module} (h : Interface m) : Behavior m := by
  constructor
  · exact h.toChooserABI.selection
  · intro env store v d hv hd
    exact ⟨_, h.loss.call env store (v,d), loss_spec v d hv hd⟩
  · intro env store s b a p e t n
    refine ⟨_, h.live.call env store (1,s,b,a), ?_⟩
    have c := h.banner.call env store (Horizon.live 1 s b a,p,e,t,n)
    simpa only [(priority 1 s b a p e t n).1 rfl] using c
  · intro env store a b lo hi contact
    have hit := (passage_spec 1 a b lo hi).2.1.mpr ⟨rfl, contact⟩
    simpa only [hit] using h.passage.call env store (1,a,b,lo,hi)
  · intro env store s t n o earlier due withheld
    simpa [Horizon.epoch,earlier,due,withheld] using h.epoch.call env store (s,t,n,0,o)

end Horizon
