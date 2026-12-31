module
public import Horizon.Interface
@[expose] public section
namespace Horizon
open Wasm LeanExe.Pipeline

-- These predicates speak about calls by name, in argument and result order.
def Call {α β : Type} [Scalar α] [Scalar β] (m : Wasm.Module)
    (env : HostEnv Unit) (store : Store Unit) (name : String) (input : α) (output : β) : Prop :=
  ∃ i, m.findExport name = some i ∧
    Runs false env m i store (Scalar.values input).reverse fun final values =>
      final = store ∧ values.reverse = Scalar.values output

theorem Entry.call {α β : Type} [Scalar α] [Scalar β] {m : Wasm.Module} {name : String}
    {i p r : Nat} {f : α → β} (h : Entry m name i p r f)
    (env : HostEnv Unit) (store : Store Unit) (x : α) :
    Call m env store name x (f x) :=
  ⟨i, h.1, h.2.2 env store x⟩

-- The host starts with emptyField and replaces the running winner only on 1.
def Offers (m : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (inc ex : UInt64) :
    Field → List Field → Field → Prop
  | b, [], last => last = b
  | b, x :: xs, last =>
    ∃ flag : UInt64, Call m env store "offer"
      (x.id,x.raw,x.surface,x.length,b.id,b.raw,b.surface,b.length,inc,ex) flag ∧
      Offers m env store inc ex (if flag = 1 then x else b) xs last

theorem Interface.scan {m : Wasm.Module} (h : Interface m)
    (env : HostEnv Unit) (store : Store Unit) (inc ex : UInt64) (xs : List Field) (b : Field) :
    Offers m env store inc ex b xs (xs.foldl (takeRow inc ex) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨_, h.offer.call env store
      (x.id,x.raw,x.surface,x.length,b.id,b.raw,b.surface,b.length,inc,ex),
      ih (takeRow inc ex b x)⟩

-- Reachability, conservative recovery, advisory priority, airspace contact
-- and a rejected correction, stated directly on the decoded program.
structure Behavior (m : Wasm.Module) : Prop where
  chooser : ∀ env store (xs : List Field) (inc ex r s now : UInt64) (old : Field),
    (old.id = 0 ∨ (old ∈ xs ∧ old.admitted ex)) →
    (∃ x ∈ xs, x.admitted ex ∧ x.reaches) →
    ∃ best, ∃ id rival since : UInt64, Offers m env store inc ex emptyField xs best ∧
      Call m env store "settle" (best.id,best.raw,old.id,old.raw,r,s,now)
        (id,rival,since) ∧
      ∃ x ∈ xs, x.admitted ex ∧ x.reaches ∧ x.id = id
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
  · intro env store xs inc ex r s now old eligible witness
    let best := sweep inc ex xs
    let out := Horizon.settle best.id best.raw old.id old.raw r s now
    exact ⟨best, out.1, out.2.1, out.2.2, h.scan env store inc ex xs emptyField,
      h.settle.call env store (best.id,best.raw,old.id,old.raw,r,s,now),
      selection_reaches xs inc ex r s now old eligible witness⟩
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
