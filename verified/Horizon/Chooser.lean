module
public import Horizon.Glide
public import LeanExe.Pipeline.Implements
public import LeanExe.Encoding.Spec.Validity

@[expose] public section
namespace Horizon
open Wasm LeanExe.Pipeline

-- A named, typed, non-trapping call. For every input and host store, it
-- returns exactly the scalar words of f and leaves the store unchanged.
def Entry {α β : Type} [Scalar α] [Scalar β] (m : Wasm.Module) (name : String)
    (index args results : Nat) (f : α → β) : Prop :=
  m.findExport name = some index ∧
  (Wasm.Encoding.Spec.Validity.functionTypes m)[index]? =
    some ⟨List.replicate args .i64, List.replicate results .i64⟩ ∧
  ImplementsPureA false m index f

structure ChooserABI (m : Wasm.Module) : Prop where
  valid : Wasm.Encoding.Spec.Validity.Module m
  closed : m.imports = []
  noStart : m.startFunc = none
  offer : Entry m "offer" 5 10 1
    (fun (a,b,c,d,e,f,g,h,i,j) => Horizon.offer a b c d e f g h i j)
  settle : Entry m "settle" 6 7 3
    (fun (a,b,c,d,e,f,g) => Horizon.settle a b c d e f g)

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

theorem ChooserABI.scan {m : Wasm.Module} (h : ChooserABI m)
    (env : HostEnv Unit) (store : Store Unit) (inc ex : UInt64) (xs : List Field) (b : Field) :
    Offers m env store inc ex b xs (xs.foldl (takeRow inc ex) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨_, h.offer.call env store
      (x.id,x.raw,x.surface,x.length,b.id,b.raw,b.surface,b.length,inc,ex),
      ih (takeRow inc ex b x)⟩

def Selection (m : Wasm.Module) : Prop :=
  ∀ env store (xs : List Field) (inc ex r s now : UInt64) (old : Field),
    (old.id = 0 ∨ (old ∈ xs ∧ old.admitted ex)) →
    (∃ x ∈ xs, x.admitted ex ∧ x.reaches) →
    ∃ best, ∃ id rival since : UInt64, Offers m env store inc ex emptyField xs best ∧
      Call m env store "settle" (best.id,best.raw,old.id,old.raw,r,s,now)
        (id,rival,since) ∧
      ∃ x ∈ xs, x.admitted ex ∧ x.reaches ∧ x.id = id

theorem ChooserABI.selection {m : Wasm.Module} (h : ChooserABI m) : Selection m := by
  intro env store xs inc ex r s now old eligible witness
  let best := sweep inc ex xs
  let out := Horizon.settle best.id best.raw old.id old.raw r s now
  exact ⟨best, out.1, out.2.1, out.2.2, h.scan env store inc ex xs emptyField,
    h.settle.call env store (best.id,best.raw,old.id,old.raw,r,s,now),
    selection_reaches xs inc ex r s now old eligible witness⟩

end Horizon
