import rv32.glide.SpanCheck
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {m : M} {i : Action} {a : Option W}

def Tracks (s : State) (a : Option W) : Prop := ∀ v, a = some v → s.x 15 = v

theorem write (s : State) (d r : R) (v : W) (ne : r ≠ d) :
    (s.setX d v).x r = s.x r := by
  have diff : r.val ≠ d.val := fun eq => ne (Fin.ext eq)
  unfold State.setX
  split
  · rfl
  · unfold State.x
    split
    · rfl
    · simp only [Nat.sub_add_cancel (show 1 ≤ r.val by omega),ite_eq_right diff]

theorem registers (c : Calls) (m : M) (ok : permitted a i = true)
    (r : R) (live : dead r.val = false) : (integer c m i).x r = m.cpu.x r := by
  cases i with
  | assign d x =>
    have hd : dead d.val = true := ok
    apply write
    intro eq
    rw [eq,hd] at live
    contradiction
  | call dest =>
    have member : ∀ j : R, dead j.val = false →
        j = 2 ∨ j = 9 ∨ j = 18 ∨ j = 20 ∨ j = 27 := by decide +kernel
    rcases member r live with rfl|rfl|rfl|rfl|rfl <;> rfl
  | _ => rfl

theorem calculated (h : Tracks m.cpu a) (x : Expr) (v : W)
    (pred : predict a x = some v) : x.eval m = v := by
  cases x <;> try contradiction
  case inc r k =>
    simp only [predict,beq_iff_eq] at pred
    split at pred
    · rename_i eq
      subst r
      rw [←Option.some.inj pred,Expr.eval,show m.cpu.x 0 = 0 by rfl,UInt32.zero_add]
    split at pred
    · rename_i eq
      subst r
      obtain ⟨u,known,eq⟩ := Option.map_eq_some_iff.mp pred
      rw [Expr.eval,h _ known,eq]
    contradiction

theorem tracked (c : Calls) (h : Tracks m.cpu a) (op : Action) :
    Tracks (integer c m op) (after a op) := by
  cases op with
  | assign d x =>
    intro v pred
    simp only [after,beq_iff_eq] at pred
    split at pred
    · rename_i eq
      subst d
      exact calculated h x v pred
    · rename_i ne
      rw [integer,write _ _ _ _ (Ne.symm ne)]
      exact h v pred
  | call _ => intro v eq;contradiction
  | _ => exact h

end GlideRV.Bridge.Glue.Flow.Span
