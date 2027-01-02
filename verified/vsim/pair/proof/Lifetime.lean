import vsim.pair.proof.Stream

open P4 GlideRV
namespace VSIM.Pair

def tracks (x : Words) (s : Side) (k : Key) (t : Time) :=
  busy x s = true ∧ (readSlot x s).key = k ∧ (readSlot x s).t = t

theorem tracked {x y} (step : StepRule x y) (o : opened x = true) :
    ∃ s, tracks y s (key x) (now x) := by
  have someSlot : ∃ s, alloc x s = true := by
    cases a : busy x .a
    · exact ⟨.a, by simp [alloc,o,a]⟩
    · exact ⟨.b, by simp [alloc,o,a]⟩
  obtain ⟨s,a⟩ := someSlot
  exact ⟨s,by simp [tracks,busy,slot_step step,update,a,chooseK,chooseT]⟩

theorem retain {x y s k t} (step : StepRule x y) (live : tracks x s k t)
    (quiet : (readSlot y s).closed ≠ 1) : tracks y s k t := by
  have a := no_alloc live.1
  have f : finish x s = false := by rw [← Bool.not_eq_true,← finishes step]; exact quiet
  obtain ⟨b,keyOK,timeOK⟩ := live
  unfold busy at b
  simp [tracks,busy,slot_step step,update,a,f,b,keyOK,timeOK,chooseK,chooseT]

-- Existence witness only. No name table or strings are needed on the device.
theorem names_exist : Nonempty Names := by
  refine ⟨⟨fun id => String.ofList (List.replicate id.toNat 'r'),?_⟩⟩
  intro a b h
  have eq := congrArg List.length (String.ofList_injective h)
  simpa [UInt32.toNat_inj] using eq

namespace Program
variable {m : Program}

-- A witness is a specific native call within this very history. The
-- episode can have ended long before the last call or the last slot reuse.
def ClosedDuring (m : Program) (y : Words) (xs : List Words) (z : Words)
    (s : Side) (k : Key) (t : Time) :=
  ∃ pre q r post, xs = pre ++ q :: post ∧ m.Runs y pre q ∧ m.call q r ∧
    m.Runs r post z ∧ tracks q s k t ∧ (readSlot r s).closed = 1

theorem follow {y xs z s k t} (path : m.Runs y xs z) (live : tracks y s k t) :
    tracks z s k t ∨ m.ClosedDuring y xs z s k t := by
  induction path with
  | nil => exact .inl live
  | @push xs x z prev step ih =>
    rcases ih with active | ⟨pre,q,r,post,e,p,u,v,l,c⟩
    · by_cases c : (readSlot z s).closed = 1
      · exact .inr ⟨xs,x,z,[],rfl,prev,step,.nil,active,c⟩
      · exact .inl (retain (refines step) active c)
    · exact .inr ⟨pre,q,r,post ++ [x],by simp [e],p,u,.push v step,l,c⟩

theorem lifetime {x y xs z} (run : m.call x y) (rx : x 37 = x 2) (boot : x 38 = x 3)
    (tag : x 39 = 1) (unlocked : y 36 = 0)
    (rest : m.Runs y xs z) :
    ∃ s, tracks y s (key x) (now x) ∧
      (tracks z s (key x) (now x) ∨ m.ClosedDuring y xs z s (key x) (now x)) := by
  have o : opened x = true := by
    simp [opened,ok,mine,arm,rx,boot,tag,(prior (refines run) unlocked).1]
  obtain ⟨s,a⟩ := tracked (refines run) o
  exact ⟨s,a,follow rest a⟩

theorem append {start pre x xs y} (path : m.Runs start pre x) (rest : m.Runs x xs y) :
    m.Runs start (pre ++ xs) y := by
  induction rest with
  | nil => simpa using path
  | push _ step ih => rw [← List.append_assoc]; exact .push ih step

-- If the instance is still healthy and its completeness mark has reached
-- the deadline, the episode is guaranteed to have had a closing call.
theorem progress {b start pre x y xs z} (reset : m.init b start)
    (path : m.Runs start pre x) (run : m.call x y)
    (rx : x 37 = x 2) (boot : x 38 = x 3) (tag : x 39 = 1)
    (rest : m.Runs y xs z) (healthy : z 36 = 0) (wm : seen z = true)
    (due : (now x).us + 250000 ≤ (time z 10).us) :
    ∃ s, m.ClosedDuring y xs z s (key x) (now x) := by
  obtain ⟨n⟩ := names_exist
  have clean : y 36 = 0 := by
    clear due wm
    induction rest with
    | nil => exact healthy
    | push _ step ih => exact ih (prior (refines step) healthy).2
  obtain ⟨s,_,trackedNow | closed⟩ := lifetime run rx boot tag clean rest
  · have inv := invariant n (initialized reset) (history (append (.push path run) rest)) healthy
    have wait := (inv.slots s trackedNow.1).pending wm
    rw [trackedNow.2.2] at wait
    exact False.elim (Nat.not_lt.mpr due wait)
  · exact ⟨s,closed⟩
end Program
end VSIM.Pair
