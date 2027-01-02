import vsim.proof.Release
open P4 GlideRV
namespace VSIM
open Policy

-- A real call observed at entry and after the fixed execution bound. The
-- next input record can change exactly the event and scratch portion.
def Exec (pc : W) (bytes : List UInt8) (rs : List Row) (n : Nat) (x y : Words) :=
  ∃ (p : Platform) (σ : Nat → W) (code : Code) (s t : State),
    loaded code pc (Dwell.unpack bytes) ∧ s.pc = pc ∧ Address s ∧ Region p (s.x 10) n ∧
    x = view s.mem (s.x 10) ∧ run p σ code (steps rs) s = some t ∧
    agree 18 y (view t.mem (s.x 10))

theorem execution {pc bytes rs n x y law}
    (checked : Checked pc bytes rs n law) (h : Exec pc bytes rs n x y) :
    ∃ z, agree 18 y z ∧ law x z := by
  obtain ⟨p,σ,code,s,t,loaded,loc,addr,region,rfl,runT,keep⟩ := h
  obtain ⟨u,runU,_,_,ok,_⟩ := checked.2 p σ code s loaded loc addr region
  rw [runU] at runT
  cases runT
  exact ⟨_,keep,ok⟩

theorem rewrite_output {x y} (h : agree 18 x y) : Gate.output x = Gate.output y := by
  simp only [Gate.output,List.cons.injEq]
  repeat' first | constructor | apply h _ (by decide) | trivial

structure Module where
  resetPC : W
  resetBytes : List UInt8
  stepPC : W
  stepBytes : List UInt8
  reset : Checked resetPC resetBytes Init.rows Init.size InitRule
  step : Checked stepPC stepBytes Gate.rows Gate.size GateRule

namespace Module
def init (m : Module) := Exec m.resetPC m.resetBytes Init.rows Init.size
def call (m : Module) := Exec m.stepPC m.stepBytes Gate.rows Gate.size
theorem initialized {m : Module} {x y} (h : m.init x y) : InitRule x y := by
  obtain ⟨z,keep,rule⟩ := execution m.reset h
  exact (rewrite_output keep).trans rule
theorem refines {m : Module} {x y} (h : m.call x y) : GateRule x y := by
  obtain ⟨z,keep,rule⟩ := execution m.step h
  exact (rewrite_output keep).trans rule

inductive Trace (m : Module) (start : Words) : List Words → Words → Prop
  | nil : m.Trace start [] start
  | push {xs x y} : m.Trace start xs x → m.call x y → m.Trace start (x::xs) y
theorem path {m : Module} {start xs x} (h : m.Trace start xs x) : Path start xs x := by
  induction h with
  | nil => exact .nil
  | push _ step ih => exact .push ih (refines step)

theorem admission {m : Module} {b start xs x y}
    (first : m.init b start) (before : m.Trace start xs x)
    (step : m.call x y) (kind : sample x = true) :
    y 0 = 1 ↔ qualifies xs x = true :=
  admitted_iff (initialized first) (path before) (refines step) kind

theorem use {m : Module} {b start xs x y between q out}
    (first : m.init b start) (before : m.Trace start xs x)
    (step : m.call x y) (sampled : sample x = true) (yes : y 0 = 1)
    (after : m.Trace y between q) (queryStep : m.call q out)
    (kind : q 19 = 3) (copy : original y q) :
    out 0 = 1 ↔ (∀ e ∈ between, intact e = true) ∧ running q = true ∧
      (stamp x 21).us ≤ (stamp q 21).us ∧ (stamp q 21).us < (deadline x).us :=
  receipt_history (initialized first) (path before) (refines step) sampled yes
    (path after) (refines queryStep) kind copy
end Module
end VSIM
