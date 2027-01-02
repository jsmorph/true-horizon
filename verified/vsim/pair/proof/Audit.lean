import vsim.pair.Linked
import vsim.pair.Negative
import vsim.pair.proof.Lifetime

open P4 GlideRV VSIM Imu.Deadline
namespace VSIM.Pair

-- This is the C caller's view. Select using the bit in the *returned
-- register*, then read the two ID fields directly from the argument block.
def report (ret : W) (y : Words) (s : Side) : Option (W × W) :=
  let bit : W := match s with | .a => 1 | .b => 2
  if ret &&& bit != 0 then some (y (index s + 6), y (index s + 8)) else none

theorem unpack_mask {x y} (step : StepRule x y) (s : Side) :
    report (y 0) y s = decision (readSlot y s) := by
  unfold report decision
  rw [output_mask step,(pulse step s).2]
  cases s <;> cases (finish x .a && accepted (readSlot x .a).bag) <;>
    cases (finish x .b && accepted (readSlot x .b).bag) <;> rfl

def expected (n : Names) (xs : List Words) (x : Words) (s : Side) :=
  if advanceMark x && busy x s then
    project (observation (epoch n x s (now x).us) (packets n xs))
  else none

theorem report_correct {m : Program} (n : Names) {b start xs x y}
    (reset : m.init b start) (path : m.Runs start xs x) (run : m.call x y) (s : Side) :
    report (y 0) y s = expected n xs x s := by
  have step := Program.refines run
  rw [unpack_mask step]
  by_cases c : (readSlot y s).closed = 1
  · have due := (finishes step).mp c
    have yes : (advanceMark x && busy x s) = true := (Bool.and_eq_true_iff.mp due).1
    simp only [expected,yes,ite_true]
    exact (Program.closure n reset path run c).2.2.2
  · have f : finish x s = false := by
      rw [← Bool.not_eq_true,← finishes step]
      exact c
    have no : decision (readSlot y s) = none := by simp [decision,(pulse step s).2,f,flag]
    rw [no,expected]
    split
    · rename_i h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [(Program.pending n reset path run b a).mp c]
      rfl
    · rfl

-- No assumption of successful execution of the current call, and no
-- assumption about the order, validity or uniqueness of the packets.
theorem Linked.result (n : Names) {b start xs}
    (reset : Linked.program.init b start)
    (p : Platform) (σ : Nat → W) (code : Code) (q : State)
    (path : Linked.program.Runs start xs (view q.mem (q.x 10)))
    (image : loaded code Linked.program.stepPC (Dwell.unpack Linked.program.stepBytes))
    (pc : q.pc = Linked.program.stepPC) (ra : Address q) (ram : Region p (q.x 10) PairStep.size) :
    ∃ t, run p σ code (steps PairStep.rows) q = some t ∧ t.pc = q.x 1 ∧
      Preserved (q.x 10) PairStep.size q t ∧
      ∀ s, report (t.x 10) (view t.mem (q.x 10)) s =
        expected n xs (view q.mem (q.x 10)) s := by
  obtain ⟨t,done,back,keep,_,mask⟩ := Linked.program.step.2 p σ code q image pc ra ram
  have call : Linked.program.call (view q.mem (q.x 10)) (view t.mem (q.x 10)) :=
    ⟨p,σ,code,q,t,image,pc,ra,ram,rfl,done,fun _ _ => rfl⟩
  refine ⟨t,done,back,keep,?_⟩
  rw [mask]
  exact report_correct n reset path call
end VSIM.Pair

open VSIM.Pair
-- Device-specific application links must instantiate these again at the
-- final load addresses. The full trace claims apply to Linked.program.
open Lean in
run_cmd do
  let roots := [``Linked.result,``Linked.program,``Linked.vsim_pair_init_file,``Linked.vsim_pair_step_file,
    ``Linked.reject_vsim_pair_init,``Linked.reject_vsim_pair_step,
    ``Program.lifetime,``Program.progress,``Program.pending,``Program.closure,``Program.separate,``Program.no_double,
    ``Program.stable,``Program.late_append,``Program.sticky,``Program.promised,
    ``quarantine,``full,``broken_promise,``isolation,``output_mask,``invariant,
    ``Imu.Deadline.observation_eligible_iff,``Imu.Deadline.observation_withheld_iff]
  for root in roots do
    let axes ← collectAxioms root
    for ax in axes do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    IO.println s!"{root} {axes}"
