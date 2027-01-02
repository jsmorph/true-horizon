import vsim.selection.Linked
import vsim.selection.Negative
import vsim.selection.proof.Wiring
import vsim.selection.proof.Dwell
import vsim.selection.proof.Reasons
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 5000000

theorem classification {x y} (s : StepRule x y) :
    y 5 = if dual x then (if agrees x then 1 else if far x then 2 else 4) else 0 := by
  have f : y 5 = flag (agrees x) ||| flag (far x)*2 ||| flag (uncertain x)*4 :=
    field s 5 (by decide)
  rw [f]
  cases h : dual x
  · simp [flag,uncertain,agrees,far,h]
  · cases a : agrees x
    · cases b : far x <;> simp [flag,uncertain,h,a,b]
    · simp [flag,uncertain,h,a,exclusive a]

theorem latch {x y} (s : StepRule x y) :
    backup y = if y 0 == 0 then backup x else y 0 == 2 := by
  have l : y 21 = flag (chooseB x || (backup x && !chooseA x)) := field s 21 (by decide)
  have f : y 0 = flag (chooseA x) ||| flag (chooseB x)*2 := field s 0 (by decide)
  rw [backup,l,f]
  cases a : chooseA x
  · cases b : chooseB x <;> cases k : backup x <;> rfl
  · have b : chooseB x = false := by simp [chooseB,a]
    rw [b]
    cases backup x <;> rfl

-- From the actual entry state through the return to the caller. No
-- assumption about scratch contents, output register or successful run.
theorem Linked.result {b start xs} (reset : Linked.program.init b start)
    (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (history : Linked.program.Runs start xs (view s.mem (s.x 10)))
    (loadedStep : loaded code Linked.program.stepPC (Dwell.unpack Linked.program.stepBytes))
    (entry : s.pc = Linked.program.stepPC) (ra : Address s)
    (ram : Region p (s.x 10) SelectionStep.size) :
    let x := view s.mem (s.x 10)
    ∃ t, run p σ code (steps SelectionStep.rows) s = some t ∧
      t.pc = s.x 1 ∧ Preserved (s.x 10) SelectionStep.size s t ∧
      let y := view t.mem (s.x 10)
      stepLaw x y ∧ t.x 10 = y 0 ∧
      bindings y = [b 25,b 26,b 27,b 28,b 29,b 30] ∧
      stored y = timer (xs ++ [x]) ∧
      (chosenFields y = (0,0,0,0) ∨ Release x y 0 ∨ Release x y 1) := by
  obtain ⟨t,done,ret,keep,law,value⟩ := Linked.program.step.2 p σ code s loadedStep entry ra ram
  have c : Linked.program.call (view s.mem (s.x 10)) (view t.mem (s.x 10)) :=
    ⟨p,σ,code,s,t,loadedStep,entry,ra,ram,rfl,done,fun _ _ => rfl⟩
  exact ⟨t,done,ret,keep,law,value,Program.bound reset (.push history c),
    Program.dwell reset (.push history c),result_cases law.1⟩

open Lean in
run_cmd do
  let roots := [``Linked.program,``Linked.result,``Linked.vsim_selection_init_file,
    ``Linked.vsim_selection_step_file,``Linked.reject_vsim_selection_init,
    ``Linked.reject_vsim_selection_step,``gate,``port_exact,``receipts_exact,``within_iff,``residual,
    ``limits,``comparison,``exclusive,``classification,``latch,``together,``selected,``qualified,
    ``prediction,``withhold,``conflict,``failover,``isolation,``preference,``diagnosis,
    ``contaminated,``retirement,``Program.no_reuse,``Program.realign,``locked,``Program.sticky,
    ``Program.ambiguity,``missed_iff,``elapsed,``waiting_iff,``Program.dwell,``Program.hysteresis,
    ``Program.bound,``Program.alias_lock,``release,``result_cases]
  for root in roots do
    let axes ← collectAxioms root
    for ax in axes do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    IO.println s!"{root} {axes}"
end VSIM.Selection
