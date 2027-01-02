import vsim.integrity.Linked
import vsim.integrity.Negative
import vsim.integrity.proof.Laws

open P4 GlideRV VSIM
namespace VSIM.Integrity

theorem high_water {x y} (step : StepRule x y) :
    y 11 = (if ok x && sample x then max (x 11) (x 30) else x 11) ∧
    (fresh x = false → lastTime y = lastTime x ∧
      ∀ i : Axis, lastRaw y i = lastRaw x i ∧ counter y i = counter x i) := by
  have k : y 11 = if fresh x then x 30 else x 11 := field step 11 (by decide)
  constructor
  · rw [k,fresh]
    cases ok x && sample x <;> simp
    change (if x 11 < x 30 then x 30 else x 11) = (if x 11 ≤ x 30 then x 30 else x 11)
    simp only [UInt32.le_iff_toNat_le,UInt32.lt_iff_toNat_lt]
    split <;> split <;> simp only [← UInt32.toNat_inj] <;> omega
  · intro no
    rw [saved_time step]
    simp [no,saved_code step,saved_count step,count]

-- A sequence gap or a replay cannot fabricate a comparison. When a
-- repetition bit fires there are 100 actual matching comparisons.
theorem Program.repetition {p : Program} {b start xs x y} (reset : p.init b start)
    (path : p.Runs start xs x) (call : p.call x y) (i : Axis) :
    repeated x i = true ↔ fresh x = true ∧
      100 ≤ equalTail i ((Log.replayLog (b 21) xs).advance x).frames := by
  have m := next_model (history reset path) (refines call)
  have eq := m.repeats i
  rw [saved_count (refines call)] at eq
  simp only [repeated,Bool.and_eq_true,beq_iff_eq,← UInt32.toNat_inj,eq,UInt32.reduceToNat]
  apply and_congr_right
  intro
  omega

-- The actual entry, caller's memory and register file. Execution of this
-- last call is a conclusion. The log is proof-only, without a length bound.
theorem Linked.result {b start xs} (reset : Linked.program.init b start)
    (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (history : Linked.program.Runs start xs (view s.mem (s.x 10)))
    (loadedStep : loaded code Linked.program.stepPC (Dwell.unpack Linked.program.stepBytes))
    (entry : s.pc = Linked.program.stepPC) (ra : Address s)
    (ram : Region p (s.x 10) IntegrityStep.size) :
    let x := view s.mem (s.x 10)
    let h := Log.replayLog (b 21) (xs ++ [x])
    ∃ t, run p σ code (steps IntegrityStep.rows) s = some t ∧
      t.pc = s.x 1 ∧ Preserved (s.x 10) IntegrityStep.size s t ∧
      stepLaw x (view t.mem (s.x 10)) ∧
      Models (view t.mem (s.x 10)) h ∧
      t.x 10 = flag (decide (2 ≤ h.run.length)) := by
  obtain ⟨t,done,ret,keep,law,value⟩ := Linked.program.step.2 p σ code s loadedStep entry ra ram
  have c : Linked.program.call (view s.mem (s.x 10)) (view t.mem (s.x 10)) :=
    ⟨p,σ,code,s,t,loadedStep,entry,ra,ram,rfl,done,fun _ _ => rfl⟩
  have m := Program.history reset (.push history c)
  exact ⟨t,done,ret,keep,law,m,value.trans m.status⟩

open Lean in
run_cmd do
  let roots := [``Linked.program,``Linked.result,``Linked.vsim_integrity_init_file,
    ``Linked.vsim_integrity_step_file,``Linked.reject_vsim_integrity_init,
    ``Linked.reject_vsim_integrity_step,``past_iff,``elapsed,``span_iff,``skew_exact,
    ``clock_exact,``difference,``usable,``replay_iff,``gap_iff,``silence_iff,``clip_iff,
    ``high_water,``diagnosis,``clean_iff,``withholding,``sample_law,``tick_law,
    ``Program.history,``Program.repetition,``Program.sticky,``Program.recovery]
  for root in roots do
    let axes ← collectAxioms root
    for ax in axes do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    IO.println s!"{root} {axes}"
end VSIM.Integrity
