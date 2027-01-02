import vsim.proof.Trace
import vsim.proof.Linked
import vsim.selection.proof.Spec

open P4 GlideRV
namespace VSIM.Selection
open VSIM.Policy

def gate : VSIM.Module := ⟨_,_,_,_,VSIM.Linked.vsim_init_file,VSIM.Linked.vsim_step_file⟩

-- One witness per required use. The caller binds the receipt to the
-- computation and serializes the query with consumption of the decision.
structure Evidence (v : Words) (d : Nat) where
  b : Words
  start : Words
  xs : List Words
  x : Words
  y : Words
  between : List Words
  q : Words
  out : Words
  first : gate.init b start
  before : gate.Trace start xs x
  step : gate.call x y
  sampled : sample x = true
  granted : y 0 = 1
  after : gate.Trace y between q
  useStep : gate.call q out
  kind : q 19 = 3
  copy : original y q
  verdict : v (port d) = out 0
  session : v (port d+1) = q 18
  event : v (port d+2) = q 19
  lo : v (port d+3) = q 21
  hi : v (port d+4) = q 22

def Current {v d} (e : Evidence v d) :=
  (∀ a ∈ e.between, intact a = true) ∧ running e.q = true ∧
  (stamp e.x 21).us ≤ (stamp e.q 21).us ∧ (stamp e.q 21).us < (deadline e.x).us ∧
  e.q 18 = v (role d) ∧ e.q 21 = v 27 ∧ e.q 22 = v 28

theorem port_exact {v d} (e : Evidence v d) : dep v d = true ↔ Current e := by
  have ok := VSIM.Module.use e.first e.before e.step e.sampled e.granted e.after e.useStep e.kind e.copy
  simp only [dep,Bool.and_eq_true,beq_iff_eq,e.verdict,e.session,e.event,e.kind,e.lo,e.hi,
    ok,Current,and_true,and_assoc]

theorem receipts_exact {v i} (g : Evidence v (3*i)) (a : Evidence v (3*i+1))
    (o : mode v i = 2 → Evidence v (3*i+2)) :
    receipts v i = true ↔ Current g ∧ Current a ∧ ∀ h, Current (o h) := by
  simp only [receipts,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,
    port_exact g,port_exact a,and_assoc]
  by_cases h : mode v i = 2
  · simp [h,port_exact (o h)]
  · simp [h]

open Lean in
run_cmd do
  for root in [``gate,``port_exact,``receipts_exact] do
    let axes ← collectAxioms root
    for ax in axes do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    IO.println s!"{root} {axes}"
end VSIM.Selection
