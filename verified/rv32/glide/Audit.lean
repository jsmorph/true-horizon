import rv32.glide.Calls
import rv32.glide.Envelope
namespace GlideRV

-- Every public composition theorem must pass the same dependency
-- policy as the per-symbol proof, even when imported from another file.
open Lean in
run_cmd do
  let names := [``transfer,``return_image,``loop_return_image,``ray_image,``minimum_image,
    ``best_image,``planned_image,``field_image,``radial_image,``ray_reference,
    ``quant_image,``nearest_bound,``product_error,``flight_bound,``solve_image,``components_image,
    ``levels_image,``corner_image,``grid_image,``same_cell,``peak_image,``clearance_image,``gap_image,
    ``reachable_first,``election_image,``no_short_winner,``progress,``update_image,
    ``latch_image,``watch_image,``dispatch_image,``profile_image,``panel_image,``unopposed_image,
    ``cell_envelope,``interval_clearance,``minimum_bound]
  for thm in names do
    for ax in ← collectAxioms thm do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
  logInfo m!"Checked dependencies of {names.length} glide theorems"

#print axioms panel_image
#print axioms unopposed_image
end GlideRV
