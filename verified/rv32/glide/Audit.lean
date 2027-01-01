import rv32.glide.Series
import rv32.glide.TileChain
import rv32.glide.RouteError
import rv32.glide.Observation
import rv32.glide.Ballot
import rv32.glide.Survey
import rv32.glide.Performance
import rv32.glide.Through
import rv32.glide.Calls
import rv32.glide.Envelope
namespace GlideRV

-- Every public composition theorem must pass the same dependency
-- policy as the per-symbol proof, even when imported from another file.
open Lean in
run_cmd do
  let names := [``transfer,``longTransfer,``return_image,``loop_return_image,``ray_image,``minimum_image,
    ``best_image,``planned_image,``field_image,``radial_image,``ray_reference,
    ``quant_image,``nearest_bound,``product_error,``flight_bound,``solve_image,``components_image,
    ``levels_image,``corner_image,``grid_image,``same_cell,``peak_image,``clearance_image,``gap_image,
    ``reachable_first,``election_image,``no_short_winner,``progress,``update_image,
    ``latch_image,``watch_image,``dispatch_image,``profile_image,``panel_image,``unopposed_image,
    ``cell_envelope,``interval_clearance,``minimum_bound,
    ``Bridge.identical,``Bridge.notify_image,``Bridge.Record.pace,``Bridge.Record.initial,
    ``Bridge.Record.interpret,``Bridge.next_ready,``Bridge.handoff_image,``Bridge.delivery_image,
    ``Bridge.body_image,``Bridge.setup_image,``Bridge.dispatcher,``Bridge.through_image,
    ``Binary.near,``Binary.endpoints,``Bridge.Aircraft.identical,``Bridge.Aircraft.flight_image,
    ``Bridge.Aircraft.conversions,``Bridge.Aircraft.proposal,``Bridge.Aircraft.components,
    ``Bridge.Aircraft.performance,``Bridge.Aircraft.solution_image,
    ``Bridge.Grid.identical,``Bridge.Ray.identical,``Bridge.Field.identical,
    ``Bridge.grid_image,``Bridge.reach_image,``Bridge.clearance_image,
    ``Bridge.Rank.identical,``Bridge.Choose.identical,``Bridge.At.indexed,
    ``Bridge.ranking_image,``Bridge.selection_image,
    ``Bridge.tile_image,``Bridge.reachable_tiles,``Bridge.elevation_boundary,``Bridge.all_errors,``Bridge.route_error,``Bridge.PathMemory.load,``Bridge.PathMemory.accepted,``Bridge.Ray.Extent.computed,
    ``Bridge.Ray.Extent.planned,``Bridge.path_reach,``Bridge.trip_image,``Bridge.admission_image,``Bridge.batch_image,``Bridge.picked_image,
    ``Bridge.interval_image,``Bridge.Retained.state,``Bridge.carry_image,``Bridge.fresh_image,``Bridge.series_image,``Bridge.cold_series,
    ``Bridge.Choose.gate_image,``Bridge.Shared.load,``Bridge.observation_image]
  for thm in names do
    for ax in ← collectAxioms thm do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
  logInfo m!"Checked dependencies of {names.length} glide theorems"

#print axioms Bridge.series_image
#print axioms Bridge.cold_series
#print axioms Bridge.path_reach
#print axioms Bridge.route_error
#print axioms Bridge.observation_image
#print axioms Bridge.ranking_image
#print axioms Bridge.selection_image
#print axioms longTransfer
#print axioms Bridge.grid_image
#print axioms Bridge.reach_image
#print axioms Bridge.clearance_image
#print axioms Bridge.Aircraft.solution_image
#print axioms Bridge.through_image
#print axioms panel_image
#print axioms unopposed_image
end GlideRV
