import rv32.glide.Score
import rv32.glide.Capture
import rv32.glide.Relay
import rv32.glide.Screen
import rv32.glide.Update
import rv32.glide.Held
import rv32.glide.Exchange
import rv32.glide.Joined
import rv32.glide.Atomic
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
    ``Channel.schedule,``Channel.initial,``Channel.publish_rule,``Channel.take_rule,``Channel.progress,
    ``Bridge.publish_image,``Bridge.poll_image,``Bridge.take_image,``Bridge.Target.target_image,
    ``Bridge.Fill.count_rule,``Bridge.Fill.gate_rule,``Bridge.Fill.index_rule,``Bridge.Fill.fav_rule,
    ``Bridge.Fill.relocation,``Bridge.Fill.rank_call,``Bridge.Fill.setup,``Bridge.Fill.finish,
    ``Bridge.Fill.row_image,``Bridge.Fill.loop_image,``Bridge.Fill.fill_image,``Bridge.Fill.offers,
    ``Bridge.Fill.Represents.batch,``Bridge.Fill.supply_image,``Bridge.Glue.both,
    ``Bridge.Glue.ballot_image,``Bridge.Glue.Ballot.decision,``Bridge.Glue.forward_checked,
    ``Bridge.Glue.failed,``Bridge.Glue.target_gate,
    ``Bridge.Glue.octets,``Bridge.Glue.Delivered.shared,``Bridge.Glue.joined_image,
    ``Bridge.Glue.update_image,``Bridge.screen_edge,
    ``Bridge.Glue.prepare_image,``Bridge.Glue.watch_args,``Bridge.Glue.held_ballot,``Bridge.Glue.held_target,
    ``Bridge.Glue.post_link,``Bridge.Glue.producer_image,``Bridge.Glue.post_payload,
    ``Bridge.Glue.take_link,``Bridge.Glue.consumer_args,``Bridge.Glue.branch,``Bridge.Glue.adopt,
    ``Bridge.Glue.empty_image,``Bridge.Glue.receive_image,``Bridge.Glue.exchange_image,
    ``Bridge.Glue.Score.images,``Bridge.Glue.Score.control,``Bridge.Glue.Score.store_image,
    ``Bridge.Glue.Score.trip_store,``Bridge.Glue.Score.frame_score,
    ``Bridge.Glue.Score.listed_score,``Bridge.Glue.Score.destination_score,
    ``Bridge.Glue.Work.Listed.copy_image,``Bridge.Glue.Work.Destination.copy_image,
    ``Bridge.Glue.Work.read_copy,``Bridge.Glue.Work.read_count,``Bridge.Glue.Work.outside,
    ``Bridge.Glue.Work.Stored.result,``Bridge.Glue.Work.position,``Bridge.Glue.Work.bounds,
    ``Bridge.Glue.Work.unchanged,``Bridge.Glue.Work.captured,``Bridge.Glue.Work.destination,
    ``Bridge.Glue.Work.listed,``Bridge.Glue.Work.listed_member,``Bridge.Glue.Work.at_post,
    ``Bridge.Glue.low_region,``Bridge.Glue.replace_image,``Bridge.Glue.producer_step,
    ``Bridge.Glue.overwrite_image,``Bridge.Glue.retain_image,``Bridge.Glue.relay_image,
    ``Bridge.Glue.Held.snapshot,``Bridge.Glue.Held.packet,``Bridge.Glue.Snapshot.published,
    ``Bridge.Glue.Snapshot.watched,``Bridge.Glue.payload_image,
    ``Bridge.Choose.gate_image,``Bridge.Shared.load,``Bridge.observation_image]
  for thm in names do
    for ax in ← collectAxioms thm do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
  logInfo m!"Checked dependencies of {names.length} glide theorems"

#print axioms Bridge.screen_edge
#print axioms Bridge.Glue.update_image
#print axioms Bridge.Glue.held_ballot
#print axioms Bridge.Glue.held_target
#print axioms Bridge.Glue.post_payload
#print axioms Bridge.Glue.exchange_image
#print axioms Bridge.Glue.Score.trip_store
#print axioms Bridge.Glue.Score.listed_score
#print axioms Bridge.Glue.Score.destination_score
#print axioms Bridge.Glue.Work.Listed.copy_image
#print axioms Bridge.Glue.Work.Destination.copy_image
#print axioms Bridge.Glue.Work.listed_member
#print axioms Bridge.Glue.Work.at_post
#print axioms Bridge.Glue.relay_image
#print axioms Bridge.Glue.retain_image
#print axioms Bridge.Glue.payload_image
#print axioms Bridge.publish_image
#print axioms Bridge.take_image
#print axioms Bridge.Fill.fill_image
#print axioms Bridge.Glue.ballot_image
#print axioms Bridge.Glue.target_gate
#print axioms Bridge.Glue.joined_image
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
