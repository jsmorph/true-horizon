import rv32.glide.FieldScorePath
import rv32.glide.ScoreBoundary
import rv32.glide.PacketHeadCopy
import rv32.glide.FiniteResult
import rv32.glide.FlightTimeCopy
import rv32.glide.WorkerPathCall
import rv32.glide.WorkerTimeEnd
import rv32.glide.SpanCase
import rv32.glide.ScreenUpdate
import rv32.glide.GeoModel
import rv32.glide.GeoUpdate
import rv32.glide.FullUpdate
import rv32.glide.Ingress
import rv32.glide.Display
import rv32.glide.Linkage
import rv32.glide.Cycle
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

-- Every public composition declaration must pass the same dependency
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
    ``Bridge.Glue.Flow.guard_image,``Bridge.Glue.Flow.Guarded.issued,``Bridge.Glue.Flow.Guarded.preserve,
    ``Bridge.Glue.Flow.row_separation,``Bridge.Glue.Flow.IsolatedRow.stores,
    ``Bridge.Glue.Flow.origin_image,``Bridge.Glue.Flow.issue,``Bridge.Glue.Flow.Issued.result,
    ``Bridge.Glue.Flow.History.copies,``Bridge.Glue.Flow.Source.origin,``Bridge.Glue.Flow.History.sources,
    ``Bridge.Glue.Flow.Clamp.unordered,``Bridge.Glue.Flow.Clamp.floor_zero,
    ``Bridge.Glue.Flow.Clamp.below_limit,``Bridge.Glue.Flow.Clamp.exact_clamp,
    ``Bridge.Glue.Flow.Clamp.linked,``Bridge.Glue.Flow.Clamp.Steps.join,
    ``Bridge.Glue.Flow.Clamp.step,``Bridge.Glue.Flow.Clamp.fp_result,
    ``Bridge.Glue.Flow.Clamp.setup,``Bridge.Glue.Flow.Clamp.complete,
    ``Bridge.Glue.Flow.Clamp.preserved,``Bridge.Glue.Flow.Clamp.bridge,
    ``Bridge.Glue.Flow.Commit.linked,``Bridge.Glue.Flow.Commit.Steps.join,
    ``Bridge.Glue.Flow.Commit.step,``Bridge.Glue.Flow.Commit.sh,
    ``Bridge.Glue.Flow.Commit.lw,``Bridge.Glue.Flow.Commit.Fixed.join,
    ``Bridge.Glue.Flow.Commit.begin_save,``Bridge.Glue.Flow.Commit.reset,
    ``Bridge.Glue.Flow.Commit.rival,``Bridge.Glue.Flow.Commit.write_time,
    ``Bridge.Glue.Flow.Commit.run_save,``Bridge.Glue.Flow.Commit.corresponds,
    ``Bridge.Glue.Flow.Commit.refinement,``Bridge.Glue.Flow.Commit.handoff,
    ``Bridge.Glue.Flow.Listed.linked,``Bridge.Glue.Flow.Listed.step,
    ``Bridge.Glue.Flow.Listed.Stable.join,``Bridge.Glue.Flow.Listed.Access.move,
    ``Bridge.Glue.Flow.Listed.Stable.same,``Bridge.Glue.Flow.Listed.value,
    ``Bridge.Glue.Flow.Listed.start,``Bridge.Glue.Flow.Listed.size,
    ``Bridge.Glue.Flow.Listed.begin_rows,``Bridge.Glue.Flow.Listed.read_row,
    ``Bridge.Glue.Flow.Listed.found,``Bridge.Glue.Flow.Listed.advance,
    ``Bridge.Glue.Flow.Listed.Stable.eq,``Bridge.Glue.Flow.Listed.loop,
    ``Bridge.Glue.Flow.Listed.find,``Bridge.Glue.Flow.Listed.same_result,
    ``Bridge.Glue.Flow.Listed.select,``Bridge.Glue.Flow.Listed.composed,
    ``Bridge.Glue.Flow.Listed.append,``Bridge.Glue.Flow.Listed.Walk.executed,
    ``Bridge.Glue.Flow.Listed.overrun,``Bridge.Glue.Flow.Guard.threshold,
    ``Bridge.Glue.Flow.Guard.byte,``Bridge.Glue.Flow.Guard.Steps.join,
    ``Bridge.Glue.Flow.Guard.linked,``Bridge.Glue.Flow.Guard.step,
    ``Bridge.Glue.Flow.Guard.clear,``Bridge.Glue.Flow.Guard.flw,
    ``Bridge.Glue.Flow.Guard.test,``Bridge.Glue.Flow.Guard.lw,
    ``Bridge.Glue.Flow.Guard.copy,``Bridge.Glue.Flow.Guard.words_loaded,
    ``Bridge.Glue.Flow.Guard.admit_field,``Bridge.Glue.Flow.Guard.evaluate,
    ``Bridge.Glue.Flow.Guard.Layout.move,``Bridge.Glue.Flow.Guard.place,
    ``Bridge.Glue.Flow.Guard.readable,``Bridge.Glue.Flow.Guard.raw_word,
    ``Bridge.Glue.Flow.Guard.preserved,``Bridge.Glue.Flow.Guard.delivered,
    ``Bridge.Glue.Flow.Guard.display,``Bridge.Glue.Flow.Resume.linked,
    ``Bridge.Glue.Flow.Resume.tick,``Bridge.Glue.Flow.Resume.sw,
    ``Bridge.Glue.Flow.Resume.lhu,``Bridge.Glue.Flow.Resume.executed,
    ``Bridge.Glue.Flow.transit_via,
    ``Bridge.Glue.ScoreABI.subtract_bias,
    ``Bridge.Glue.Flow.WorkerScore.linked,
    ``Bridge.Glue.Flow.WorkerScore.exactWords,
    ``Bridge.Glue.Flow.WorkerScore.lookupWord,
    ``Bridge.Glue.Flow.WorkerScore.decoded,
    ``Bridge.Glue.Flow.WorkerScore.lookupOp,
    ``Bridge.Glue.Flow.WorkerScore.Steps.join,
    ``Bridge.Glue.Flow.WorkerScore.fetched,
    ``Bridge.Glue.Flow.WorkerScore.begin,
    ``Bridge.Glue.Flow.WorkerScore.test,
    ``Bridge.Glue.Flow.WorkerScore.carry_word,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep1,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep2,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep3,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep4,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep5,
    ``Bridge.Glue.Flow.WorkerScore.highEffect,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep6,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep7,
    ``Bridge.Glue.Flow.WorkerScore.argumentStep8,
    ``Bridge.Glue.Flow.WorkerScore.args,
    ``Bridge.Glue.Flow.WorkerScore.arg_low,
    ``Bridge.Glue.Flow.WorkerScore.arg_high_raw,
    ``Bridge.Glue.Flow.WorkerScore.readWritten,
    ``Bridge.Glue.Flow.WorkerScore.arg_test,
    ``Bridge.Glue.Flow.WorkerScore.arg_high,
    ``Bridge.Glue.Flow.WorkerScore.signed_argument,
    ``Bridge.Glue.Flow.WorkerScore.arguments,
    ``Bridge.Glue.Flow.WorkerScore.effectRead,
    ``Bridge.Glue.Flow.WorkerScore.effectStore,
    ``Bridge.Glue.Flow.WorkerScore.mature_run,
    ``Bridge.Glue.Flow.WorkerScore.empty_run,
    ``Bridge.Glue.Flow.WorkerScore.patchWord,
    ``Bridge.Glue.Flow.WorkerScore.mature_feet,
    ``Bridge.Glue.Flow.WorkerScore.mature_distance,
    ``Bridge.Glue.Flow.WorkerScore.mature_ground,
    ``Bridge.Glue.Flow.WorkerScore.mature_memory,
    ``Bridge.Glue.Flow.WorkerScore.mature_result,
    ``Bridge.Glue.Flow.WorkerScore.empty_result,
    ``Bridge.Glue.Flow.WorkerScore.converted_result,
    ``Bridge.Glue.Flow.WorkerScore.enter_rom,
    ``Bridge.Glue.Flow.WorkerScore.score_zero,
    ``Bridge.Glue.Flow.WorkerScore.score_nonzero,
    ``Bridge.Glue.Flow.WorkerScore.lower_boundary,
    ``Bridge.Glue.Flow.WorkerScore.upper_boundary,
    ``Bridge.Glue.Flow.SpareReturn.linked,
    ``Bridge.Glue.Flow.SpareReturn.fetched,
    ``Bridge.Glue.Flow.SpareReturn.trace,
    ``Bridge.Glue.Flow.SpareReturn.ready,
    ``Bridge.Glue.Flow.SpareReturn.properties,
    ``Bridge.Glue.Flow.SpareReturn.complete,
    ``Bridge.Glue.Flow.SpareReturn.patch_word_away,
    ``Bridge.Glue.Flow.SpareReturn.field_positions,
    ``Bridge.Glue.Flow.SpareReturn.stored_fields,
    ``Bridge.Glue.Flow.SpareReturn.field_result,
    ``Bridge.Glue.Flow.SpareReturn.back_linked,
    ``Bridge.Glue.Flow.SpareReturn.back_run,
    ``Bridge.Glue.Flow.SpareReturn.return_to_path,
    ``Bridge.Glue.Flow.SpareReturn.score_frame,
    ``Bridge.Glue.Flow.SpareReturn.exit_to_path,
    ``Bridge.Glue.Flow.SpareReturn.rom_word,
    ``Bridge.Glue.Flow.SpareReturn.rom_frame,
    ``Bridge.Glue.Flow.SpareReturn.zero_to_path,
    ``Bridge.Glue.Flow.SpareReturn.nonzero_to_path,
    ``Bridge.Glue.Flow.SpareReturn.field_apart,
    ``Bridge.Glue.Flow.SpareReturn.field_word,
    ``Bridge.Glue.Flow.SpareReturn.field_pair,
    ``Bridge.Glue.Flow.SpareReturn.field_entry,
    ``Bridge.Glue.Flow.SpareReturn.field_to_score,
    ``Bridge.Glue.Flow.SpareReturn.field_to_second_path,
    ``Bridge.Glue.Flow.PacketTail.linked,
    ``Bridge.Glue.Flow.PacketTail.fetched,
    ``Bridge.Glue.Flow.PacketTail.trace,
    ``Bridge.Glue.Flow.PacketTail.ready_shape,
    ``Bridge.Glue.Flow.PacketTail.ready,
    ``Bridge.Glue.Flow.PacketTail.packet_memory,
    ``Bridge.Glue.Flow.PacketTail.entered,
    ``Bridge.Glue.Flow.PacketTail.complete,
    ``Bridge.Glue.Flow.PacketTail.wordPosition,
    ``Bridge.Glue.Flow.PacketTail.written_read,
    ``Bridge.Glue.Flow.PacketTail.packet_word,
    ``Bridge.Glue.Flow.PacketTail.outside,
    ``Bridge.Glue.Flow.PacketTail.writes_valid,
    ``Bridge.Glue.Flow.PacketTail.preserves,
    ``Bridge.Glue.Flow.PacketTail.framed,
    ``Bridge.Glue.Flow.PacketTail.packet_input,
    ``Bridge.Glue.Flow.PacketTail.domain_from_packet,
    ``Bridge.Glue.Flow.PacketTail.packet_to_copy,
    ``Bridge.Glue.Flow.PacketHead.linked,
    ``Bridge.Glue.Flow.PacketHead.fetched,
    ``Bridge.Glue.Flow.PacketHead.trace,
    ``Bridge.Glue.Flow.PacketHead.first_ready,
    ``Bridge.Glue.Flow.PacketHead.second_ready,
    ``Bridge.Glue.Flow.PacketHead.first_entered,
    ``Bridge.Glue.Flow.PacketHead.second_entered,
    ``Bridge.Glue.Flow.PacketHead.cosine_call,
    ``Bridge.Glue.Flow.PacketHead.sine_call,
    ``Bridge.Glue.Flow.PacketHead.retained_word,
    ``Bridge.Glue.Flow.PacketHead.Stable.join,
    ``Bridge.Glue.Flow.PacketHead.Stable.frame,
    ``Bridge.Glue.Flow.PacketHead.retained_ne,
    ``Bridge.Glue.Flow.PacketHead.written_preserve,
    ``Bridge.Glue.Flow.PacketHead.first_valid,
    ``Bridge.Glue.Flow.PacketHead.second_valid,
    ``Bridge.Glue.Flow.PacketHead.prefix_stable,
    ``Bridge.Glue.Flow.PacketHead.trig_stable,
    ``Bridge.Glue.Flow.PacketHead.room,
    ``Bridge.Glue.Flow.PacketHead.first_words,
    ``Bridge.Glue.Flow.PacketHead.second_words,
    ``Bridge.Glue.Flow.PacketHead.head_to_tail,
    ``Bridge.Glue.Flow.PacketHead.domain_eq,
    ``Bridge.Glue.Flow.PacketHead.head_to_copy,
    ``Bridge.Glue.Flow.Finite.linked,
    ``Bridge.Glue.Flow.Finite.fetched,
    ``Bridge.Glue.Flow.Finite.trace,
    ``Bridge.Glue.Flow.Finite.absolute,
    ``Bridge.Glue.Flow.Finite.compare,
    ``Bridge.Glue.Flow.Finite.flags_value,
    ``Bridge.Glue.Flow.Finite.flags_low,
    ``Bridge.Glue.Flow.Finite.flags_invalid,
    ``Bridge.Glue.Flow.Finite.tick1,
    ``Bridge.Glue.Flow.Finite.tick2,
    ``Bridge.Glue.Flow.Finite.tick3,
    ``Bridge.Glue.Flow.Finite.tick4,
    ``Bridge.Glue.Flow.Finite.tick5,
    ``Bridge.Glue.Flow.Finite.tick6,
    ``Bridge.Glue.Flow.Finite.tick7,
    ``Bridge.Glue.Flow.Finite.run7,
    ``Bridge.Glue.Flow.Finite.load_address,
    ``Bridge.Glue.Flow.Finite.result,
    ``Bridge.Glue.Flow.Finite.complete,
    ``Bridge.Glue.Flow.WorkerReturn.linked,
    ``Bridge.Glue.Flow.WorkerReturn.fetched,
    ``Bridge.Glue.Flow.WorkerReturn.trace,
    ``Bridge.Glue.Flow.WorkerReturn.ready_shape,
    ``Bridge.Glue.Flow.WorkerReturn.ready,
    ``Bridge.Glue.Flow.WorkerReturn.properties,
    ``Bridge.Glue.Flow.WorkerReturn.complete,
    ``Bridge.Glue.Flow.WorkerReturn.time_and_return,
    ``Bridge.Glue.Flow.WorkerReturn.savedOwner,
    ``Bridge.Glue.Flow.WorkerReturn.copyEntry,
    ``Bridge.Glue.Flow.WorkerReturn.through_time_copy,
    ``Bridge.Glue.Flow.PathReturn.linked,
    ``Bridge.Glue.Flow.PathReturn.fetch,
    ``Bridge.Glue.Flow.PathReturn.trace,
    ``Bridge.Glue.Flow.PathReturn.jump,
    ``Bridge.Glue.Flow.PathReturn.sharedReady,
    ``Bridge.Glue.Flow.PathReturn.extraReady,
    ``Bridge.Glue.Flow.PathReturn.sharedDone,
    ``Bridge.Glue.Flow.PathReturn.common_return,
    ``Bridge.Glue.Flow.PathReturn.accepted_return,
    ``Bridge.Glue.Flow.PathReturn.frame_apart,
    ``Bridge.Glue.Flow.PathReturn.frame_word,
    ``Bridge.Glue.Flow.PathReturn.speed_word,
    ``Bridge.Glue.Flow.PathReturn.flight_return,
    ``Bridge.Glue.Flow.PathCall.linked,
    ``Bridge.Glue.Flow.PathCall.fetched,
    ``Bridge.Glue.Flow.PathCall.complete,
    ``Bridge.Glue.Flow.PathReturn.worker_frame,
    ``Bridge.Glue.Flow.PathReturn.flight_to_copy,
    ``Bridge.Glue.Flow.FP32.units_lt,
    ``Bridge.Glue.Flow.FP32.grid_lt,
    ``Bridge.Glue.Flow.FP32.bracketed,
    ``Bridge.Glue.Flow.FP32.neighbors,
    ``Bridge.Glue.Flow.FP32.optimal,
    ``Bridge.Glue.Flow.FP32.encoded,
    ``Bridge.Glue.Flow.FP32.rounded,
    ``Bridge.Glue.Flow.FP32.ordinary,
    ``Bridge.Glue.Flow.FP32.integer,
    ``Bridge.Glue.Flow.FP32.signed,
    ``Bridge.Glue.Flow.FP32.mul_correct,
    ``Bridge.Glue.Flow.FP32.div_correct,
    ``Bridge.Glue.Flow.FP32.Lower,
    ``Bridge.Glue.Flow.FP32.Upper,
    ``Bridge.Glue.Flow.FP32.exactGrid,
    ``Bridge.Glue.Flow.FP32.uint32_finite,
    ``Bridge.Glue.Flow.FP32.ground_speed,
    ``Bridge.Glue.Flow.WorkerTime.linked,
    ``Bridge.Glue.Flow.WorkerTime.exactWords,
    ``Bridge.Glue.Flow.WorkerTime.lookupWord,
    ``Bridge.Glue.Flow.WorkerTime.lookupOp,
    ``Bridge.Glue.Flow.WorkerTime.Steps.join,
    ``Bridge.Glue.Flow.WorkerTime.fetched,
    ``Bridge.Glue.Flow.WorkerTime.loadConstant,
    ``Bridge.Glue.Flow.WorkerTime.loadFloat,
    ``Bridge.Glue.Flow.WorkerTime.first,
    ``Bridge.Glue.Flow.WorkerTime.prepared_pc,
    ``Bridge.Glue.Flow.WorkerTime.test_register,
    ``Bridge.Glue.Flow.WorkerTime.testOperands,
    ``Bridge.Glue.Flow.WorkerTime.prepared_test,
    ``Bridge.Glue.Flow.WorkerTime.prepared_speed,
    ``Bridge.Glue.Flow.WorkerTime.prepared_distance,
    ``Bridge.Glue.Flow.WorkerTime.prepared_stack,
    ``Bridge.Glue.Flow.WorkerTime.prepared_field,
    ``Bridge.Glue.Flow.WorkerTime.prepared_mem,
    ``Bridge.Glue.Flow.WorkerTime.prepared,
    ``Bridge.Glue.Flow.WorkerTime.branch,
    ``Bridge.Glue.Flow.WorkerTime.finite_run,
    ``Bridge.Glue.Flow.WorkerTime.infinite_run,
    ``Bridge.Glue.Flow.WorkerTime.store_run,
    ``Bridge.Glue.Flow.WorkerTime.speed_gate,
    ``Bridge.Glue.Flow.WorkerTime.finite_values,
    ``Bridge.Glue.Flow.WorkerTime.infinite_values,
    ``Bridge.Glue.Flow.WorkerTime.completed,
    ``Bridge.Glue.Flow.WorkerTime.complete,
    ``Bridge.Glue.Flow.Span.linked,
    ``Bridge.Glue.Flow.Span.write,
    ``Bridge.Glue.Flow.Span.registers,
    ``Bridge.Glue.Flow.Span.calculated,
    ``Bridge.Glue.Flow.Span.tracked,
    ``Bridge.Glue.Flow.Span.quiet,
    ``Bridge.Glue.Flow.Span.Fixed.join,
    ``Bridge.Glue.Flow.Span.fixed,
    ``Bridge.Glue.Flow.Span.transfer,
    ``Bridge.Glue.Flow.Span.reaches,
    ``Bridge.Glue.Flow.Span.append,
    ``Bridge.Glue.Flow.Span.finish,
    ``Bridge.Glue.Flow.Span.complete,
    ``Bridge.Glue.Flow.Span.inconsistent,
    ``Bridge.Glue.Flow.Span.saved,
    ``Bridge.Glue.Flow.Span.constant,
    ``Bridge.Glue.Flow.Span.attached,
    ``Bridge.Glue.Flow.Span.retained,
    ``Bridge.Glue.Flow.screen_image,``Bridge.Glue.Flow.screen_update,
    ``Bridge.Glue.Flow.Geo.positive_image,``Bridge.Glue.Flow.Geo.units_lt,
    ``Bridge.Glue.Flow.Geo.threshold,``Bridge.Glue.Flow.Geo.midpoint,
    ``Bridge.Glue.Flow.Geo.decimal_edge,``Bridge.Glue.Flow.Geo.comparison,
    ``Bridge.Glue.Flow.Geo.Steps.join,``Bridge.Glue.Flow.Geo.singleI,
    ``Bridge.Glue.Flow.Geo.full_step,``Bridge.Glue.Flow.Geo.signed,
    ``Bridge.Glue.Flow.Geo.bracketed,``Bridge.Glue.Flow.Geo.neighbors,
    ``Bridge.Glue.Flow.Geo.optimal,``Bridge.Glue.Flow.Geo.encoded,
    ``Bridge.Glue.Flow.Geo.model_rounded,``Bridge.Glue.Flow.Geo.model_correct,
    ``Bridge.Glue.Flow.Geo.linked,``Bridge.Glue.Flow.Geo.instruction,
    ``Bridge.Glue.Flow.Geo.atPC,``Bridge.Glue.Flow.Geo.Fixed.join,
    ``Bridge.Glue.Flow.Geo.lw,``Bridge.Glue.Flow.Geo.swsp,
    ``Bridge.Glue.Flow.Geo.lwsp,``Bridge.Glue.Flow.Geo.long_call,
    ``Bridge.Glue.Flow.Geo.sub_return,``Bridge.Glue.Flow.Geo.less_return,
    ``Bridge.Glue.Flow.Geo.spilled,``Bridge.Glue.Flow.Geo.Inputs.move,
    ``Bridge.Glue.Flow.Geo.load_args,``Bridge.Glue.Flow.Geo.mask_reg,
    ``Bridge.Glue.Flow.Geo.prepare,``Bridge.Glue.Flow.Geo.subtract,
    ``Bridge.Glue.Flow.Geo.magnitude,``Bridge.Glue.Flow.Geo.restore,
    ``Bridge.Glue.Flow.Geo.compare_call,``Bridge.Glue.Flow.Geo.axis,
    ``Bridge.Glue.Flow.Geo.Frame.join,``Bridge.Glue.Flow.Geo.frame_spill,
    ``Bridge.Glue.Flow.Geo.Map.limit_loaded,``Bridge.Glue.Flow.Geo.Frame.word,
    ``Bridge.Glue.Flow.Geo.Frame.pair,``Bridge.Glue.Flow.Geo.longitude,
    ``Bridge.Glue.Flow.Geo.presence,``Bridge.Glue.Flow.Geo.sign_branch,
    ``Bridge.Glue.Flow.Geo.hit,``Bridge.Glue.Flow.Geo.route,
    ``Bridge.Glue.Flow.Geo.from_slot,``Bridge.Glue.Flow.Geo.from_post,
    ``Bridge.Glue.Flow.Geo.panel_id,``Bridge.Glue.Flow.Geo.Checkpoint.selection,
    ``Bridge.Glue.Flow.Geo.only_target,``Bridge.Glue.Flow.Geo.retained,
    ``Bridge.Glue.Flow.Geo.at_reader,``Bridge.Glue.Flow.Geo.Config.advance,
    ``Bridge.Glue.Flow.Geo.decision,``Bridge.Glue.Flow.Geo.update,
    ``Bridge.Glue.Flow.Scanned.rows,``Bridge.Glue.Flow.decision_image,``Bridge.Glue.Flow.sampled_update,
    ``Bridge.Glue.Flow.primary_image,``Bridge.Glue.Flow.ui_image,``Bridge.Glue.Flow.picked_image,``Bridge.Glue.Flow.choice_image,
    ``Bridge.Glue.Flow.display_image,``Bridge.Glue.Flow.not_judged,``Bridge.Glue.Flow.entry_image,
    ``Bridge.Glue.Flow.shortcuts_code,``Bridge.Glue.Flow.enter_image,
    ``Bridge.Glue.Flow.absent_image,``Bridge.Glue.Flow.latitude_image,
    ``Bridge.Glue.Flow.lookup_code,``Bridge.Glue.Flow.guard_code,
    ``Bridge.Glue.Flow.first_match,``Bridge.Glue.Flow.located,``Bridge.Glue.Flow.overread,
    ``Bridge.Glue.Flow.thirteenth,``Bridge.Glue.Flow.one_round,``Bridge.Glue.Flow.scan_match,
    ``Bridge.Glue.Flow.initial_count,``Bridge.Glue.Flow.search_image,``Bridge.Glue.Flow.linked_limit,
    ``Bridge.Glue.Work.Prefix.word,``Bridge.Glue.Work.copy_prior,
    ``Bridge.Glue.Work.Later.retain,``Bridge.Glue.Work.posted,
    ``Bridge.Glue.Flow.at_offset,``Bridge.Glue.Flow.produced,``Bridge.Glue.Flow.Origin.watch,
    ``Bridge.Glue.Flow.field_apart,``Bridge.Glue.Flow.field_frame,
    ``Bridge.Glue.Flow.return_code,``Bridge.Glue.Flow.unchanged,
    ``Bridge.Glue.Flow.returned,``Bridge.Glue.Flow.through_copy,
    ``Bridge.Glue.Flow.read_code,``Bridge.Glue.Flow.reload_image,
    ``Bridge.Glue.Flow.Reloaded.outside,``Bridge.Glue.Flow.Reloaded.kept,
    ``Bridge.Glue.Flow.timer_code,``Bridge.Glue.Flow.timer_image,
    ``Bridge.Glue.Flow.persist_image,``Bridge.Glue.Flow.remember_image,
    ``Bridge.Glue.Flow.graph_image,``Bridge.Glue.Flow.checked,
    ``Bridge.Glue.Flow.change_keep,``Bridge.Glue.Flow.walk_keep,
    ``Bridge.Glue.Flow.corridor_image,``Bridge.Glue.Flow.seconds_code,
    ``Bridge.Glue.Flow.under_limit,``Bridge.Glue.Flow.capped,
    ``Bridge.Glue.Flow.time_rule,``Bridge.Glue.Flow.arrival_image,
    ``Bridge.Glue.Flow.handoff,``Bridge.Glue.Flow.raw_seconds,
    ``Bridge.Glue.Flow.transit_image,``Bridge.Glue.Flow.Transit.interval,
    ``Bridge.Glue.Flow.Transit.saved,``Bridge.Glue.Flow.Transit.reject,
    ``Bridge.Glue.Flow.Transit.judged,``Bridge.Glue.Flow.initial_image,
    ``Bridge.Glue.Flow.prior_time,``Bridge.Glue.Flow.Transit.cycle,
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
  let mut report := ""
  for thm in names do
    let kind ← match (← getEnv).find? thm with
      | some (.thmInfo _) => pure "theorem"
      | some (.defnInfo _) => pure "definition"
      | _ => throwError "Unexpected declaration kind {thm}"
    let deps ← collectAxioms thm
    for ax in deps do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
    report := report ++ thm.toString ++ "\t" ++ kind ++ "\t" ++ String.intercalate "," (deps.toList.map Name.toString) ++ "\n"
  if let some path ← IO.getEnv "GLIDE_AUDIT_REPORT" then
    IO.FS.writeFile path report
  logInfo m!"Checked dependencies of {names.length} glide declarations"

#print axioms Bridge.Glue.Flow.Listed.find
#print axioms Bridge.Glue.Flow.Listed.overrun
#print axioms Bridge.Glue.Flow.Guard.display
#print axioms Bridge.Glue.Flow.Resume.executed
#print axioms Bridge.Glue.Flow.Clamp.exact_clamp
#print axioms Bridge.Glue.Flow.Clamp.setup
#print axioms Bridge.Glue.Flow.Clamp.complete
#print axioms Bridge.Glue.Flow.Clamp.bridge
#print axioms Bridge.Glue.Flow.Commit.refinement
#print axioms Bridge.Glue.Flow.Commit.handoff
#print axioms Bridge.Glue.Flow.screen_image
#print axioms Bridge.Glue.Flow.screen_update
#print axioms Bridge.Glue.Flow.Geo.model_correct
#print axioms Bridge.Glue.Flow.Geo.decimal_edge
#print axioms Bridge.Glue.Flow.Geo.linked
#print axioms Bridge.Glue.Flow.Geo.route
#print axioms Bridge.Glue.Flow.Geo.Checkpoint.selection
#print axioms Bridge.Glue.Flow.Geo.update
#print axioms Bridge.Glue.Flow.guard_image
#print axioms Bridge.Glue.Flow.sampled_update
#print axioms Bridge.Glue.Flow.decision_image
#print axioms Bridge.Glue.Flow.primary_image
#print axioms Bridge.Glue.Flow.ui_image
#print axioms Bridge.Glue.Flow.entry_image
#print axioms Bridge.Glue.Flow.search_image
#print axioms Bridge.Glue.Flow.thirteenth
#print axioms Bridge.Glue.Flow.produced
#print axioms Bridge.Glue.Flow.Origin.watch
#print axioms Bridge.Glue.Flow.through_copy
#print axioms Bridge.Glue.Flow.reload_image
#print axioms Bridge.Glue.Flow.Transit.cycle
#print axioms Bridge.Glue.Flow.corridor_image
#print axioms Bridge.Glue.Flow.transit_image
#print axioms Bridge.Glue.Flow.Transit.judged
#print axioms Bridge.Glue.Flow.Transit.reject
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
#print axioms Bridge.Glue.Flow.Span.inconsistent
#print axioms Bridge.Glue.Flow.Span.complete
#print axioms Bridge.Glue.Flow.Span.attached
#print axioms Bridge.Glue.Flow.Span.retained
#print axioms Bridge.Glue.Flow.FP32.optimal
#print axioms Bridge.Glue.Flow.FP32.ground_speed
#print axioms Bridge.Glue.Flow.WorkerTime.linked
#print axioms Bridge.Glue.Flow.WorkerTime.complete
#print axioms Bridge.Glue.Flow.WorkerReturn.linked
#print axioms Bridge.Glue.Flow.WorkerReturn.complete
#print axioms Bridge.Glue.Flow.WorkerReturn.through_time_copy
#print axioms Bridge.Glue.Flow.PathReturn.linked
#print axioms Bridge.Glue.Flow.PathReturn.flight_return
#print axioms Bridge.Glue.Flow.PathCall.linked
#print axioms Bridge.Glue.Flow.PathCall.complete
#print axioms Bridge.Glue.Flow.PathReturn.flight_to_copy
#print axioms Bridge.Glue.Flow.SpareReturn.field_to_second_path
#print axioms Bridge.Glue.Flow.PacketTail.packet_to_copy
#print axioms Bridge.Glue.Flow.PacketHead.head_to_copy
#print axioms Bridge.Glue.Flow.Finite.complete
#print axioms Bridge.Glue.Flow.WorkerScore.score_nonzero
#print axioms Bridge.Glue.Flow.WorkerScore.lower_boundary
end GlideRV
