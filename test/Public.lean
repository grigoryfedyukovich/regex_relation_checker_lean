import RegexRel
import Lean.Util.FoldConsts

-- Regex semantics and matching
#check RegexRel.thompsonMachine_correct
#check RegexRel.thompson_eq_brzozowski
#check RegexRel.thompson_eq_antimirov

-- Parsing and compilation
#check RegexRel.RustParserComplete.admitted_iff_success
#check RegexRel.RustParsedMatchRouteContract.definitive_parsed_membership_receipts_have_identical_outcomes

-- Timed NFA execution and diagnostics
#check RegexRel.Outer.contract
#check RegexRel.ParserSites.contract

-- Reports and independent validation
#check RegexRel.MatchReport.contract

-- Configuration, orientation and resource limits
#check RegexRel.MatchConfig.contract
#check RegexRel.MatchArena.contract
#check RegexRel.MatchSource.contract

-- Exact completion and agreement
#check RegexRel.MatchRelG1.match_relative_complete
#check RegexRel.MatchRelG1.nine_worker_orientation_pairs
#check RegexRel.MatchRelG2.match_process_complete
#check RegexRel.MatchRelG3.released_definitive_pair
#check RegexRel.MatchRelE2LiteralControls.three_outcomes

-- Array implementations and captured operations
#check RegexRel.MatchRelG3Execution.checked_execution
#check RegexRel.MatchRelG3Measured.measured_release
#check RegexRel.MatchRelG3LookupArrays.analyze_eq

-- Public Match and sufficient bounds
#check RegexRel.MatchRelG3Endpoint.match_release_all
#check RegexRel.MatchRelG3Admitted.match_release_complete
#check RegexRel.MatchRelG3Guarantee.admitted_output
#check RegexRel.MatchRelG3Guarantee.source_decides
#check RegexRel.MatchRelG3RawNfa.api_exact_completion

-- Match 2.0, one interval lookup and its closure
#check RegexRel.SourceMatch.lookup_body_identity
#check RegexRel.SourceMatch.lookup_steps_preserve_state
#check RegexRel.SourceMatch.decoded_body_refines_lowering
#check RegexRel.SourceMatch.partition_point_slice_contract
#check RegexRel.SourceMatch.contains_body_iff
#check RegexRel.SourceMatch.contains_source_iff
#check RegexRel.SourceMatch.contains_binary_witness
#check RegexRel.SourceMatch.Controls.reject_binding_edit
#check RegexRel.SourceMatch.Renderer.missing_edge_rejected
#check RegexRel.SourceMatch.Execution.branch_path

-- Match 2.0, precompiled NFA source and translation
#check RegexRel.SourceMatch.NfaPin.mir_identity
#check RegexRel.SourceMatch.NfaPin.decode_link
#check RegexRel.SourceMatch.NfaPin.reject_stale
#check RegexRel.SourceMatch.graph_input_representation
#check RegexRel.SourceMatch.Epsilon.closure_checked
#check RegexRel.SourceMatch.Edges.step_trace
#check RegexRel.SourceMatch.nfa_step_source_exact
#check RegexRel.SourceMatch.matches_source_trace
#check RegexRel.SourceMatch.seen_clock_invariants
#check RegexRel.SourceMatch.Seen.growth_safe
#check RegexRel.SourceMatch.NfaPin.timed_body_exact
#check RegexRel.SourceMatch.NfaProfile.exact_stop
#check RegexRel.SourceMatch.timed_nfa_source_iff
#check RegexRel.SourceMatch.timed_nfa_concrete
#check RegexRel.SourceMatch.timed_nfa_services
#check RegexRel.SourceMatch.timed_nfa_extension
#check RegexRel.SourceMatch.ServiceExample.source_timeout

#check RegexRel.SourceMatch.PublicPin.load_iff
#check RegexRel.SourceMatch.PublicPin.Calls.closed
#check RegexRel.SourceMatch.PublicPin.Calls.certificate
#check RegexRel.SourceMatch.PublicPin.Calls.resolved
#check RegexRel.SourceMatch.Public.Entry.bound
#check RegexRel.SourceMatch.Public.Entry.all_blocks
#check RegexRel.SourceMatch.Parse.linked
#check RegexRel.SourceMatch.Parse.entry_classification
#check RegexRel.SourceMatch.parse_source_classification
#check RegexRel.SourceMatch.Build.input_peak
#check RegexRel.SourceMatch.from_expr_source_graph
#check RegexRel.SourceMatch.Config.startup_iff
#check RegexRel.SourceMatch.effective_request_refines
#check RegexRel.SourceMatch.Config.forward_iff
#check RegexRel.SourceMatch.Config.forward_metadata
#check RegexRel.SourceMatch.Config.forward_analyzer
#check RegexRel.SourceMatch.Report.source_base
#check RegexRel.SourceMatch.Report.source_clock_trace
#check RegexRel.SourceMatch.source_report_validation
#check RegexRel.SourceMatch.Public.input_domain
#check RegexRel.SourceMatch.Public.ideal_answer
#check RegexRel.SourceMatch.Public.wrapper
#check RegexRel.SourceMatch.analyze_match_source_complete
#check RegexRel.SourceMatch.analyze_match_source_iff
#check RegexRel.SourceMatch.forward_automata_source_complete
#check RegexRel.SourceMatch.forward_automata_source_iff
#check RegexRel.SourceMatch.Public.Detail.extension
#check RegexRel.SourceMatch.Public.Detail.replay
#check RegexRel.SourceMatch.Public.sufficient
#check RegexRel.SourceMatch.Public.Examples.raw_examples
#check RegexRel.SourceMatch.Public.Examples.early_examples
#check RegexRel.SourceMatch.Public.Examples.r01
#check RegexRel.SourceMatch.BuiltinPin.public_bound
#check RegexRel.SourceMatch.BuiltinPin.Calls.resolved
#check RegexRel.SourceMatch.BuiltinPin.Coverage.covered
#check RegexRel.SourceMatch.BuiltinPin.Dispatch.configured
#check RegexRel.SourceMatch.BuiltinPin.Metadata.configured
#check RegexRel.SourceMatch.residual_store_simulation
#check RegexRel.SourceMatch.Residual.Certificate.write_peak
#check RegexRel.SourceMatch.brzozowski_source_complete
#check RegexRel.SourceMatch.Brzo.run_stable
#check RegexRel.SourceMatch.antimirov_source_complete
#check RegexRel.SourceMatch.antimirov_oriented_complete
#check RegexRel.SourceMatch.Anti.admitted_complete
#check RegexRel.SourceMatch.Anti.run_stable
#check RegexRel.SourceMatch.oriented_dispatch_preserves_input
#check RegexRel.SourceMatch.Orient.worker_result
#check RegexRel.SourceMatch.Orient.analysis_alias
#check RegexRel.SourceMatch.Builtin.inner_configured
#check RegexRel.SourceMatch.Builtin.representative_alias
#check RegexRel.SourceMatch.Builtin.analysis_coverage
#check RegexRel.SourceMatch.Builtin.Detail.realization
#check RegexRel.SourceMatch.Builtin.Detail.same_wire
#check RegexRel.SourceMatch.Builtin.checked_trace
#check RegexRel.SourceMatch.Builtin.failure
#check RegexRel.SourceMatch.builtin_analysis_source_complete
#check RegexRel.SourceMatch.builtin_analysis_source_qualified
#check RegexRel.SourceMatch.builtin_analysis_source_iff
#check RegexRel.SourceMatch.builtin_analysis_sufficient
#check RegexRel.SourceMatch.builtin_definitive_agreement
#check RegexRel.SourceMatch.builtin_analysis_routes
#check RegexRel.SourceMatch.Builtin.Examples.all_decide
#check RegexRel.SourceMatch.ProcessPin.builtin_bound
#check RegexRel.SourceMatch.ProcessPin.Calls.resolved
#check RegexRel.SourceMatch.ProcessPin.Coverage.covered
#check RegexRel.SourceMatch.Argv.pinned_entry
#check RegexRel.SourceMatch.Argv.Syntax.ordinary
#check RegexRel.SourceMatch.Argv.Syntax.all_selections
#check RegexRel.SourceMatch.Argv.read_failure
#check RegexRel.SourceMatch.Argv.rendering_failure
#check RegexRel.SourceMatch.TextOut.Machine.decoded_source
#check RegexRel.SourceMatch.TextOut.reply_print
#check RegexRel.SourceMatch.TextOut.declined_print
#check RegexRel.SourceMatch.TextOut.marker_collision
#check RegexRel.SourceMatch.JsonOut.SchemaPin.inventory
#check RegexRel.SourceMatch.JsonOut.render_exact
#check RegexRel.SourceMatch.JsonOut.pinned
#check RegexRel.SourceMatch.JsonOut.rejected_widths
#check RegexRel.SourceMatch.Emit.run_executable
#check RegexRel.SourceMatch.Emit.process_bytes
#check RegexRel.SourceMatch.Emit.nonzero_iff
#check RegexRel.SourceMatch.Emit.pinned_abort
#check RegexRel.SourceMatch.Emit.pinned_returned
#check RegexRel.SourceMatch.Emit.distinct_sites
#check RegexRel.SourceMatch.Publish.first_wire
#check RegexRel.SourceMatch.Publish.r01_text
#check RegexRel.SourceMatch.Publish.r01_pretty_json
#check RegexRel.SourceMatch.Publish.replay_exact
#check RegexRel.SourceMatch.Publish.reference
#check RegexRel.SourceMatch.Publish.startup_error
#check RegexRel.SourceMatch.Publish.malformed
#check RegexRel.SourceMatch.Publish.unsupported
#check RegexRel.SourceMatch.Publish.written
#check RegexRel.SourceMatch.Publish.interrupted
#check RegexRel.SourceMatch.Publish.Published.order
#check RegexRel.SourceMatch.Publish.Published.writes
#check RegexRel.SourceMatch.match_process_source_complete
#check RegexRel.SourceMatch.match_process_source_qualified
#check RegexRel.SourceMatch.match_process_source_iff
#check RegexRel.SourceMatch.match_source_decides
#check RegexRel.SourceMatch.Publish.from_tokens
#check RegexRel.SourceMatch.Publish.input_decides
#check RegexRel.SourceMatch.Publish.coverage
#check RegexRel.SourceMatch.Publish.representative_trace
#check RegexRel.SourceMatch.match_process_routes
#check RegexRel.SourceMatch.Publish.all_publish
#check RegexRel.SourceMatch.JsonOut.qualified
#check RegexRel.SourceMatch.NfaReserve.platform
#check RegexRel.SourceMatch.NfaReserve.source
#check RegexRel.SourceMatch.NfaReserve.instance_bytes
#check RegexRel.SourceMatch.SmallNfa.qualified
#check RegexRel.SourceMatch.SmallNfa.process_bound
#check RegexRel.SourceMatch.SmallNfa.example_fragment

-- SourceMatch.Trust
#check RegexRel.SourceMatch.Trust.Step.deterministic
#check RegexRel.SourceMatch.Trust.Execution.call_closed
#check RegexRel.SourceMatch.Trust.Execution.substitute
#check RegexRel.SourceMatch.Trust.checked_canonical_validator_refines_mir
#check RegexRel.SourceMatch.Trust.certified_report_pipeline
#check RegexRel.SourceMatch.Trust.certified_worker_counter
#check RegexRel.SourceMatch.Trust.certified_worker_report
#check RegexRel.SourceMatch.Trust.certified_refresh_total
#check RegexRel.SourceMatch.Trust.certified_worker_attempt
#check RegexRel.SourceMatch.Trust.certify_canonical_report_rejects_pin
#check RegexRel.SourceMatch.Trust.checked_public_match_report_refines

-- SourceMatch.Resource
#check RegexRel.SourceMatch.Resource.forward_match_reserve_sound
#check RegexRel.SourceMatch.Resource.ForwardControls.nested_build
#check RegexRel.SourceMatch.Resource.forward_match_reserve_with_phases
#check RegexRel.SourceMatch.Resource.forward_match_reserve_pretty_json
#check RegexRel.SourceMatch.Resource.builtin_match_reserve_sound
#check RegexRel.SourceMatch.Resource.builtin_match_publication_reserve_sound
#check RegexRel.SourceMatch.Resource.thresholds_fit
#check RegexRel.SourceMatch.Resource.literal_publications

-- RelationModel
#check RegexRel.RelationModel.reference_verdict_agreement
#check RegexRel.RelationModel.product_stateCap
#check RegexRel.RelationModel.representative_partition
#check RegexRel.RelationModel.ideal_complete
#check RegexRel.RelationModel.run_definitive_iff_fit
#check RegexRel.RelationModel.fit_iff_requirements
#check RegexRel.RelationModel.revisit_at_capacity
#check RegexRel.RelationModel.exhaustion_without_poll
#check RegexRel.RelationModel.deadline_stop_exact_observation
#check RegexRel.RelationModel.release_complete
#check RegexRel.RelationModel.finite_release
#check RegexRel.RelationModel.Admission.decide_from_text
#check RegexRel.RelationModel.canonical_witness_correct
#check RegexRel.RelationModel.Complete.word_iff
#check RegexRel.RelationModel.certificate_iff
#check RegexRel.RelationModel.fitted_equal

-- SourceRelation
#check RegexRel.SourceRelation.Pin.admitted_block
#check RegexRel.SourceRelation.gate_exact
#check RegexRel.SourceRelation.binary_graphs
#check RegexRel.SourceRelation.Search.run_exact
#check RegexRel.SourceRelation.Search.source_reconstruct_exact
#check RegexRel.SourceRelation.Validation.pinned_binary_validator_replay
#check RegexRel.SourceRelation.Validation.pinned_empty_validator_replay
#check RegexRel.SourceRelation.analyzeBinary_evaluate
#check RegexRel.SourceRelation.analyzeEmpty_evaluate
#check RegexRel.SourceRelation.canonical_binary_analysis_iff
#check RegexRel.SourceRelation.canonical_empty_analysis_iff
#check RegexRel.SourceRelation.SourceBridge.wrapper_selected_equiv
#check RegexRel.SourceRelation.SourceBridgeSearch.run_exact
#check RegexRel.SourceRelation.SourceBridgeSelector.pinned_selector
#check RegexRel.SourceRelation.Dispatch.pinned_dispatch
#check RegexRel.SourceRelation.Startup.start_exact
#check RegexRel.SourceRelation.Rendering.refreshed
#check RegexRel.SourceRelation.Publication.publishes
#check RegexRel.SourceRelation.Publication.short
#check RegexRel.SourceRelation.Publication.aborted
#check RegexRel.SourceRelation.Diagnostics.process_iff
#check RegexRel.SourceRelation.Diagnostics.delivered
#check RegexRel.SourceRelation.Canonical.published
#check RegexRel.SourceRelation.Canonical.trace_agreement
#check RegexRel.SourceRelation.Canonical.relation_process_complete
#check RegexRel.SourceRelation.Command.configuration_error
#check RegexRel.SourceRelation.Command.first_failure
#check RegexRel.SourceRelation.Command.canonical_process_complete
#check RegexRel.SourceRelation.Command.canonical_process_iff
#check RegexRel.SourceRelation.Command.planned_process
#check RegexRel.SourceRelation.Command.short_write
#check RegexRel.SourceRelation.Command.aborted_write
#check RegexRel.SourceRelation.source_calls
#check RegexRel.SourceRelation.canonical_process_source_complete
#check RegexRel.SourceRelation.canonical_process_source_iff

-- Checked operations and reserve components
#check RegexRel.SourceMatch.Trust.checkProgram_calls
#check RegexRel.SourceMatch.Trust.checkProgram_payload
#check RegexRel.SourceMatch.Trust.reject_missing_call
#check RegexRel.SourceMatch.Trust.decode_matches_program
#check RegexRel.SourceMatch.Trust.certify_matches_iff
#check RegexRel.SourceMatch.Trust.reject_matches_blocks
#check RegexRel.SourceMatch.Trust.certified_table_substitution
#check RegexRel.SourceMatch.Resource.parser_exact_syntax_bounds
#check RegexRel.SourceMatch.Resource.retained_ast_from_prepare
#check RegexRel.SourceMatch.Resource.build_calls_le
#check RegexRel.SourceMatch.Resource.graphSpace
#check RegexRel.SourceMatch.Resource.graph_layout
#check RegexRel.SourceMatch.Resource.plan_depth
#check RegexRel.SourceMatch.Resource.forward_json_publication
#check RegexRel.SourceMatch.Resource.subject_traverses
#check RegexRel.SourceMatch.Resource.collision_contract
#check RegexRel.SourceMatch.Resource.derivative_row_certificate
#check RegexRel.SourceMatch.Resource.partial_row_certificate
#check RegexRel.SourceMatch.Resource.derivative_key_bound
#check RegexRel.SourceMatch.Resource.partial_normalization_rows
#check RegexRel.SourceMatch.Resource.routed_partial_rows
#check RegexRel.SourceMatch.Resource.reversal_request
#check RegexRel.SourceMatch.Resource.validator_bytes
#check RegexRel.SourceMatch.Resource.oriented_nfa_envelope

-- First-party validator method execution
#check RegexRel.SourceMatch.Trust.certified_start_eq
#check RegexRel.SourceMatch.Trust.checked_advance_eq
#check RegexRel.SourceMatch.Trust.Accepting.method_agrees
#check RegexRel.SourceMatch.Trust.CheckedMethods.agrees
#check RegexRel.SourceMatch.Trust.checked_method_report_refines

-- Product interpreter, artifact-linked validation and delivered command
#check RegexRel.SourceRelation.PinnedSearch.run_exact
#check RegexRel.SourceRelation.PinnedSearch.run_prepared_exact
#check RegexRel.SourceRelation.PinnedValidation.validate_prepared_exact
#check RegexRel.SourceRelation.PinnedValidation.invalid_witness_exact
#check RegexRel.SourceRelation.PinnedProcess.finish_exact
#check RegexRel.SourceRelation.PinnedProcess.invoke_entry
#check RegexRel.SourceRelation.PinnedProcess.planned_pinned_process
#check RegexRel.SourceRelation.PinnedValidation.found_validation
#check RegexRel.SourceMatch.Trust.checked_start_subset
#check RegexRel.SourceMatch.Trust.checked_advance_semantic
#check RegexRel.SourceMatch.Trust.Accepting.checked_unsorted_panics

-- Decoded workers and prepared-graph simulation
#check RegexRel.SourceRelation.Checked.Inventory.checked_body
#check RegexRel.SourceRelation.Checked.Reconstruct.reconstruct_admitted
#check RegexRel.SourceRelation.Checked.Unary.head_exact
#check RegexRel.SourceRelation.Checked.Product.head_exact
#check RegexRel.SourceRelation.Checked.Product.head_found_relation
#check RegexRel.SourceRelation.Checked.Expansion.expandAt_exact
#check RegexRel.SourceRelation.Checked.Expansion.expandAt_bounded_exact
#check RegexRel.SourceRelation.Checked.Expansion.refused_extra_slot
#check RegexRel.SourceRelation.Checked.Expansion.expand_duplicate_at_full_cap
#check RegexRel.SourceRelation.Checked.Expansion.expand_late_precedes_insert
#check RegexRel.SourceRelation.Checked.loop_simulation
#check RegexRel.SourceRelation.Checked.decode_iff
#check RegexRel.SourceRelation.Checked.single_search_refines
#check RegexRel.SourceRelation.Checked.product_search_refines
#check RegexRel.SourceRelation.Checked.worker_refines
#check RegexRel.SourceRelation.Checked.Worker.terminates
#check RegexRel.SourceRelation.Checked.Worker.fit_exact
#check RegexRel.SourceRelation.Checked.Worker.found_minimum
#check RegexRel.SourceRelation.Checked.Worker.exhausted_empty
#check RegexRel.SourceRelation.Checked.Worker.limit_pending
#check RegexRel.SourceRelation.Checked.Worker.first_clock_stop

-- Checked frontend, relation process, resources and independent evidence
#check RegexRel.SourceMatch.Trust.StorageFrames.checked_block_present
#check RegexRel.SourceMatch.Trust.StorageFrames.accepted_callback_targets
#check RegexRel.SourceMatch.Trust.StorageFrames.return_uses_continuation
#check RegexRel.SourceMatch.Trust.StorageFrames.stale_reference_rejected
#check RegexRel.SourceMatch.Trust.Parser.run_public_exact
#check RegexRel.SourceMatch.Trust.Parser.run_text_exact
#check RegexRel.SourceMatch.Trust.Compiler.build_from_contract
#check RegexRel.SourceMatch.Trust.Compiler.from_expr_contract
#check RegexRel.SourceMatch.Trust.Compiler.compile_pair_exact
#check RegexRel.SourceMatch.Trust.Preparation.single_exact
#check RegexRel.SourceMatch.Trust.Preparation.pair_exact
#check RegexRel.SourceMatch.Trust.Preparation.single_graph
#check RegexRel.SourceMatch.Trust.Preparation.pair_graphs
#check RegexRel.SourceMatch.Trust.Preparation.left_failure
#check RegexRel.SourceMatch.Trust.Preparation.right_failure
#check RegexRel.SourceMatch.Trust.Representatives.run_exact
#check RegexRel.SourceMatch.Trust.NfaServices.start_exact
#check RegexRel.SourceMatch.Trust.NfaServices.step_exact
#check RegexRel.SourceMatch.Trust.NfaServices.accept_exact
#check RegexRel.SourceMatch.Trust.NfaServices.outgoing_exact
#check RegexRel.SourceMatch.Trust.NfaServices.representatives_exact
#check RegexRel.SourceMatch.Trust.MatchPipeline.preserves_frontend_error
#check RegexRel.SourceMatch.Trust.MatchPipeline.checked_match_pipeline_refines
#check RegexRel.SourceRelation.Checked.canonical_analysis_complete
#check RegexRel.SourceRelation.Checked.pinned_analysis_complete
#check RegexRel.SourceRelation.Checked.empty_analysis_iff
#check RegexRel.SourceRelation.Checked.includes_analysis_iff
#check RegexRel.SourceRelation.Checked.overlap_analysis_iff
#check RegexRel.SourceRelation.Checked.equivalent_analysis_iff
#check RegexRel.SourceRelation.Checked.Process.from_capture_exact
#check RegexRel.SourceRelation.Checked.Process.planned
#check RegexRel.SourceRelation.Checked.Clock.deadline_iff_ticks
#check RegexRel.SourceRelation.Checked.Clock.phase_trace_agrees
#check RegexRel.SourceRelation.Checked.Clock.run_exact
#check RegexRel.SourceRelation.Checked.Clock.valid_clock
#check RegexRel.SourceRelation.Checked.Clock.rendering_refresh
#check RegexRel.SourceRelation.Checked.Clock.checked_refresh_total
#check RegexRel.SourceRelation.Checked.Observed.prepared_exact
#check RegexRel.SourceRelation.Checked.Observed.inspect_exact
#check RegexRel.SourceRelation.Checked.Observed.publish_exact
#check RegexRel.SourceRelation.Checked.Observed.process_complete
#check RegexRel.SourceRelation.Resource.counter_check_sound
#check RegexRel.SourceRelation.Resource.preflight_implies_room
#check RegexRel.SourceRelation.Resource.preflight_planned_bounds
#check RegexRel.SourceRelation.Resource.checked_worker_word_safe
#check RegexRel.SourceRelation.Resource.LiveStorage.store_payload_bound
#check RegexRel.SourceRelation.Resource.LiveStorage.refusal_key_accounting
#check RegexRel.SourceRelation.Resource.LiveStorage.expansion_payload_sound
#check RegexRel.SourceRelation.Resource.LiveStorage.witness_payload_sound
#check RegexRel.SourceRelation.Resource.LiveStorage.live_payload_sound
#check RegexRel.RelationEvidence.Schema.GraphBinding.ofQuery_injective
#check RegexRel.RelationEvidence.Schema.unwrap_exact
#check RegexRel.RelationEvidence.Schema.unwrap_wrap
#check RegexRel.RelationEvidence.check_sound
#check RegexRel.RelationEvidence.emit_complete
#check RegexRel.RelationEvidence.accepted_iff
#check RegexRel.RelationEvidence.reject_changed_trace
#check RegexRel.RelationEvidence.worker_agreement
#check RegexRel.RelationEvidence.worker_emits
#check RegexRel.RelationEvidence.decisive_iff
#check RegexRel.RelationEvidence.found_least
#check RegexRel.RelationEvidence.closed_negative
#check RegexRel.RelationEvidence.first_deadline
#check RegexRel.RelationEvidence.first_refusal
#check RegexRel.RelationEvidence.bound_exact
#check RegexRel.RelationEvidence.original_text
#check RegexRel.RelationEvidence.process_agrees
#check RegexRel.RelationEvidence.timed_sound
#check RegexRel.RelationEvidence.timed_iff_inspected
#check RegexRel.RelationEvidence.delivery_agrees
#check RegexRel.RelationEvidence.Wire.check_bytes_iff
#check RegexRel.RelationEvidence.Wire.unique_bytes
#check RegexRel.RelationEvidence.Wire.file_exact
#check RegexRel.RelationEvidence.Wire.file_refines
#check RegexRel.RelationEvidence.Wire.file_complete
#check RegexRel.RelationEvidence.Wire.file_iff_observed
#check RegexRel.RelationEvidence.certified_process

-- Ordinary option order and pre-configuration semantics
#check RegexRel.SourceRelation.Checked.Flags.normalization_sound
#check RegexRel.SourceRelation.Checked.Flags.recognize_reordered
#check RegexRel.SourceRelation.Checked.Flags.parsed_exact
#check RegexRel.SourceRelation.Checked.Flags.invoke_reordered
#check RegexRel.SourceRelation.Checked.Flags.to_entry

-- Recursive concatenation and substitution at the text boundary
#check RegexRel.SourceMatch.Trust.Concatenation.step_exact
#check RegexRel.SourceMatch.Trust.Concatenation.layer_exact
#check RegexRel.SourceMatch.Trust.Concatenation.substitute
#check RegexRel.SourceMatch.Trust.Concatenation.original_text

-- ZIP 22. Recursive frontend, direct analysis and original-input evidence.
#check RegexRel.SourceMatch.Trust.Ownership.checked_insertion
#check RegexRel.SourceMatch.Trust.Ownership.registers_cleared
#check RegexRel.SourceMatch.Trust.Ownership.transfer_to_node
#check RegexRel.SourceMatch.Trust.Ownership.increment_exact
#check RegexRel.SourceMatch.Trust.Ownership.increment_rejects
#check RegexRel.SourceMatch.Trust.Ownership.attempt_exact
#check RegexRel.SourceMatch.Trust.Ownership.loop_exact
#check RegexRel.SourceMatch.Trust.Ownership.unary_refines
#check RegexRel.SourceMatch.Trust.Repetition.decode_iff
#check RegexRel.SourceMatch.Trust.Repetition.first_overflow
#check RegexRel.SourceMatch.Trust.Repetition.braces_exact
#check RegexRel.SourceMatch.Trust.Repetition.suffix_edge_exact
#check RegexRel.SourceMatch.Trust.Repetition.run_exact
#check RegexRel.SourceMatch.Trust.Repetition.after_atom_exact
#check RegexRel.SourceMatch.Trust.ClassLoop.decoded_bodies
#check RegexRel.SourceMatch.Trust.ClassLoop.token_exact
#check RegexRel.SourceMatch.Trust.ClassLoop.look_exact
#check RegexRel.SourceMatch.Trust.ClassLoop.combine_exact
#check RegexRel.SourceMatch.Trust.ClassLoop.walk_exact
#check RegexRel.SourceMatch.Trust.ClassLoop.run_exact
#check RegexRel.SourceMatch.Trust.Atom.Escape.dispatch_exact
#check RegexRel.SourceMatch.Trust.Atom.Escape.literal_exact
#check RegexRel.SourceMatch.Trust.Atom.Escape.read_exact
#check RegexRel.SourceMatch.Trust.Atom.Escape.ranges_exact
#check RegexRel.SourceMatch.Trust.Atom.Escape.native_exact
#check RegexRel.SourceMatch.Trust.Atom.Escape.node_exact
#check RegexRel.SourceMatch.Trust.Atom.group_exact
#check RegexRel.SourceMatch.Trust.Atom.child_failure
#check RegexRel.SourceMatch.Trust.Atom.dispatch_exact
#check RegexRel.SourceMatch.Trust.Atom.missing_at_end
#check RegexRel.SourceMatch.Trust.Atom.run_exact
#check RegexRel.SourceMatch.Trust.Closure.decode_exact
#check RegexRel.SourceMatch.Trust.Closure.execute_exact
#check RegexRel.SourceMatch.Trust.Closure.run_exact
#check RegexRel.SourceMatch.Trust.Closure.reach_and_cost
#check RegexRel.SourceMatch.Trust.Closure.start_exact
#check RegexRel.SourceMatch.Trust.Closure.step_exact
#check RegexRel.SourceMatch.Trust.Closure.exact_cost
#check RegexRel.SourceMatch.Trust.Closure.graph_bound
#check RegexRel.SourceMatch.Trust.MatchExecution.release_iff
#check RegexRel.SourceMatch.Trust.MatchExecution.execute_exact
#check RegexRel.SourceMatch.Trust.MatchExecution.analyze_cached_eq
#check RegexRel.SourceMatch.Trust.MatchExecution.worker_total
#check RegexRel.SourceMatch.Trust.MatchExecution.validate_backend
#check RegexRel.SourceMatch.Trust.MatchExecution.reject_inverted_claim
#check RegexRel.SourceMatch.Trust.MatchExecution.validate_exact
#check RegexRel.SourceMatch.Trust.MatchExecution.prepared_agreement
#check RegexRel.SourceMatch.Trust.MatchExecution.checked_analysis_refines
#check RegexRel.SourceMatch.Trust.ArenaPlan.schedule
#check RegexRel.SourceMatch.Trust.ArenaPlan.stale_rejected
#check RegexRel.SourceMatch.Trust.ArenaPlan.replay_stamped
#check RegexRel.SourceMatch.Trust.ArenaPlan.compiler_replay
#check RegexRel.SourceMatch.Trust.ArenaPlan.reserve_minimal
#check RegexRel.SourceMatch.Trust.ArenaPlan.cheaper_than_two_peaks
#check RegexRel.SourceMatch.Trust.ArenaPlan.pair_success_iff
#check RegexRel.SourceMatch.Trust.ArenaPlan.pair_checked
#check RegexRel.SourceMatch.Trust.RecursiveParser.Anchors.visit_exact
#check RegexRel.SourceMatch.Trust.RecursiveParser.Anchors.validate_exact
#check RegexRel.SourceMatch.Trust.RecursiveParser.Anchors.run_exact
#check RegexRel.SourceMatch.Trust.RecursiveParser.all_depths
#check RegexRel.SourceMatch.Trust.RecursiveParser.recurse_exact
#check RegexRel.SourceMatch.Trust.RecursiveParser.substitute
#check RegexRel.SourceMatch.Trust.RecursiveParser.original_text
#check RegexRel.SourceMatch.Trust.RecursiveParser.parse_exact
#check RegexRel.SourceMatch.Trust.Frontend.left_stops
#check RegexRel.SourceMatch.Trust.Frontend.right_stops
#check RegexRel.SourceMatch.Trust.Frontend.read_iff
#check RegexRel.SourceMatch.Trust.Frontend.build_exact
#check RegexRel.SourceMatch.Trust.Frontend.checked_iff
#check RegexRel.SourceMatch.Trust.Frontend.planned_success
#check RegexRel.SourceMatch.Trust.Frontend.Match.methods_exact
#check RegexRel.SourceMatch.Trust.Frontend.Match.prepare_exact
#check RegexRel.SourceMatch.Trust.Frontend.Match.analyze_exact
#check RegexRel.SourceMatch.Trust.Frontend.Match.frontend_failure
#check RegexRel.SourceMatch.Trust.Frontend.Match.checked_analysis_refines
#check RegexRel.SourceRelation.Checked.SourceProcess.collect_sound
#check RegexRel.SourceRelation.Checked.SourceProcess.collect_complete
#check RegexRel.SourceRelation.Checked.SourceProcess.recover_sound
#check RegexRel.SourceRelation.Checked.SourceProcess.recover_complete
#check RegexRel.SourceRelation.Checked.SourceProcess.inspected
#check RegexRel.SourceRelation.Checked.SourceProcess.inspect_complete
#check RegexRel.SourceRelation.Checked.SourceProcess.unique_file
#check RegexRel.SourceRelation.Checked.SourceProcess.inspect_sound
#check RegexRel.SourceRelation.Checked.SourceProcess.workers_agree
#check RegexRel.SourceRelation.Checked.SourceProcess.frontend_error
#check RegexRel.SourceRelation.Checked.SourceProcess.from_text
#check RegexRel.SourceRelation.Checked.SourceProcess.success_iff
#check RegexRel.SourceRelation.Checked.SourceProcess.inspected_analysis

-- ZIP 23. Analysis payload, owned search and independent delivery checks.
#check RegexRel.SourceMatch.Trust.ClassEscape.candidate_invariant
#check RegexRel.SourceMatch.Trust.ClassEscape.admission_stable
#check RegexRel.SourceMatch.Trust.ClassEscape.move_set
#check RegexRel.SourceMatch.Trust.ClassEscape.retain_literal
#check RegexRel.SourceMatch.Trust.ClassEscape.ordinary_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.parse_escaped_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.value_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.inspect_span
#check RegexRel.SourceMatch.Trust.ClassEscape.range_left_before_right
#check RegexRel.SourceMatch.Trust.ClassEscape.incomplete_priority
#check RegexRel.SourceMatch.Trust.ClassEscape.lower_all
#check RegexRel.SourceMatch.Trust.ClassEscape.finish_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.class_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.all_depths
#check RegexRel.SourceMatch.Trust.ClassEscape.substitute
#check RegexRel.SourceMatch.Trust.ClassEscape.parse_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.read_exact
#check RegexRel.SourceMatch.Trust.ClassEscape.left_failure
#check RegexRel.SourceMatch.Trust.ClassEscape.right_failure
#check RegexRel.SourceMatch.Trust.Outgoing.decode_iff
#check RegexRel.SourceMatch.Trust.Outgoing.labels_exact
#check RegexRel.SourceMatch.Trust.Outgoing.ranges_iff
#check RegexRel.SourceMatch.Trust.Outgoing.sets_iff
#check RegexRel.SourceMatch.Trust.Outgoing.enumerate_exact
#check RegexRel.SourceMatch.Trust.Outgoing.letters_exact
#check RegexRel.SourceMatch.Trust.Outgoing.owned_exact
#check RegexRel.SourceMatch.Trust.Outgoing.history_independent
#check RegexRel.SourceMatch.Trust.Outgoing.ordered_cover
#check RegexRel.SourceMatch.Trust.Outgoing.observed_exact
#check RegexRel.SourceMatch.Trust.Outgoing.capacity
#check RegexRel.SourceMatch.Trust.Outgoing.payload_bound
#check RegexRel.SourceMatch.Trust.Outgoing.letters_defined
#check RegexRel.SourceMatch.Trust.Outgoing.reorder_ids
#check RegexRel.SourceRelation.Checked.ProductOwnership.decode_iff
#check RegexRel.SourceRelation.Checked.ProductOwnership.bodies
#check RegexRel.SourceRelation.Checked.ProductOwnership.cannot_reuse
#check RegexRel.SourceRelation.Checked.ProductOwnership.clone_preserves
#check RegexRel.SourceRelation.Checked.ProductOwnership.cannot_overwrite
#check RegexRel.SourceRelation.Checked.ProductOwnership.insert_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.round_duplicate
#check RegexRel.SourceRelation.Checked.ProductOwnership.round_fresh
#check RegexRel.SourceRelation.Checked.ProductOwnership.drop_requires_owner
#check RegexRel.SourceRelation.Checked.ProductOwnership.step_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.attempt_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.attempted_poll
#check RegexRel.SourceRelation.Checked.ProductOwnership.scan_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.executeWith_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.head_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.pop_ready
#check RegexRel.SourceRelation.Checked.ProductOwnership.scan_account
#check RegexRel.SourceRelation.Checked.ProductOwnership.loop_exact
#check RegexRel.SourceRelation.Checked.ProductOwnership.execute_exact
#check RegexRel.SourceRelation.Checked.WitnessReplay.validator_bodies
#check RegexRel.SourceRelation.Checked.WitnessReplay.replay_observed
#check RegexRel.SourceRelation.Checked.WitnessReplay.binary_observation
#check RegexRel.SourceRelation.Checked.WitnessReplay.validate_prepared_exact
#check RegexRel.SourceRelation.Checked.WitnessReplay.pinned_exact
#check RegexRel.SourceRelation.Checked.WitnessReplay.original_replay_iff
#check RegexRel.SourceRelation.Checked.WitnessReplay.materialize_iff
#check RegexRel.SourceRelation.Checked.WitnessReplay.found_materializes
#check RegexRel.SourceRelation.Checked.WitnessReplay.found_rebuild_exact
#check RegexRel.SourceRelation.Checked.WitnessReplay.validate_run_exact
#check RegexRel.SourceRelation.Checked.WitnessReplay.validate_run_projects
#check RegexRel.SourceRelation.Checked.FrontendStorage.Pushes.progress
#check RegexRel.SourceRelation.Checked.FrontendStorage.disciplined_root
#check RegexRel.SourceRelation.Checked.FrontendStorage.pending_buffer
#check RegexRel.SourceRelation.Checked.FrontendStorage.guard_iff
#check RegexRel.SourceRelation.Checked.FrontendStorage.inRange
#check RegexRel.SourceRelation.Checked.FrontendStorage.construct
#check RegexRel.SourceRelation.Checked.FrontendStorage.one_operand
#check RegexRel.SourceRelation.Checked.FrontendStorage.two_operands
#check RegexRel.SourceRelation.Checked.FrontendStorage.sound
#check RegexRel.SourceRelation.Checked.FrontendStorage.reserve_minimal
#check RegexRel.SourceRelation.Checked.FrontendStorage.minimize
#check RegexRel.SourceRelation.Checked.FrontendStorage.release_sound
#check RegexRel.SourceRelation.Checked.FrontendStorage.after_validation
#check RegexRel.SourceRelation.Checked.SearchStorage.tables_sharp
#check RegexRel.SourceRelation.Checked.SearchStorage.check_iff
#check RegexRel.SourceRelation.Checked.SearchStorage.check_least
#check RegexRel.SourceRelation.Checked.SearchStorage.widths
#check RegexRel.SourceRelation.Checked.SearchStorage.pending_balance
#check RegexRel.SourceRelation.Checked.SearchStorage.scan_bound
#check RegexRel.SourceRelation.Checked.SearchStorage.step_workspace
#check RegexRel.SourceRelation.Checked.SearchStorage.validation_replay
#check RegexRel.SourceRelation.Checked.SearchStorage.predecessor_depth
#check RegexRel.SourceRelation.Checked.SearchStorage.terminal_covered
#check RegexRel.SourceRelation.Checked.SearchStorage.worker_run
#check RegexRel.SourceRelation.Checked.SearchStorage.checked_run
#check RegexRel.SourceRelation.Checked.SearchStorage.improves_envelope
#check RegexRel.SourceRelation.Checked.SearchStorage.peak_mono
#check RegexRel.SourceRelation.Checked.Pipeline.workers_agree
#check RegexRel.SourceRelation.Checked.Pipeline.finish_exact
#check RegexRel.SourceRelation.Checked.Pipeline.guarded_exact
#check RegexRel.SourceRelation.Checked.Pipeline.analyze_exact
#check RegexRel.SourceRelation.Checked.Pipeline.from_text
#check RegexRel.SourceRelation.Checked.Pipeline.success_iff
#check RegexRel.SourceRelation.Checked.ResourcePlan.covers
#check RegexRel.SourceRelation.Checked.ResourcePlan.two_phases
#check RegexRel.SourceRelation.Checked.ResourcePlan.missing_overlap
#check RegexRel.SourceMatch.Resource.Deep.payload_reverse
#check RegexRel.SourceMatch.Resource.Deep.canonical_alt
#check RegexRel.SourceMatch.Resource.Deep.mk_alt
#check RegexRel.SourceMatch.Resource.Deep.mk_concat
#check RegexRel.SourceMatch.Resource.Deep.normalization
#check RegexRel.SourceMatch.Resource.Deep.checked_memo
#check RegexRel.SourceMatch.Resource.Deep.certificate_payload
#check RegexRel.SourceMatch.Resource.Deep.derivative_payload
#check RegexRel.SourceMatch.Resource.Deep.dead_cut
#check RegexRel.SourceMatch.Resource.Deep.Partial.records_le
#check RegexRel.SourceMatch.Resource.Deep.Partial.potential_exact
#check RegexRel.SourceMatch.Resource.Deep.Partial.term_bound
#check RegexRel.SourceMatch.Resource.Deep.Partial.form_bound
#check RegexRel.SourceMatch.Resource.Deep.Partial.partial_payload
#check RegexRel.SourceRelation.Checked.QualifiedProcess.allowed_iff
#check RegexRel.SourceRelation.Checked.QualifiedProcess.least
#check RegexRel.SourceRelation.Checked.QualifiedProcess.one_short
#check RegexRel.SourceRelation.Checked.QualifiedProcess.preflight_iff
#check RegexRel.SourceRelation.Checked.QualifiedProcess.budget_range
#check RegexRel.SourceRelation.Checked.QualifiedProcess.prepared
#check RegexRel.SourceRelation.Checked.QualifiedProcess.overlap
#check RegexRel.SourceRelation.Checked.QualifiedProcess.room
#check RegexRel.SourceRelation.Checked.QualifiedProcess.certify
#check RegexRel.SourceRelation.Checked.QualifiedProcess.settled
#check RegexRel.SourceRelation.Checked.QualifiedProcess.automatic_iff
#check RegexRel.SourceRelation.Checked.QualifiedProcess.automatic_run
#check RegexRel.SourceRelation.Checked.QualifiedProcess.below_budget
#check RegexRel.SourceRelation.Checked.QualifiedProcess.inspect_iff
#check RegexRel.SourceRelation.Checked.QualifiedProcess.refusal
#check RegexRel.SourceRelation.Checked.QualifiedProcess.inspected
#check RegexRel.SourceRelation.Checked.QualifiedProcess.unique_file
#check RegexRel.SourceRelation.Checked.QualifiedProcess.inspect_sound
#check RegexRel.SourceRelation.Checked.QualifiedProcess.report_bound
#check RegexRel.SourceRelation.Checked.QualifiedProcess.output_iff
#check RegexRel.SourceRelation.Checked.QualifiedProcess.live_payload_sound

-- ZIP 24. Check original argv, clock origins, publication and service outcomes.
#check RegexRel.SourceMatch.Resource.ResidentScratch.certificate_shaped
#check RegexRel.SourceMatch.Resource.ResidentScratch.derivation_width
#check RegexRel.SourceMatch.Resource.ResidentScratch.stack_size
#check RegexRel.SourceMatch.Resource.ResidentScratch.cut_covered
#check RegexRel.SourceMatch.Resource.ResidentScratch.derivative_live
#check RegexRel.SourceMatch.Resource.ResidentScratch.partial_live
#check RegexRel.SourceMatch.Resource.ResidentScratch.routed_derivative_peak
#check RegexRel.SourceMatch.Resource.ResidentScratch.routed_partial_peak
#check RegexRel.SourceMatch.Resource.ResidentScratch.routed_live
#check RegexRel.SourceMatch.Resource.ResidentScratch.derivative_resolve
#check RegexRel.SourceMatch.Resource.ResidentScratch.partial_resolve
#check RegexRel.SourceRelation.Checked.FrameLimit.patched_frames
#check RegexRel.SourceRelation.Checked.FrameLimit.sound
#check RegexRel.SourceRelation.Checked.FrameLimit.certified
#check RegexRel.SourceRelation.Checked.FrameLimit.observed
#check RegexRel.SourceRelation.Checked.FrameLimit.workLimit_iff
#check RegexRel.SourceRelation.Checked.FrameLimit.work_short
#check RegexRel.SourceRelation.Checked.FrameLimit.edits_execute
#check RegexRel.SourceRelation.Checked.FrameLimit.last_result
#check RegexRel.SourceRelation.Checked.FrameLimit.edit_bounds
#check RegexRel.SourceRelation.Checked.FrameLimit.publication_bound
#check RegexRel.SourceRelation.Checked.FrameLimit.editPeak_iff
#check RegexRel.SourceRelation.Checked.FrameLimit.observed_peak
#check RegexRel.SourceRelation.Checked.Entry.bound_iff
#check RegexRel.SourceRelation.Checked.Entry.resolve_exact
#check RegexRel.SourceRelation.Checked.Entry.derive_iff
#check RegexRel.SourceRelation.Checked.Entry.derive_clap
#check RegexRel.SourceRelation.Checked.Entry.check_iff
#check RegexRel.SourceRelation.Checked.Entry.sound
#check RegexRel.SourceRelation.Checked.Entry.complete
#check RegexRel.SourceRelation.Checked.Entry.route
#check RegexRel.SourceRelation.Checked.Entry.context_check
#check RegexRel.SourceRelation.Checked.Entry.original_startup
#check RegexRel.SourceRelation.Checked.Entry.derive_reordered
#check RegexRel.SourceRelation.Checked.Entry.check_exact
#check RegexRel.SourceRelation.Checked.Entry.incompatible
#check RegexRel.SourceRelation.Checked.Entry.changed_policy
#check RegexRel.SourceRelation.Checked.Entry.startup_error
#check RegexRel.SourceRelation.Checked.ClockSites.decode_iff
#check RegexRel.SourceRelation.Checked.ClockSites.decodeEvents_trace
#check RegexRel.SourceRelation.Checked.ClockSites.changed_origin_rejected
#check RegexRel.SourceRelation.Checked.ClockSites.first_expiration
#check RegexRel.SourceRelation.Checked.ClockSites.stages_exact
#check RegexRel.SourceRelation.Checked.ClockSites.configure_exact
#check RegexRel.SourceRelation.Checked.ClockSites.total_le_wall
#check RegexRel.SourceRelation.Checked.ClockSites.replay_iff
#check RegexRel.SourceRelation.Checked.ClockSites.observed_trace
#check RegexRel.SourceRelation.Checked.ClockSites.observed_publication
#check RegexRel.SourceRelation.Checked.ClockSites.earlier_origin
#check RegexRel.SourceRelation.Checked.RenderSites.formats_checked
#check RegexRel.SourceRelation.Checked.RenderSites.source_sites
#check RegexRel.SourceRelation.Checked.RenderSites.text_call
#check RegexRel.SourceRelation.Checked.RenderSites.json_call
#check RegexRel.SourceRelation.Checked.RenderSites.checked_frame_exact
#check RegexRel.SourceRelation.Checked.RenderSites.detailed_frame
#check RegexRel.SourceRelation.Checked.RenderSites.compact_witness_bytes
#check RegexRel.SourceRelation.Checked.RenderSites.compact_witness_iff
#check RegexRel.SourceRelation.Checked.RenderSites.compact_no_witness
#check RegexRel.SourceRelation.Checked.RenderSites.json_witness_bytes
#check RegexRel.SourceRelation.Checked.RenderSites.compact_collision_bytes
#check RegexRel.SourceRelation.Checked.Delivery.exit_exact
#check RegexRel.SourceRelation.Checked.Delivery.script_exact
#check RegexRel.SourceRelation.Checked.Delivery.commit_iff
#check RegexRel.SourceRelation.Checked.Delivery.delivered_iff
#check RegexRel.SourceRelation.Checked.Delivery.stopped_before_policy
#check RegexRel.SourceRelation.Checked.Delivery.startup_error
#check RegexRel.SourceRelation.Checked.Delivery.header_abort
#check RegexRel.SourceRelation.Checked.Delivery.two_writes
#check RegexRel.SourceRelation.Checked.Delivery.invalid_committed
#check RegexRel.SourceRelation.Checked.Delivery.diagnostic_exact
#check RegexRel.SourceRelation.Checked.Delivery.early_sound
#check RegexRel.SourceRelation.Checked.Delivery.dispatch_iff
#check RegexRel.SourceRelation.Checked.Delivery.launch_file
#check RegexRel.SourceRelation.Checked.Delivery.launch_ordinary
#check RegexRel.SourceRelation.Checked.Delivery.launch_output
#check RegexRel.SourceRelation.Checked.BudgetedOutput.choose_iff
#check RegexRel.SourceRelation.Checked.BudgetedOutput.minimal_slots
#check RegexRel.SourceRelation.Checked.BudgetedOutput.allowance
#check RegexRel.SourceRelation.Checked.BudgetedOutput.read_iff
#check RegexRel.SourceRelation.Checked.BudgetedOutput.wire_iff
#check RegexRel.SourceRelation.Checked.BudgetedOutput.extract
#check RegexRel.SourceRelation.Checked.BudgetedOutput.complete
#check RegexRel.SourceRelation.Checked.BudgetedOutput.read_exact
#check RegexRel.SourceRelation.Checked.BudgetedOutput.budget_refusal
#check RegexRel.SourceRelation.Checked.BudgetedOutput.certify_run
#check RegexRel.SourceRelation.Checked.BudgetedOutput.covers
#check RegexRel.SourceRelation.Checked.BudgetedOutput.inspect_output
#check RegexRel.SourceRelation.Checked.CommandTrace.observe_exact
#check RegexRel.SourceRelation.Checked.CommandTrace.issue_exact
#check RegexRel.SourceRelation.Checked.CommandTrace.produce_iff
#check RegexRel.SourceRelation.Checked.CommandTrace.producer_consumer
#check RegexRel.SourceRelation.Checked.CommandTrace.unique
#check RegexRel.SourceRelation.Checked.CommandTrace.delivered_iff
#check RegexRel.SourceRelation.Checked.CommandTrace.clock_exact
#check RegexRel.SourceRelation.Checked.CommandTrace.raw_unique
#check RegexRel.SourceRelation.Checked.CommandTrace.publication_bound
#check RegexRel.SourceRelation.Checked.CommandTrace.recorded
#check RegexRel.SourceRelation.Checked.CommandTrace.Guard.preserved
#check RegexRel.SourceRelation.Checked.CommandTrace.Guard.compact
#check RegexRel.SourceRelation.Checked.CommandTrace.Guard.unchanged_iff
#check RegexRel.SourceRelation.Checked.SourceDelivery.session_sound
#check RegexRel.SourceRelation.Checked.SourceDelivery.entry
#check RegexRel.SourceRelation.Checked.SourceDelivery.producer_consumer
#check RegexRel.SourceRelation.Checked.SourceDelivery.unique
#check RegexRel.SourceRelation.Checked.SourceDelivery.delivered_iff
#check RegexRel.SourceRelation.Checked.SourceDelivery.execution
#check RegexRel.SourceRelation.Checked.SourceDelivery.canonical_process_complete
#check RegexRel.SourceRelation.Checked.SourceDelivery.formats
#check RegexRel.SourceRelation.Checked.SourceDelivery.output_channels

-- ZIP 25. Independent wire, FIFO, stop, clock and delivered process evidence.
#check RegexRel.RelationEvidence.WireBoundary.header_prefix
#check RegexRel.RelationEvidence.WireBoundary.row_prefix
#check RegexRel.RelationEvidence.WireBoundary.encode_inj
#check RegexRel.RelationEvidence.WireBoundary.encoded_iff
#check RegexRel.RelationEvidence.WireBoundary.bindings
#check RegexRel.RelationEvidence.WireBoundary.accepted_cost
#check RegexRel.RelationEvidence.WireBoundary.bounded_eq
#check RegexRel.RelationEvidence.WireBoundary.bounded_steps
#check RegexRel.RelationEvidence.WireBoundary.raw_schema_iff
#check RegexRel.RelationEvidence.WireBoundary.minimum_size
#check RegexRel.RelationEvidence.WireBoundary.bounded_iff_emitted
#check RegexRel.RelationEvidence.WireBoundary.rejects_rebound
#check RegexRel.RelationEvidence.Decisions.Session.exact
#check RegexRel.RelationEvidence.Decisions.Session.undecided
#check RegexRel.RelationEvidence.Decisions.checked_verdict
#check RegexRel.RelationEvidence.Decisions.Session.last_head
#check RegexRel.RelationEvidence.Decisions.reject_later
#check RegexRel.RelationEvidence.Decisions.reject_direction
#check RegexRel.RelationEvidence.Decisions.meaning_unique
#check RegexRel.RelationEvidence.Decisions.epsilon_iff
#check RegexRel.RelationEvidence.Decisions.empty_iff
#check RegexRel.RelationEvidence.Decisions.includes_iff
#check RegexRel.RelationEvidence.Decisions.overlap_iff
#check RegexRel.RelationEvidence.Decisions.equivalent_iff
#check RegexRel.RelationEvidence.Decisions.Session.cuts
#check RegexRel.RelationEvidence.Decisions.Session.found_coverage
#check RegexRel.RelationEvidence.Decisions.Session.exhausted_coverage
#check RegexRel.RelationEvidence.Decisions.bytes_iff
#check RegexRel.RelationEvidence.PrefixIntegrity.prefix_safe
#check RegexRel.RelationEvidence.PrefixIntegrity.at_cut
#check RegexRel.RelationEvidence.PrefixIntegrity.row_ordinal
#check RegexRel.RelationEvidence.PrefixIntegrity.unique_rows
#check RegexRel.RelationEvidence.PrefixIntegrity.ordered_scan
#check RegexRel.RelationEvidence.PrefixIntegrity.earlier_successors
#check RegexRel.RelationEvidence.PrefixIntegrity.all_forests
#check RegexRel.RelationEvidence.PrefixIntegrity.reachable_node
#check RegexRel.RelationEvidence.PrefixIntegrity.parent_edge
#check RegexRel.RelationEvidence.PrefixIntegrity.cut_unique
#check RegexRel.RelationEvidence.PrefixIntegrity.no_skip
#check RegexRel.RelationEvidence.PrefixIntegrity.no_splice
#check RegexRel.RelationEvidence.PrefixIntegrity.no_later
#check RegexRel.RelationEvidence.PrefixIntegrity.no_passed_acceptance
#check RegexRel.RelationEvidence.PrefixIntegrity.first_stop
#check RegexRel.RelationEvidence.StopEvidence.file_final
#check RegexRel.RelationEvidence.StopEvidence.duplicate
#check RegexRel.RelationEvidence.StopEvidence.equality_edge
#check RegexRel.RelationEvidence.StopEvidence.equality_head
#check RegexRel.RelationEvidence.StopEvidence.file_first_late
#check RegexRel.RelationEvidence.StopEvidence.file_capacity
#check RegexRel.RelationEvidence.StopEvidence.file_exhaustion
#check RegexRel.RelationEvidence.StopEvidence.file_pending_key
#check RegexRel.RelationEvidence.StopEvidence.file_observations
#check RegexRel.RelationEvidence.StopEvidence.file_clock_suffix
#check RegexRel.RelationEvidence.StopEvidence.file_frontier
#check RegexRel.RelationEvidence.Observations.check_again
#check RegexRel.RelationEvidence.Observations.bound_again
#check RegexRel.RelationEvidence.Observations.replay_again
#check RegexRel.RelationEvidence.Observations.rejected_trace
#check RegexRel.RelationEvidence.Observations.pinned_again
#check RegexRel.RelationEvidence.Observations.supplied_wire
#check RegexRel.RelationEvidence.Observations.timeout_iff
#check RegexRel.RelationEvidence.Observations.shifted_publication
#check RegexRel.RelationEvidence.Observations.pinned_iff_emitted
#check RegexRel.RelationEvidence.Observations.unique_record
#check RegexRel.RelationEvidence.Observations.publish_exact
#check RegexRel.RelationEvidence.Observations.deadline_reading
#check RegexRel.RelationEvidence.ProcessClaim.check_iff
#check RegexRel.RelationEvidence.ProcessClaim.verified
#check RegexRel.RelationEvidence.ProcessClaim.delivered_iff
#check RegexRel.RelationEvidence.ProcessClaim.complete
#check RegexRel.RelationEvidence.ProcessClaim.unique
#check RegexRel.RelationEvidence.ProcessClaim.reject_change
#check RegexRel.RelationEvidence.ProcessClaim.reject_abort
#check RegexRel.RelationEvidence.ProcessClaim.reject_short
#check RegexRel.RelationEvidence.ProcessClaim.account_iff
#check RegexRel.RelationEvidence.ProcessClaim.channel_iff
#check RegexRel.RelationEvidence.ProcessClaim.compact_iff
#check RegexRel.RelationEvidence.ProcessClaim.reject_literal_when_patched
#check RegexRel.RelationEvidence.ProcessClaim.reject_direction
#check RegexRel.RelationEvidence.Outcome.incompatible
#check RegexRel.RelationEvidence.Outcome.decided_iff
#check RegexRel.RelationEvidence.Outcome.stop_iff
#check RegexRel.RelationEvidence.Outcome.prefix_proof
#check RegexRel.RelationEvidence.explains
#check RegexRel.RelationEvidence.delivered_process_agrees
#check RegexRel.RelationEvidence.same_problem

-- ZIP 26. Bind call frames, resource preflight, guarded publication and independent receipts.
#check RegexRel.SourceMatch.Trust.MatchRoute.same_capture
#check RegexRel.SourceMatch.Trust.MatchRoute.execute_eq
#check RegexRel.SourceMatch.Trust.MatchRoute.public_eq
#check RegexRel.SourceMatch.Trust.MatchRoute.complete
#check RegexRel.SourceMatch.Trust.MatchRoute.answer
#check RegexRel.SourceMatch.Trust.MatchRoute.from_inputs
#check RegexRel.SourceMatch.Trust.MatchRoute.failed_gate
#check RegexRel.SourceMatch.Trust.MatchRoute.checked_path
#check RegexRel.SourceMatch.Trust.MatchRoute.configured_complete
#check RegexRel.SourceMatch.Resource.RouteStorage.visitor_plan
#check RegexRel.SourceMatch.Resource.RouteStorage.walk_bound
#check RegexRel.SourceMatch.Resource.RouteStorage.visitor_bytes
#check RegexRel.SourceMatch.Resource.RouteStorage.derivative_live
#check RegexRel.SourceMatch.Resource.RouteStorage.partial_live
#check RegexRel.SourceMatch.Resource.RouteStorage.SelectionBudget.json_publication
#check RegexRel.SourceMatch.Resource.RouteStorage.covered
#check RegexRel.SourceMatch.Resource.RouteStorage.accepts_iff
#check RegexRel.SourceMatch.Resource.RouteStorage.refusal_iff
#check RegexRel.SourceMatch.Resource.RouteStorage.fits_subject
#check RegexRel.SourceMatch.Resource.RouteStorage.process
#check RegexRel.SourceMatch.Resource.builtin_live_payload
#check RegexRel.SourceRelation.Checked.CallRoute.accepts_iff
#check RegexRel.SourceRelation.Checked.CallRoute.dispatch_exact
#check RegexRel.SourceRelation.Checked.CallRoute.read_exact
#check RegexRel.SourceRelation.Checked.CallRoute.workerSlots_exact
#check RegexRel.SourceRelation.Checked.CallRoute.build_exact
#check RegexRel.SourceRelation.Checked.CallRoute.reportSlots_exact
#check RegexRel.SourceRelation.Checked.CallRoute.validatorSlots_exact
#check RegexRel.SourceRelation.Checked.CallRoute.unwind_exact
#check RegexRel.SourceRelation.Checked.CallRoute.draft_exact
#check RegexRel.SourceRelation.Checked.CallRoute.analyze_exact
#check RegexRel.SourceRelation.Checked.CallRoute.direct_exact
#check RegexRel.SourceRelation.Checked.CallRoute.success_iff
#check RegexRel.SourceRelation.Checked.CallRoute.qualified
#check RegexRel.SourceRelation.Checked.CallRoute.includes
#check RegexRel.SourceRelation.Checked.CallRoute.overlaps
#check RegexRel.SourceRelation.Checked.CallRoute.equivalent
#check RegexRel.SourceRelation.Checked.CallRoute.empty
#check RegexRel.SourceRelation.Checked.CallRoute.all_commands
#check RegexRel.SourceRelation.Checked.CallRoute.paired
#check RegexRel.SourceRelation.Checked.CallRoute.reject_foreign_cli
#check RegexRel.SourceRelation.Checked.CallRoute.invalid_continuation
#check RegexRel.SourceRelation.Checked.OutputStorage.growth_included
#check RegexRel.SourceRelation.Checked.OutputStorage.history_cost
#check RegexRel.SourceRelation.Checked.OutputStorage.resizing
#check RegexRel.SourceRelation.Checked.OutputStorage.escape_cut
#check RegexRel.SourceRelation.Checked.OutputStorage.line_prefix
#check RegexRel.SourceRelation.Checked.OutputStorage.check_iff
#check RegexRel.SourceRelation.Checked.OutputStorage.combined
#check RegexRel.SourceRelation.Checked.OutputStorage.guarded_bound
#check RegexRel.SourceRelation.Checked.OutputStorage.event_bound
#check RegexRel.SourceRelation.Checked.OutputStorage.run_bound
#check RegexRel.SourceRelation.Checked.OutputStorage.preflight
#check RegexRel.SourceRelation.Checked.OutputStorage.automatic
#check RegexRel.SourceRelation.Checked.OutputStorage.checked_renderer
#check RegexRel.SourceRelation.Checked.OutputStorage.Covered.allocations
#check RegexRel.SourceRelation.Checked.OutputStorage.Covered.finalized
#check RegexRel.SourceRelation.Checked.OutputStorage.Covered.staging
#check RegexRel.SourceRelation.Checked.OutputStorage.timing_width
#check RegexRel.SourceRelation.Checked.FailureTrace.anchored
#check RegexRel.SourceRelation.Checked.FailureTrace.parse_iff
#check RegexRel.SourceRelation.Checked.FailureTrace.read_iff
#check RegexRel.SourceRelation.Checked.FailureTrace.determined
#check RegexRel.SourceRelation.Checked.FailureTrace.operands_exact
#check RegexRel.SourceRelation.Checked.FailureTrace.launch_iff
#check RegexRel.SourceRelation.Checked.FailureTrace.Ready.start
#check RegexRel.SourceRelation.Checked.FailureTrace.patch_exact
#check RegexRel.SourceRelation.Checked.FailureTrace.run_iff
#check RegexRel.SourceRelation.Checked.FailureTrace.Reached.source
#check RegexRel.SourceRelation.Checked.FailureTrace.Reached.operand
#check RegexRel.SourceRelation.Checked.FailureTrace.run_sound
#check RegexRel.SourceRelation.Checked.FailureTrace.write_iff
#check RegexRel.SourceRelation.Checked.FailureTrace.verify_iff
#check RegexRel.SourceRelation.Checked.FailureTrace.run_launch
#check RegexRel.SourceRelation.Checked.FailureTrace.startup_refines
#check RegexRel.SourceRelation.Checked.FailureTrace.startup_disjoint
#check RegexRel.SourceRelation.Checked.GuardSites.decode_iff
#check RegexRel.SourceRelation.Checked.GuardSites.delta_exact
#check RegexRel.SourceRelation.Checked.GuardSites.canonical_program
#check RegexRel.SourceRelation.Checked.GuardSites.foreign_image
#check RegexRel.SourceRelation.Checked.GuardSites.filter_exact
#check RegexRel.SourceRelation.Checked.GuardSites.checked_frame_exact
#check RegexRel.SourceRelation.Checked.GuardSites.exit_exact
#check RegexRel.SourceRelation.Checked.GuardSites.script_exact
#check RegexRel.SourceRelation.Checked.GuardSites.range_safe
#check RegexRel.SourceRelation.Checked.GuardSites.footer_index
#check RegexRel.SourceRelation.Checked.GuardSites.preserved
#check RegexRel.SourceRelation.Checked.GuardSites.detailed_frame
#check RegexRel.SourceRelation.Checked.GuardSites.json_witness_bytes
#check RegexRel.SourceRelation.Checked.GuardSites.witness_iff
#check RegexRel.SourceRelation.Checked.GuardSites.changes_iff
#check RegexRel.SourceRelation.Checked.PinDelta.edit_iff
#check RegexRel.SourceRelation.Checked.PinDelta.load_iff
#check RegexRel.SourceRelation.Checked.PinDelta.changed_library
#check RegexRel.SourceRelation.Checked.PinDelta.one_site
#check RegexRel.SourceRelation.Checked.PinDelta.distinct
#check RegexRel.SourceRelation.Checked.RouteEnvelope.produce_iff
#check RegexRel.SourceRelation.Checked.RouteEnvelope.recover_sound
#check RegexRel.SourceRelation.Checked.RouteEnvelope.recover_complete
#check RegexRel.SourceRelation.Checked.RouteEnvelope.inspect_iff
#check RegexRel.SourceRelation.Checked.RouteEnvelope.generate_iff
#check RegexRel.SourceRelation.Checked.RouteEnvelope.read_iff
#check RegexRel.SourceRelation.Checked.RouteEnvelope.valid
#check RegexRel.SourceRelation.Checked.RouteEnvelope.account
#check RegexRel.SourceRelation.Checked.GuardedProcess.linked
#check RegexRel.SourceRelation.Checked.GuardedProcess.issue_exact
#check RegexRel.SourceRelation.Checked.GuardedProcess.run_iff
#check RegexRel.SourceRelation.Checked.GuardedProcess.observed
#check RegexRel.SourceRelation.Checked.GuardedProcess.check_iff
#check RegexRel.SourceRelation.Checked.GuardedProcess.delivered_iff
#check RegexRel.SourceRelation.Checked.GuardedProcess.unique
#check RegexRel.SourceRelation.Checked.GuardedProcess.formats
#check RegexRel.SourceRelation.Checked.GuardedProcess.changed_iff
#check RegexRel.SourceRelation.Checked.GuardedProcess.original_language
#check RegexRel.SourceRelation.Checked.GuardedProcess.stale
#check RegexRel.SourceRelation.Checked.CheckedReceipts.restored
#check RegexRel.SourceRelation.Checked.CheckedReceipts.paired
#check RegexRel.SourceRelation.Checked.CheckedReceipts.plan_iff
#check RegexRel.SourceRelation.Checked.CheckedReceipts.check_iff
#check RegexRel.SourceRelation.Checked.CheckedReceipts.refused
#check RegexRel.SourceRelation.Checked.CheckedReceipts.complete
#check RegexRel.SourceRelation.Checked.CheckedReceipts.diagnostic_iff
#check RegexRel.SourceRelation.Checked.CheckedReceipts.early_calls
#check RegexRel.SourceRelation.Checked.CheckedReceipts.disjoint
#check RegexRel.SourceRelation.Checked.CheckedReceipts.no_certificate

-- ZIP 27. Captured helpers, storage, printed configuration and independent receipts
#check RegexRel.SourceMatch.Trust.LexicalRoute.execution_exact
#check RegexRel.SourceMatch.Trust.LexicalRoute.exact_trace
#check RegexRel.SourceMatch.Trust.LexicalRoute.eval_fields
#check RegexRel.SourceMatch.Trust.LexicalRoute.exact_literal
#check RegexRel.SourceMatch.Trust.LexicalRoute.ordinary_exact
#check RegexRel.SourceMatch.Trust.LexicalRoute.all_depths
#check RegexRel.SourceMatch.Trust.LexicalRoute.parse_exact
#check RegexRel.SourceMatch.Trust.LexicalRoute.read_exact
#check RegexRel.SourceMatch.Trust.LexicalRoute.left_failure
#check RegexRel.SourceMatch.Trust.LexicalRoute.right_failure
#check RegexRel.SourceMatch.Trust.CompileRoute.execute_empty
#check RegexRel.SourceMatch.Trust.CompileRoute.execute_store
#check RegexRel.SourceMatch.Trust.CompileRoute.transition_exact
#check RegexRel.SourceMatch.Trust.CompileRoute.build_from_exact
#check RegexRel.SourceMatch.Trust.CompileRoute.from_expr_exact
#check RegexRel.SourceMatch.Trust.CompileRoute.from_expr_contract
#check RegexRel.SourceMatch.Trust.CompileRoute.run_exact
#check RegexRel.SourceMatch.Trust.GraphRoute.Callback.read_sound
#check RegexRel.SourceMatch.Trust.GraphRoute.execute_exact
#check RegexRel.SourceMatch.Trust.GraphRoute.completed_bitmap
#check RegexRel.SourceMatch.Trust.GraphRoute.callback_indices
#check RegexRel.SourceMatch.Trust.GraphRoute.callback_cost
#check RegexRel.SourceMatch.Trust.GraphRoute.start_semantic
#check RegexRel.SourceMatch.Trust.GraphRoute.step_semantic
#check RegexRel.SourceMatch.Trust.GraphRoute.methods_agree
#check RegexRel.SourceMatch.Trust.GraphRoute.prepared_agrees
#check RegexRel.SourceRelation.Checked.KeyRoute.pinned_operands
#check RegexRel.SourceRelation.Checked.KeyRoute.product_comparison_count
#check RegexRel.SourceRelation.Checked.KeyRoute.methods_exact
#check RegexRel.SourceRelation.Checked.KeyRoute.semantic_key_equality
#check RegexRel.SourceRelation.Checked.KeyRoute.equal_keys_same_hash_state
#check RegexRel.SourceRelation.Checked.KeyRoute.lookup_exact
#check RegexRel.SourceRelation.Checked.KeyRoute.subset_ownership_preserved
#check RegexRel.SourceRelation.Checked.KeyRoute.product_ownership_preserved
#check RegexRel.SourceRelation.Checked.KeyRoute.subset_attempt_exact
#check RegexRel.SourceRelation.Checked.KeyRoute.product_attempt_exact
#check RegexRel.SourceRelation.Checked.KeyRoute.workers_agree
#check RegexRel.SourceRelation.Checked.KeyRoute.workers_exact
#check RegexRel.SourceMatch.Resource.ParserLifetime.captured_grammar
#check RegexRel.SourceMatch.Resource.ParserLifetime.grammar_frames
#check RegexRel.SourceMatch.Resource.ParserLifetime.anchor_path
#check RegexRel.SourceMatch.Resource.ParserLifetime.measure_result
#check RegexRel.SourceMatch.Resource.ParserLifetime.anchor_in_measure
#check RegexRel.SourceMatch.Resource.ParserLifetime.measure_frames
#check RegexRel.SourceMatch.Resource.ParserLifetime.need_le
#check RegexRel.SourceMatch.Resource.ParserLifetime.match_preflight
#check RegexRel.SourceMatch.Resource.ParserLifetime.relation_preflight
#check RegexRel.SourceMatch.Resource.ParserLifetime.pair_preflight
#check RegexRel.SourceMatch.Resource.ParserLifetime.route_estimated
#check RegexRel.SourceMatch.Resource.ParserLifetime.route_preflight
#check RegexRel.SourceMatch.Resource.ParserLifetime.builtin_route
#check RegexRel.SourceRelation.Checked.HeaderRoute.serializer_bound
#check RegexRel.SourceRelation.Checked.HeaderRoute.start_iff
#check RegexRel.SourceRelation.Checked.HeaderRoute.startup_source
#check RegexRel.SourceRelation.Checked.HeaderRoute.serializing_failure
#check RegexRel.SourceRelation.Checked.HeaderRoute.refused_source
#check RegexRel.SourceRelation.Checked.HeaderRoute.read_iff
#check RegexRel.SourceRelation.Checked.HeaderRoute.check_iff
#check RegexRel.SourceRelation.Checked.HeaderRoute.checked_continuation
#check RegexRel.SourceRelation.Checked.HeaderRoute.aborted_header
#check RegexRel.SourceRelation.Checked.HeaderRoute.two_writes
#check RegexRel.SourceRelation.Checked.HeaderRoute.complete_receipts
#check RegexRel.SourceRelation.Checked.HeaderRoute.continuation_source
#check RegexRel.SourceRelation.Checked.HeaderRoute.diagnostic_iff
#check RegexRel.SourceRelation.Checked.HeaderRoute.diagnostic_excludes_draft
#check RegexRel.SourceRelation.Checked.HeaderRoute.diagnostic_rejects_file
#check RegexRel.SourceRelation.Checked.HeaderRoute.standalone_return
#check RegexRel.SourceRelation.Checked.NativeTarget.Split.disjoint
#check RegexRel.SourceRelation.Checked.NativeTarget.Slot.array
#check RegexRel.SourceRelation.Checked.NativeTarget.node_fields
#check RegexRel.SourceRelation.Checked.NativeTarget.graph_fields
#check RegexRel.SourceRelation.Checked.NativeTarget.key_fields
#check RegexRel.SourceRelation.Checked.NativeTarget.grow_bounds
#check RegexRel.SourceRelation.Checked.NativeTarget.History.fits
#check RegexRel.SourceRelation.Checked.NativeTarget.first_byte
#check RegexRel.SourceRelation.Checked.NativeTarget.Buckets.fits
#check RegexRel.SourceRelation.Checked.NativeTarget.table_bound
#check RegexRel.SourceRelation.Checked.NativeTarget.all_steps
#check RegexRel.SourceRelation.Checked.NativeTarget.actual_bounds
#check RegexRel.SourceRelation.Checked.NativeTarget.admitted_iff
#check RegexRel.SourceRelation.Checked.NativeStorage.select_iff
#check RegexRel.SourceRelation.Checked.NativeStorage.first_reserve
#check RegexRel.SourceRelation.Checked.NativeStorage.relocation
#check RegexRel.SourceRelation.Checked.NativeStorage.Reachable.allowed
#check RegexRel.SourceRelation.Checked.NativeStorage.Reachable.tables
#check RegexRel.SourceRelation.Checked.NativeStorage.live_after
#check RegexRel.SourceRelation.Checked.NativeStorage.key_sum
#check RegexRel.SourceRelation.Checked.NativeStorage.Realizes.demand
#check RegexRel.SourceRelation.Checked.NativeStorage.specialize
#check RegexRel.SourceRelation.Checked.NativeStorage.checked_step
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.threshold
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.resize
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.parser
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.retained
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.header_charge
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.available
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.step
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.check_iff
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.unique
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.evidence
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.complete
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.Substitution.prepare_exact
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.Substitution.planned
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.Substitution.analyze_exact
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.Substitution.accepted
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.Ordinary.checked
#check RegexRel.SourceRelation.Checked.BudgetedHeaders.Ordinary.complete
#check RegexRel.SourceMatch.Trust.SharedRoute.compiled_valid
#check RegexRel.SourceMatch.Trust.SharedRoute.execute_eq
#check RegexRel.SourceMatch.Trust.SharedRoute.execute_agrees
#check RegexRel.SourceMatch.Trust.SharedRoute.early
#check RegexRel.SourceMatch.Trust.SharedRoute.unavailable
#check RegexRel.SourceMatch.Trust.SharedRoute.public_eq
#check RegexRel.SourceMatch.Trust.SharedRoute.complete
#check RegexRel.SourceMatch.Trust.SharedRoute.run_complete

-- ZIP 28 · CursorRoute
#check RegexRel.SourceMatch.Trust.CursorRoute.init_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.peek_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.ahead_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.offset_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.bump_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.consumed_span
#check RegexRel.SourceMatch.Trust.CursorRoute.range_look_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.atom_extent_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.sequence_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.alternate_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.all_depths
#check RegexRel.SourceMatch.Trust.CursorRoute.recurse_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.substitute
#check RegexRel.SourceMatch.Trust.CursorRoute.parse_exact
#check RegexRel.SourceMatch.Trust.CursorRoute.read_exact

-- ZIP 28 · EdgeRoute
#check RegexRel.SourceMatch.Trust.EdgeRoute.readBody_sound
#check RegexRel.SourceMatch.Trust.EdgeRoute.candidate_sound
#check RegexRel.SourceMatch.Trust.EdgeRoute.checked_body
#check RegexRel.SourceMatch.Trust.EdgeRoute.follows_caller
#check RegexRel.SourceMatch.Trust.EdgeRoute.visit_exact
#check RegexRel.SourceMatch.Trust.EdgeRoute.execute_exact
#check RegexRel.SourceMatch.Trust.EdgeRoute.checked_step
#check RegexRel.SourceMatch.Trust.EdgeRoute.methods_equal
#check RegexRel.SourceMatch.Trust.EdgeRoute.methods_agree
#check RegexRel.SourceMatch.Trust.EdgeRoute.prepared_agrees

-- ZIP 28 · AuxRoute
#check RegexRel.SourceRelation.Checked.AuxRoute.decode_iff
#check RegexRel.SourceRelation.Checked.AuxRoute.body_bound
#check RegexRel.SourceRelation.Checked.AuxRoute.assumptions_exact
#check RegexRel.SourceRelation.Checked.AuxRoute.witness_exact
#check RegexRel.SourceRelation.Checked.AuxRoute.diagnostic_exact
#check RegexRel.SourceRelation.Checked.AuxRoute.base_fits
#check RegexRel.SourceRelation.Checked.AuxRoute.report_exact
#check RegexRel.SourceRelation.Checked.AuxRoute.assumptions_json
#check RegexRel.SourceRelation.Checked.AuxRoute.finish_exact
#check RegexRel.SourceRelation.Checked.AuxRoute.observe_qualified
#check RegexRel.SourceRelation.Checked.AuxRoute.observe_clock_qualified

-- ZIP 28 · ResidualLifetime
#check RegexRel.SourceMatch.Resource.ResidualLifetime.state_history
#check RegexRel.SourceMatch.Resource.ResidualLifetime.bucket_history
#check RegexRel.SourceMatch.Resource.ResidualLifetime.seed_allocated
#check RegexRel.SourceMatch.Resource.ResidualLifetime.resident_bound
#check RegexRel.SourceMatch.Resource.ResidualLifetime.write_site
#check RegexRel.SourceMatch.Resource.ResidualLifetime.relocation_site
#check RegexRel.SourceMatch.Resource.ResidualLifetime.relocation_bound
#check RegexRel.SourceMatch.Resource.ResidualLifetime.allocations
#check RegexRel.SourceMatch.Resource.ResidualLifetime.derivative_allocations
#check RegexRel.SourceMatch.Resource.ResidualLifetime.partial_allocations
#check RegexRel.SourceMatch.Resource.ResidualLifetime.derivative_worker
#check RegexRel.SourceMatch.Resource.ResidualLifetime.partial_worker
#check RegexRel.SourceMatch.Resource.ResidualLifetime.derivative_call
#check RegexRel.SourceMatch.Resource.ResidualLifetime.partial_call
#check RegexRel.SourceMatch.Resource.ResidualLifetime.accepts_iff
#check RegexRel.SourceMatch.Resource.ResidualLifetime.checked_event
#check RegexRel.SourceMatch.Resource.ResidualLifetime.routed_derivative
#check RegexRel.SourceMatch.Resource.ResidualLifetime.routed_partial
#check RegexRel.SourceMatch.Resource.ResidualLifetime.DagVisitor.execute_attempts
#check RegexRel.SourceMatch.Resource.ResidualLifetime.DagVisitor.allocation_bound
#check RegexRel.SourceMatch.Resource.ResidualLifetime.DagVisitor.Walk.bounded
#check RegexRel.SourceMatch.Resource.ResidualLifetime.DagVisitor.plan_attempts
#check RegexRel.SourceMatch.Resource.ResidualLifetime.DagVisitor.grouped_attempts

-- ZIP 28 · FrontendLifetime
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.Pending.History.capacity
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.Pending.History.room
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.Pending.push_width
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.measure_result
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.run_exact
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.run_mir
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.run_retained
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.pair_result
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.pair_retained
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.pair_left_refusal
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.parser_cut
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.parser_width
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Grammar.checked_parser
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.layout
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.resident_le
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.relocating_le
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.cuts_le
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.final_cut
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.planned_cuts
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.checked_cuts
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.checked_mir_cuts
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.frontend_cuts
#check RegexRel.SourceMatch.Resource.FrontendLifetime.Compiler.frontend_pair_cuts

-- ZIP 28 · StartupRoute
#check RegexRel.SourceRelation.Checked.StartupRoute.admitted_library
#check RegexRel.SourceRelation.Checked.StartupRoute.admitted_cli
#check RegexRel.SourceRelation.Checked.StartupRoute.load_path_exact
#check RegexRel.SourceRelation.Checked.StartupRoute.load_exact
#check RegexRel.SourceRelation.Checked.StartupRoute.validate_exact
#check RegexRel.SourceRelation.Checked.StartupRoute.refusal_exact
#check RegexRel.SourceRelation.Checked.StartupRoute.path_displayable
#check RegexRel.SourceRelation.Checked.StartupRoute.startup_exact
#check RegexRel.SourceRelation.Checked.StartupRoute.header_start_exact
#check RegexRel.SourceRelation.Checked.StartupRoute.header_refusal
#check RegexRel.SourceRelation.Checked.StartupRoute.ordinary_startup
#check RegexRel.SourceRelation.Checked.StartupRoute.paired_startup

-- ZIP 28 · ReserveTrace
#check RegexRel.SourceRelation.Checked.ReserveTrace.vector_history
#check RegexRel.SourceRelation.Checked.ReserveTrace.vector_mono
#check RegexRel.SourceRelation.Checked.ReserveTrace.bucket_room
#check RegexRel.SourceRelation.Checked.ReserveTrace.bucket_full
#check RegexRel.SourceRelation.Checked.ReserveTrace.attempt_exact
#check RegexRel.SourceRelation.Checked.ReserveTrace.duplicate_preserves
#check RegexRel.SourceRelation.Checked.ReserveTrace.hit_relocation
#check RegexRel.SourceRelation.Checked.ReserveTrace.duplicate_grows
#check RegexRel.SourceRelation.Checked.ReserveTrace.pressure_bounds
#check RegexRel.SourceRelation.Checked.ReserveTrace.filter_reuse
#check RegexRel.SourceRelation.Checked.ReserveTrace.probe_exact
#check RegexRel.SourceRelation.Checked.ReserveTrace.reachable
#check RegexRel.SourceRelation.Checked.ReserveTrace.resident
#check RegexRel.SourceRelation.Checked.ReserveTrace.owned
#check RegexRel.SourceRelation.Checked.ReserveTrace.count
#check RegexRel.SourceRelation.Checked.ReserveTrace.realizes
#check RegexRel.SourceRelation.Checked.ReserveTrace.row_room
#check RegexRel.SourceRelation.Checked.ReserveTrace.step_fit
#check RegexRel.SourceRelation.Checked.ReserveTrace.clone_fit
#check RegexRel.SourceRelation.Checked.ReserveTrace.fresh_fit
#check RegexRel.SourceRelation.Checked.ReserveTrace.insert_preserves
#check RegexRel.SourceRelation.Checked.ReserveTrace.prefix_paid

-- ZIP 28 · PhaseBudget
#check RegexRel.SourceRelation.Checked.PhaseBudget.parser_payload
#check RegexRel.SourceRelation.Checked.PhaseBudget.parser_slots
#check RegexRel.SourceRelation.Checked.PhaseBudget.graph_payload
#check RegexRel.SourceRelation.Checked.PhaseBudget.graph_slots
#check RegexRel.SourceRelation.Checked.PhaseBudget.relocation_slots
#check RegexRel.SourceRelation.Checked.PhaseBudget.split_keys
#check RegexRel.SourceRelation.Checked.PhaseBudget.scan_cells
#check RegexRel.SourceRelation.Checked.PhaseBudget.normal_count
#check RegexRel.SourceRelation.Checked.PhaseBudget.owners_split
#check RegexRel.SourceRelation.Checked.PhaseBudget.workspace_exact
#check RegexRel.SourceRelation.Checked.PhaseBudget.no_increase
#check RegexRel.SourceRelation.Checked.PhaseBudget.strict
#check RegexRel.SourceRelation.Checked.PhaseBudget.partition
#check RegexRel.SourceRelation.Checked.PhaseBudget.cost_le
#check RegexRel.SourceRelation.Checked.PhaseBudget.saves
#check RegexRel.SourceRelation.Checked.PhaseBudget.run_fits
#check RegexRel.SourceRelation.Checked.PhaseBudget.block_width
#check RegexRel.SourceRelation.Checked.PhaseBudget.plan_iff
#check RegexRel.SourceRelation.Checked.PhaseBudget.resize
#check RegexRel.SourceRelation.Checked.PhaseBudget.preserves
#check RegexRel.SourceRelation.Checked.PhaseBudget.check_iff
#check RegexRel.SourceRelation.Checked.PhaseBudget.compatible
#check RegexRel.SourceRelation.Checked.PhaseBudget.unique
#check RegexRel.SourceRelation.Checked.PhaseBudget.covered
#check RegexRel.SourceRelation.Checked.PhaseBudget.charged_cut
#check RegexRel.SourceRelation.Checked.PhaseBudget.syntax_layout
#check RegexRel.SourceRelation.Checked.PhaseBudget.forest_layout
#check RegexRel.SourceRelation.Checked.PhaseBudget.kept_total
#check RegexRel.SourceRelation.Checked.PhaseBudget.compiled_layout
#check RegexRel.SourceRelation.Checked.PhaseBudget.kept_count
#check RegexRel.SourceRelation.Checked.PhaseBudget.live_facts
#check RegexRel.SourceRelation.Checked.PhaseBudget.expansion_charge
#check RegexRel.SourceRelation.Checked.PhaseBudget.planned_prefix
#check RegexRel.SourceRelation.Checked.PhaseBudget.prefix_charged

-- ZIP 28 · RouteCertificate
#check RegexRel.SourceRelation.Checked.RouteCertificate.Input.request_exact
#check RegexRel.SourceRelation.Checked.RouteCertificate.Input.requested
#check RegexRel.SourceRelation.Checked.RouteCertificate.Input.ingest_exact
#check RegexRel.SourceRelation.Checked.RouteCertificate.Input.progress
#check RegexRel.SourceRelation.Checked.RouteCertificate.Input.collect_exact
#check RegexRel.SourceRelation.Checked.RouteCertificate.Input.fuel
#check RegexRel.SourceRelation.Checked.RouteCertificate.measured_iff
#check RegexRel.SourceRelation.Checked.RouteCertificate.prepare_exact
#check RegexRel.SourceRelation.Checked.RouteCertificate.prepared
#check RegexRel.SourceRelation.Checked.RouteCertificate.preflight_exact
#check RegexRel.SourceRelation.Checked.RouteCertificate.reader_exact
#check RegexRel.SourceRelation.Checked.RouteCertificate.complete
#check RegexRel.SourceRelation.Checked.RouteCertificate.unique
#check RegexRel.SourceRelation.Checked.RouteCertificate.compatibility
#check RegexRel.SourceRelation.Checked.RouteCertificate.delivery
#check RegexRel.SourceRelation.Checked.RouteCertificate.rejects_startup
#check RegexRel.SourceRelation.Checked.RouteCertificate.rejects_header_abort
#check RegexRel.SourceRelation.Checked.RouteCertificate.rejects_missing_time
#check RegexRel.SourceRelation.Checked.RouteCertificate.Ordinary.prepared
#check RegexRel.SourceRelation.Checked.RouteCertificate.Ordinary.checked
#check RegexRel.SourceRelation.Checked.RouteCertificate.Ordinary.compatible
#check RegexRel.SourceRelation.Checked.RouteCertificate.Ordinary.complete
#check RegexRel.SourceRelation.Checked.RouteCertificate.Ordinary.prefix_charged
#check RegexRel.SourceMatch.Trust.CombinedMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.CombinedMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.CombinedMatch.execute_exact
#check RegexRel.SourceMatch.Trust.CombinedMatch.public_eq
#check RegexRel.SourceMatch.Trust.CombinedMatch.complete
#check RegexRel.SourceMatch.Trust.CombinedMatch.early

-- ZIP 29 · ClassRoute
#check RegexRel.SourceMatch.Trust.ClassRoute.peek_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.ahead_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.take_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.slash_offset_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.range_look_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.token_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.item_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.trailing_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.incomplete_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.walk_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.entries_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.ranges_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.class_node_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.all_depths
#check RegexRel.SourceMatch.Trust.ClassRoute.recurse_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.substitute
#check RegexRel.SourceMatch.Trust.ClassRoute.parse_exact
#check RegexRel.SourceMatch.Trust.ClassRoute.read_exact

-- ZIP 29 · IterationRoute
#check RegexRel.SourceMatch.Trust.IterationRoute.checked_body
#check RegexRel.SourceMatch.Trust.IterationRoute.next_progress
#check RegexRel.SourceMatch.Trust.IterationRoute.eof_path
#check RegexRel.SourceMatch.Trust.IterationRoute.scalar_path
#check RegexRel.SourceMatch.Trust.IterationRoute.failed_read
#check RegexRel.SourceMatch.Trust.IterationRoute.loop_drop_order
#check RegexRel.SourceMatch.Trust.IterationRoute.execute_exact
#check RegexRel.SourceMatch.Trust.IterationRoute.checked_matches
#check RegexRel.SourceMatch.Trust.IterationRoute.checked_drop_order
#check RegexRel.SourceMatch.Trust.IterationRoute.replay_exact
#check RegexRel.SourceMatch.Trust.IterationRoute.report_validation
#check RegexRel.SourceMatch.Trust.IterationRoute.analyze_prepared_exact
#check RegexRel.SourceMatch.Trust.IterationRoute.prepared_agrees

-- ZIP 29 · ReceiverRoute
#check RegexRel.SourceRelation.Checked.ReceiverRoute.calls_bound
#check RegexRel.SourceRelation.Checked.ReceiverRoute.inventory_exact
#check RegexRel.SourceRelation.Checked.ReceiverRoute.cli_receiver_exact
#check RegexRel.SourceRelation.Checked.ReceiverRoute.direct_receiver_exact
#check RegexRel.SourceRelation.Checked.ReceiverRoute.concrete_target
#check RegexRel.SourceRelation.Checked.ReceiverRoute.resolve_exact
#check RegexRel.SourceRelation.Checked.ReceiverRoute.worker_arguments
#check RegexRel.SourceRelation.Checked.ReceiverRoute.resolve_with_dispatch
#check RegexRel.SourceRelation.Checked.ReceiverRoute.bridge_agrees
#check RegexRel.SourceRelation.Checked.ReceiverRoute.observe_qualified
#check RegexRel.SourceRelation.Checked.ReceiverRoute.observe_with_dispatch
#check RegexRel.SourceRelation.Checked.ReceiverRoute.observe_clock_qualified

-- ZIP 29 · ResidualBudget
#check RegexRel.SourceMatch.Resource.ResidualBudget.callback
#check RegexRel.SourceMatch.Resource.ResidualBudget.owned_sort
#check RegexRel.SourceMatch.Resource.ResidualBudget.sort_result
#check RegexRel.SourceMatch.Resource.ResidualBudget.collected_width
#check RegexRel.SourceMatch.Resource.ResidualBudget.drain_at
#check RegexRel.SourceMatch.Resource.ResidualBudget.drain_next
#check RegexRel.SourceMatch.Resource.ResidualBudget.scratch_bound
#check RegexRel.SourceMatch.Resource.ResidualBudget.finish_scale
#check RegexRel.SourceMatch.Resource.ResidualBudget.pair_bytes_bound
#check RegexRel.SourceMatch.Resource.ResidualBudget.finish
#check RegexRel.SourceMatch.Resource.ResidualBudget.accepts_iff
#check RegexRel.SourceMatch.Resource.ResidualBudget.completion
#check RegexRel.SourceMatch.Resource.ResidualBudget.routed_completion
#check RegexRel.SourceMatch.Resource.ResidualBudget.comparator_frames

-- ZIP 29 · ConstructionBudget
#check RegexRel.SourceMatch.Resource.ConstructionBudget.payload_resident
#check RegexRel.SourceMatch.Resource.ConstructionBudget.payload_relocation
#check RegexRel.SourceMatch.Resource.ConstructionBudget.payload_event
#check RegexRel.SourceMatch.Resource.ConstructionBudget.payload_cuts
#check RegexRel.SourceMatch.Resource.ConstructionBudget.payload_le_charge
#check RegexRel.SourceMatch.Resource.ConstructionBudget.cut_le
#check RegexRel.SourceMatch.Resource.ConstructionBudget.block_words
#check RegexRel.SourceMatch.Resource.ConstructionBudget.check_iff
#check RegexRel.SourceMatch.Resource.ConstructionBudget.accepted
#check RegexRel.SourceMatch.Resource.ConstructionBudget.accepted_words
#check RegexRel.SourceMatch.Resource.ConstructionBudget.decoded
#check RegexRel.SourceMatch.Resource.ConstructionBudget.executed
#check RegexRel.SourceMatch.Resource.ConstructionBudget.accepted_pair
#check RegexRel.SourceMatch.Resource.ConstructionBudget.trace_of_run
#check RegexRel.SourceMatch.Resource.ConstructionBudget.estimate_pair_success
#check RegexRel.SourceMatch.Resource.ConstructionBudget.estimate_pair_failure

-- ZIP 29 · FailureRoute
#check RegexRel.SourceRelation.Checked.FailureRoute.admitted_body
#check RegexRel.SourceRelation.Checked.FailureRoute.path_exact
#check RegexRel.SourceRelation.Checked.FailureRoute.expand_none_iff
#check RegexRel.SourceRelation.Checked.FailureRoute.selected_expansion
#check RegexRel.SourceRelation.Checked.FailureRoute.expanded_iff
#check RegexRel.SourceRelation.Checked.FailureRoute.launch_failure
#check RegexRel.SourceRelation.Checked.FailureRoute.launch_unexpanded
#check RegexRel.SourceRelation.Checked.FailureRoute.expanded_startup_failure
#check RegexRel.SourceRelation.Checked.FailureRoute.paired_expansion
#check RegexRel.SourceRelation.Checked.FailureRoute.guarded_exact
#check RegexRel.SourceRelation.Checked.FailureRoute.guarded_failure

-- ZIP 29 · WalkBudget
#check RegexRel.SourceRelation.Checked.WalkBudget.bill_bound
#check RegexRel.SourceRelation.Checked.WalkBudget.retained_exact
#check RegexRel.SourceRelation.Checked.WalkBudget.resizing_sum
#check RegexRel.SourceRelation.Checked.WalkBudget.subsets_layout
#check RegexRel.SourceRelation.Checked.WalkBudget.checking_layout
#check RegexRel.SourceRelation.Checked.WalkBudget.building_layout
#check RegexRel.SourceRelation.Checked.WalkBudget.store_layout
#check RegexRel.SourceRelation.Checked.WalkBudget.head
#check RegexRel.SourceRelation.Checked.WalkBudget.suffix_frame
#check RegexRel.SourceRelation.Checked.WalkBudget.witness
#check RegexRel.SourceRelation.Checked.WalkBudget.seed
#check RegexRel.SourceRelation.Checked.WalkBudget.expansion
#check RegexRel.SourceRelation.Checked.WalkBudget.trace_run
#check RegexRel.SourceRelation.Checked.WalkBudget.finish
#check RegexRel.SourceRelation.Checked.WalkBudget.covered
#check RegexRel.SourceRelation.Checked.WalkBudget.signed

-- ZIP 29 · MeteredRoute
#check RegexRel.SourceRelation.Checked.MeteredRoute.quote_iff
#check RegexRel.SourceRelation.Checked.MeteredRoute.permits_iff
#check RegexRel.SourceRelation.Checked.MeteredRoute.tight
#check RegexRel.SourceRelation.Checked.MeteredRoute.split
#check RegexRel.SourceRelation.Checked.MeteredRoute.constructed
#check RegexRel.SourceRelation.Checked.MeteredRoute.published
#check RegexRel.SourceRelation.Checked.MeteredRoute.evidence
#check RegexRel.SourceRelation.Checked.MeteredRoute.bounded

-- ZIP 29 · IntegratedRoute
#check RegexRel.SourceRelation.Checked.IntegratedRoute.prepare_exact
#check RegexRel.SourceRelation.Checked.IntegratedRoute.prepared
#check RegexRel.SourceRelation.Checked.IntegratedRoute.header_start
#check RegexRel.SourceRelation.Checked.IntegratedRoute.plain_start
#check RegexRel.SourceRelation.Checked.IntegratedRoute.no_file
#check RegexRel.SourceRelation.Checked.IntegratedRoute.preflight_iff
#check RegexRel.SourceRelation.Checked.IntegratedRoute.read_iff
#check RegexRel.SourceRelation.Checked.IntegratedRoute.check_iff
#check RegexRel.SourceRelation.Checked.IntegratedRoute.unique
#check RegexRel.SourceRelation.Checked.IntegratedRoute.receivers
#check RegexRel.SourceRelation.Checked.IntegratedRoute.complete
#check RegexRel.SourceRelation.Checked.IntegratedRoute.rejects_header_abort
#check RegexRel.SourceMatch.Trust.IteratedMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.IteratedMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.IteratedMatch.execute_exact
#check RegexRel.SourceMatch.Trust.IteratedMatch.public_eq
#check RegexRel.SourceMatch.Trust.IteratedMatch.complete
#check RegexRel.SourceMatch.Trust.IteratedMatch.early

-- ZIP 29 · EscapeRoute
#check RegexRel.SourceMatch.Trust.EscapeRoute.run_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.failure_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.literal_payload_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.escaped_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.inspect_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.left_failure_first
#check RegexRel.SourceMatch.Trust.EscapeRoute.incomplete_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.walk_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.escape_node_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.all_depths
#check RegexRel.SourceMatch.Trust.EscapeRoute.substitute
#check RegexRel.SourceMatch.Trust.EscapeRoute.parse_exact
#check RegexRel.SourceMatch.Trust.EscapeRoute.read_exact

-- ZIP 29 · ConstructorRoute
#check RegexRel.SourceMatch.Trust.ConstructorRoute.interval_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.singleton_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.literal_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.clone_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.node_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.build_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.from_expr_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.load_parts
#check RegexRel.SourceMatch.Trust.ConstructorRoute.compile_tree_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.pair_exact
#check RegexRel.SourceMatch.Trust.ConstructorRoute.admitted_pair
#check RegexRel.SourceMatch.Trust.ConstructorRoute.charged_cuts

-- ZIP 29 · OriginalValidation
#check RegexRel.SourceRelation.Checked.OriginalValidation.member_exact
#check RegexRel.SourceRelation.Checked.OriginalValidation.member_observed
#check RegexRel.SourceRelation.Checked.OriginalValidation.execute_exact
#check RegexRel.SourceRelation.Checked.OriginalValidation.validate_exact
#check RegexRel.SourceRelation.Checked.OriginalValidation.classified
#check RegexRel.SourceRelation.Checked.OriginalValidation.invalid_word_return
#check RegexRel.SourceRelation.Checked.OriginalValidation.unary_calls
#check RegexRel.SourceRelation.Checked.OriginalValidation.pair_calls
#check RegexRel.SourceRelation.Checked.OriginalValidation.validate_run_projects
#check RegexRel.SourceRelation.Checked.OriginalValidation.analyze_exact
#check RegexRel.SourceRelation.Checked.OriginalValidation.direct_exact
#check RegexRel.SourceRelation.Checked.OriginalValidation.qualified

-- ZIP 29 · ReconstructionRoute
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.gather_exact
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.suffix_head
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.found_at
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.extract_exact
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.draft_ignores_found_payload
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.draft_exact
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.finish_exact
#check RegexRel.SourceRelation.Checked.ReconstructionRoute.qualified_report

-- ZIP 29 · ResidualCheck
#check RegexRel.SourceMatch.Resource.ResidualCheck.actual_iterations
#check RegexRel.SourceMatch.Resource.ResidualCheck.fits_iff
#check RegexRel.SourceMatch.Resource.ResidualCheck.estimated
#check RegexRel.SourceMatch.Resource.ResidualCheck.prechecked
#check RegexRel.SourceMatch.Resource.ResidualCheck.derivative_iterations
#check RegexRel.SourceMatch.Resource.ResidualCheck.partial_iterations
#check RegexRel.SourceMatch.Resource.ResidualCheck.checked

-- ZIP 29 · PublicationRoute
#check RegexRel.SourceRelation.Checked.PublicationRoute.expanded_args_iff
#check RegexRel.SourceRelation.Checked.PublicationRoute.expansion_input
#check RegexRel.SourceRelation.Checked.PublicationRoute.start_projection
#check RegexRel.SourceRelation.Checked.PublicationRoute.publication
#check RegexRel.SourceRelation.Checked.PublicationRoute.complete
#check RegexRel.SourceRelation.Checked.PublicationRoute.observed

-- ZIP 29 · ReceiptDetail
#check RegexRel.SourceRelation.Checked.ReceiptDetail.expired_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.capacity_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.first_late
#check RegexRel.SourceRelation.Checked.ReceiptDetail.pending_key
#check RegexRel.SourceRelation.Checked.ReceiptDetail.decision_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.stopped_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.total
#check RegexRel.SourceRelation.Checked.ReceiptDetail.exclusive
#check RegexRel.SourceRelation.Checked.ReceiptDetail.draft_eq
#check RegexRel.SourceRelation.Checked.ReceiptDetail.accepted_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.check_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.certified
#check RegexRel.SourceRelation.Checked.ReceiptDetail.supports_iff
#check RegexRel.SourceRelation.Checked.ReceiptDetail.complete

-- ZIP 29 · CheckedExecution
#check RegexRel.SourceRelation.Checked.CheckedExecution.operand_exact
#check RegexRel.SourceRelation.Checked.CheckedExecution.build_exact
#check RegexRel.SourceRelation.Checked.CheckedExecution.substitute
#check RegexRel.SourceRelation.Checked.CheckedExecution.prepare_exact
#check RegexRel.SourceRelation.Checked.CheckedExecution.preflight_exact
#check RegexRel.SourceRelation.Checked.CheckedExecution.prepared
#check RegexRel.SourceRelation.Checked.CheckedExecution.execution
#check RegexRel.SourceRelation.Checked.CheckedExecution.check_exact
#check RegexRel.SourceRelation.Checked.CheckedExecution.complete
#check RegexRel.SourceRelation.Checked.CheckedExecution.unique
#check RegexRel.SourceRelation.Checked.CheckedExecution.benchmark_iff
#check RegexRel.SourceRelation.Checked.CheckedExecution.delivered
#check RegexRel.SourceMatch.Trust.ConstructorMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.ConstructorMatch.execute_exact
#check RegexRel.SourceMatch.Trust.ConstructorMatch.public_eq
#check RegexRel.SourceMatch.Trust.ConstructorMatch.complete
#check RegexRel.SourceMatch.Trust.ConstructorMatch.early

-- ZIP 30 · FrontendBlocks
#check RegexRel.SourceMatch.Resource.FrontendBlocks.Meter.retained_payload
#check RegexRel.SourceMatch.Resource.FrontendBlocks.project_layer
#check RegexRel.SourceMatch.Resource.FrontendBlocks.project_measure
#check RegexRel.SourceMatch.Resource.FrontendBlocks.project_pair
#check RegexRel.SourceMatch.Resource.FrontendBlocks.Meter.cut_count
#check RegexRel.SourceMatch.Resource.FrontendBlocks.Meter.retained_count
#check RegexRel.SourceMatch.Resource.FrontendBlocks.built_of_metered
#check RegexRel.SourceMatch.Resource.FrontendBlocks.constructed
#check RegexRel.SourceMatch.Resource.FrontendBlocks.bounded
#check RegexRel.SourceMatch.Resource.FrontendBlocks.block_words

-- ZIP 30 · ResidualWorkspace
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.stack_boundaries
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.derivative_construct_at_window
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.derivative_window
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.canonical_sort
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.derivative_sort
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.prechecked
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.scale_of_heap
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.derivative_iterations
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.partial_iterations
#check RegexRel.SourceMatch.Resource.ResidualWorkspace.checked

-- ZIP 30 · ResidualRoutes
#check RegexRel.SourceMatch.Resource.ResidualRoutes.fits_iff
#check RegexRel.SourceMatch.Resource.ResidualRoutes.base_room
#check RegexRel.SourceMatch.Resource.ResidualRoutes.worker_room
#check RegexRel.SourceMatch.Resource.ResidualRoutes.estimated
#check RegexRel.SourceMatch.Resource.ResidualRoutes.prechecked
#check RegexRel.SourceMatch.Resource.ResidualRoutes.plan_none
#check RegexRel.SourceMatch.Resource.ResidualRoutes.selected_iff
#check RegexRel.SourceMatch.Resource.ResidualRoutes.estimate_inner
#check RegexRel.SourceMatch.Resource.ResidualRoutes.representative
#check RegexRel.SourceMatch.Resource.ResidualRoutes.matrix_counts
#check RegexRel.SourceMatch.Resource.ResidualRoutes.live_with_worker
#check RegexRel.SourceMatch.Resource.ResidualRoutes.process

-- ZIP 30 · SearchBlocks
#check RegexRel.SourceMatch.Resource.SearchBlocks.reserve_le
#check RegexRel.SourceMatch.Resource.SearchBlocks.key_count
#check RegexRel.SourceMatch.Resource.SearchBlocks.fixed_count
#check RegexRel.SourceMatch.Resource.SearchBlocks.expansion
#check RegexRel.SourceMatch.Resource.SearchBlocks.head
#check RegexRel.SourceMatch.Resource.SearchBlocks.witness
#check RegexRel.SourceMatch.Resource.SearchBlocks.finish
#check RegexRel.SourceMatch.Resource.SearchBlocks.covered
#check RegexRel.SourceMatch.Resource.SearchBlocks.check_iff
#check RegexRel.SourceMatch.Resource.SearchBlocks.check_minimum
#check RegexRel.SourceMatch.Resource.SearchBlocks.signed
#check RegexRel.SourceMatch.Resource.SearchBlocks.checked_run

-- ZIP 30 · ScalarRoute
#check RegexRel.SourceMatch.Trust.ScalarRoute.decodeAt_encoded
#check RegexRel.SourceMatch.Trust.ScalarRoute.read_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.cursor_bounds
#check RegexRel.SourceMatch.Trust.ScalarRoute.next_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.loop_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.execute_bytes_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.checked_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.replay_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.analyze_prepared_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.member_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.validate_trace_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.validate_exact
#check RegexRel.SourceMatch.Trust.ScalarRoute.classified
#check RegexRel.SourceMatch.Trust.ScalarRoute.pair_calls

-- ZIP 30 · ShorthandRoute
#check RegexRel.SourceMatch.Trust.ShorthandRoute.universe_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.complement_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.run_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.run_policy_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.checked_set_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.escape_node_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.lower_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.lower_checked_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.finish_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.ranges_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.class_node_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.all_depths
#check RegexRel.SourceMatch.Trust.ShorthandRoute.recurse_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.substitute
#check RegexRel.SourceMatch.Trust.ShorthandRoute.parse_exact
#check RegexRel.SourceMatch.Trust.ShorthandRoute.read_exact

-- ZIP 30 · ClassCompilation
#check RegexRel.SourceMatch.Trust.ClassCompilation.accumulate_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.publish_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.execute_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.finish_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.ranges_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.class_node_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.all_depths
#check RegexRel.SourceMatch.Trust.ClassCompilation.recurse_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.substitute
#check RegexRel.SourceMatch.Trust.ClassCompilation.parse_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.read_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.preparation_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.parse_pair_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.preparation_pair_exact
#check RegexRel.SourceMatch.Trust.ClassCompilation.left_failure
#check RegexRel.SourceMatch.Trust.ClassCompilation.right_failure

-- ZIP 30 · DecodedMatch
#check RegexRel.SourceMatch.Trust.DecodedMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.DecodedMatch.drive_exact
#check RegexRel.SourceMatch.Trust.DecodedMatch.worker_exact
#check RegexRel.SourceMatch.Trust.DecodedMatch.analyze_prepared_exact
#check RegexRel.SourceMatch.Trust.DecodedMatch.execute_exact
#check RegexRel.SourceMatch.Trust.DecodedMatch.public_eq
#check RegexRel.SourceMatch.Trust.DecodedMatch.complete
#check RegexRel.SourceMatch.Trust.DecodedMatch.early

-- ZIP 30 · DiagnosticRoute
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.text_invalid
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.invalid_file
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.selected_replacement
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.selected_direct
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.invalid_launch
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.paired_launch
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.no_command_exact
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.no_command_seen
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.paired_no_command
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.missing_selected
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.paired_missing
#check RegexRel.SourceRelation.Checked.DiagnosticRoute.publication_observed

-- ZIP 30 · DispatchRoute
#check RegexRel.SourceRelation.Checked.DispatchRoute.express_exact
#check RegexRel.SourceRelation.Checked.DispatchRoute.used_slots
#check RegexRel.SourceRelation.Checked.DispatchRoute.resolve_exact
#check RegexRel.SourceRelation.Checked.DispatchRoute.finish_exact
#check RegexRel.SourceRelation.Checked.DispatchRoute.body_exact
#check RegexRel.SourceRelation.Checked.DispatchRoute.run_exact
#check RegexRel.SourceRelation.Checked.DispatchRoute.observe_qualified
#check RegexRel.SourceRelation.Checked.DispatchRoute.all_commands

-- ZIP 30 · FailureDispatch
#check RegexRel.SourceRelation.Checked.FailureDispatch.unsupported_exact
#check RegexRel.SourceRelation.Checked.FailureDispatch.explain_exact
#check RegexRel.SourceRelation.Checked.FailureDispatch.run_exact
#check RegexRel.SourceRelation.Checked.FailureDispatch.rejectDraft_exact

-- ZIP 30 · PairedOutput
#check RegexRel.SourceRelation.Checked.PairedOutput.changed_iff
#check RegexRel.SourceRelation.Checked.PairedOutput.agrees_iff
#check RegexRel.SourceRelation.Checked.PairedOutput.same_exit
#check RegexRel.SourceRelation.Checked.PairedOutput.old_packet
#check RegexRel.SourceRelation.Checked.PairedOutput.guarded_packet

-- ZIP 30 · PinTransport
#check RegexRel.SourceRelation.Checked.PinTransport.size
#check RegexRel.SourceRelation.Checked.PinTransport.distinct
#check RegexRel.SourceRelation.Checked.PinTransport.fits_iff
#check RegexRel.SourceRelation.Checked.PinTransport.forward
#check RegexRel.SourceRelation.Checked.PinTransport.backward
#check RegexRel.SourceRelation.Checked.PinTransport.replay_iff
#check RegexRel.SourceRelation.Checked.PinTransport.guarded_iff
#check RegexRel.SourceRelation.Checked.PinTransport.roundtrip
#check RegexRel.SourceRelation.Checked.PinTransport.exact_growth
#check RegexRel.SourceRelation.Checked.PinTransport.reject_stale

-- ZIP 30 · PairedReceipt
#check RegexRel.SourceRelation.Checked.PairedReceipt.inspect_iff
#check RegexRel.SourceRelation.Checked.PairedReceipt.candidate
#check RegexRel.SourceRelation.Checked.PairedReceipt.transport
#check RegexRel.SourceRelation.Checked.PairedReceipt.difference
#check RegexRel.SourceRelation.Checked.PairedReceipt.check_iff
#check RegexRel.SourceRelation.Checked.PairedReceipt.guarded_check
#check RegexRel.SourceRelation.Checked.PairedReceipt.original_run
#check RegexRel.SourceRelation.Checked.PairedReceipt.original_process
#check RegexRel.SourceRelation.Checked.PairedReceipt.guarded_process

-- ZIP 30 · StartupEvidence
#check RegexRel.SourceRelation.Checked.StartupEvidence.parse_missing_iff
#check RegexRel.SourceRelation.Checked.StartupEvidence.startup_exact
#check RegexRel.SourceRelation.Checked.StartupEvidence.selected_frontend
#check RegexRel.SourceRelation.Checked.StartupEvidence.check_iff
#check RegexRel.SourceRelation.Checked.StartupEvidence.selected_no_file
#check RegexRel.SourceRelation.Checked.StartupEvidence.check_no_file
#check RegexRel.SourceRelation.Checked.StartupEvidence.unique
#check RegexRel.SourceRelation.Checked.StartupEvidence.benchmark_excludes_receipt
#check RegexRel.SourceRelation.Checked.StartupEvidence.frontend_excludes_receipt
#check RegexRel.SourceRelation.Checked.StartupEvidence.frontend_excludes_header_receipt

-- ZIP 30 · VerifiedRoute
#check RegexRel.SourceRelation.Checked.VerifiedRoute.prepare_exact
#check RegexRel.SourceRelation.Checked.VerifiedRoute.preflight_iff
#check RegexRel.SourceRelation.Checked.VerifiedRoute.check_iff
#check RegexRel.SourceRelation.Checked.VerifiedRoute.produce_exact
#check RegexRel.SourceRelation.Checked.VerifiedRoute.executed
#check RegexRel.SourceRelation.Checked.VerifiedRoute.complete
#check RegexRel.SourceRelation.Checked.VerifiedRoute.unique
#check RegexRel.SourceRelation.Checked.VerifiedRoute.reciprocal
#check RegexRel.SourceRelation.Checked.VerifiedRoute.observations
#check RegexRel.SourceRelation.Checked.VerifiedRoute.reject_extra

-- ZIP 30 · ClassMatch
#check RegexRel.SourceMatch.Trust.ClassMatch.Normalization.join_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.Normalization.loop_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.Normalization.run_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.domain_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.publish_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.class_execution_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.normalized_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.lower_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.finish_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.ranges_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.class_node_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.layer_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.recurse_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.parse_substitute
#check RegexRel.SourceMatch.Trust.ClassMatch.parse_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.execute_exact
#check RegexRel.SourceMatch.Trust.ClassMatch.public_eq
#check RegexRel.SourceMatch.Trust.ClassMatch.complete
#check RegexRel.SourceMatch.Trust.ClassMatch.early

-- ZIP 30 · JoinedBlocks
#check RegexRel.SourceMatch.Resource.JoinedBlocks.permits_iff
#check RegexRel.SourceMatch.Resource.JoinedBlocks.heap_le
#check RegexRel.SourceMatch.Resource.JoinedBlocks.tight
#check RegexRel.SourceMatch.Resource.JoinedBlocks.rooms
#check RegexRel.SourceMatch.Resource.JoinedBlocks.constructed
#check RegexRel.SourceMatch.Resource.JoinedBlocks.walked
#check RegexRel.SourceMatch.Resource.JoinedBlocks.frontend_words
#check RegexRel.SourceMatch.Resource.JoinedBlocks.search_words
#check RegexRel.SourceMatch.Resource.JoinedBlocks.phase_paid
#check RegexRel.SourceMatch.Resource.JoinedBlocks.bounded
#check RegexRel.SourceMatch.Resource.JoinedBlocks.verify_iff
#check RegexRel.SourceMatch.Resource.JoinedBlocks.verify_sound
#check RegexRel.SourceMatch.Resource.JoinedBlocks.preflight_iff
#check RegexRel.SourceMatch.Resource.JoinedBlocks.checked

-- ZIP 30 · ResidualLayout
#check RegexRel.SourceMatch.Resource.ResidualLayout.buckets_multiple
#check RegexRel.SourceMatch.Resource.ResidualLayout.control_aligned
#check RegexRel.SourceMatch.Resource.ResidualLayout.offset_exact
#check RegexRel.SourceMatch.Resource.ResidualLayout.table_exact
#check RegexRel.SourceMatch.Resource.ResidualLayout.table_saves_padding
#check RegexRel.SourceMatch.Resource.ResidualLayout.table_le_prior
#check RegexRel.SourceMatch.Resource.ResidualLayout.table_region
#check RegexRel.SourceMatch.Resource.ResidualLayout.site_stride
#check RegexRel.SourceMatch.Resource.ResidualLayout.slots_mono
#check RegexRel.SourceMatch.Resource.ResidualLayout.table_mono
#check RegexRel.SourceMatch.Resource.ResidualLayout.site_mono
#check RegexRel.SourceMatch.Resource.ResidualLayout.resident_bound
#check RegexRel.SourceMatch.Resource.ResidualLayout.extra_bound
#check RegexRel.SourceMatch.Resource.ResidualLayout.relocation_bound
#check RegexRel.SourceMatch.Resource.ResidualLayout.reserve_le_previous
#check RegexRel.SourceMatch.Resource.ResidualLayout.ceiling_le_prior
#check RegexRel.SourceMatch.Resource.ResidualLayout.worker_regions
#check RegexRel.SourceMatch.Resource.ResidualLayout.write_regions
#check RegexRel.SourceMatch.Resource.ResidualLayout.visitor_replay
#check RegexRel.SourceMatch.Resource.ResidualLayout.input_width_gap
#check RegexRel.SourceMatch.Resource.ResidualLayout.input_slots
#check RegexRel.SourceMatch.Resource.ResidualLayout.scratch_signed
#check RegexRel.SourceMatch.Resource.ResidualLayout.sorted_regions
#check RegexRel.SourceMatch.Resource.ResidualLayout.derivative_sort_regions
#check RegexRel.SourceMatch.Resource.ResidualLayout.partial_sort_regions
#check RegexRel.SourceMatch.Resource.ResidualLayout.collection_cuts
#check RegexRel.SourceMatch.Resource.ResidualLayout.checked

-- ZIP 30 · WitnessBytes
#check RegexRel.SourceRelation.Checked.WitnessBytes.emit_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.append_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.collect_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.materialize_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.extract_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.found_bytes_iff
#check RegexRel.SourceRelation.Checked.WitnessBytes.found_bytes
#check RegexRel.SourceRelation.Checked.WitnessBytes.draft_ignores_found_payload
#check RegexRel.SourceRelation.Checked.WitnessBytes.draft_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.validate_exact
#check RegexRel.SourceRelation.Checked.WitnessBytes.found_classified
#check RegexRel.SourceRelation.Checked.WitnessBytes.qualified_report

-- ZIP 30 · ReportLanguages
#check RegexRel.SourceRelation.Checked.ReportLanguages.from_session
#check RegexRel.SourceRelation.Checked.ReportLanguages.accepted

-- ZIP 30 · ExpandedReceipt
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.select_iff
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.raw_tokens
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.paired_selection
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.check_iff
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.complete
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.expansion_excludes_receipt
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.different_origin
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.config_excludes_receipt
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.original_body
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.original_publication
#check RegexRel.SourceRelation.Checked.ExpandedReceipt.delivered

-- ZIP 31 · SetPrimitive
#check RegexRel.SourceMatch.Trust.SetPrimitive.intersect_exact
#check RegexRel.SourceMatch.Trust.SetPrimitive.subtract_exact
#check RegexRel.SourceMatch.Trust.SetPrimitive.no_overflow_step
#check RegexRel.SourceMatch.Trust.SetPrimitive.cut_succeeds

-- ZIP 31 · CharsetMatch
#check RegexRel.SourceMatch.Trust.CharsetMatch.complement_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.produce_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.shorthand_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.publish_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.publish_captured
#check RegexRel.SourceMatch.Trust.CharsetMatch.published_membership
#check RegexRel.SourceMatch.Trust.CharsetMatch.class_execution_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.escape_node_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.lower_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.ranges_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.class_node_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.recurse_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.parse_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.execute_exact
#check RegexRel.SourceMatch.Trust.CharsetMatch.public_eq
#check RegexRel.SourceMatch.Trust.CharsetMatch.complete
#check RegexRel.SourceMatch.Trust.CharsetMatch.early
#check RegexRel.SourceMatch.Trust.CharsetMatch.execute_class_admitted
#check RegexRel.SourceMatch.Trust.CharsetMatch.finish_scanned
#check RegexRel.SourceMatch.Trust.CharsetMatch.ranges_scanned

-- ZIP 31 · CharsetRelation
#check RegexRel.SourceMatch.Trust.CharsetRelation.read_exact
#check RegexRel.SourceMatch.Trust.CharsetRelation.prepare_exact
#check RegexRel.SourceMatch.Trust.CharsetRelation.preflight_exact
#check RegexRel.SourceMatch.Trust.CharsetRelation.prepared
#check RegexRel.SourceMatch.Trust.CharsetRelation.check_exact
#check RegexRel.SourceMatch.Trust.CharsetRelation.produce_exact
#check RegexRel.SourceMatch.Trust.CharsetRelation.accepted

-- ZIP 31 · ParserCleanup
#check RegexRel.SourceMatch.Trust.ParserCleanup.decode_exact
#check RegexRel.SourceMatch.Trust.ParserCleanup.success
#check RegexRel.SourceMatch.Trust.ParserCleanup.grammar_failure
#check RegexRel.SourceMatch.Trust.ParserCleanup.parsed_failure
#check RegexRel.SourceMatch.Trust.ParserCleanup.move_disables_drop
#check RegexRel.SourceMatch.Trust.ParserCleanup.cursor_cannot_drop_twice
#check RegexRel.SourceMatch.Trust.ParserCleanup.inner_exact
#check RegexRel.SourceMatch.Trust.ParserCleanup.parse_exact
#check RegexRel.SourceMatch.Trust.ParserCleanup.prepare_exact
#check RegexRel.SourceMatch.Trust.ParserCleanup.execute_exact
#check RegexRel.SourceMatch.Trust.ParserCleanup.public_eq

-- ZIP 31 · ArenaOwnership
#check RegexRel.SourceMatch.Trust.ArenaOwnership.taken_unavailable
#check RegexRel.SourceMatch.Trust.ArenaOwnership.state_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.atom_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.node_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.build_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.publish_owned
#check RegexRel.SourceMatch.Trust.ArenaOwnership.from_expr_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.prepare_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.execute_exact
#check RegexRel.SourceMatch.Trust.ArenaOwnership.public_eq

-- ZIP 31 · MatchCleanup
#check RegexRel.SourceMatch.Trust.MatchCleanup.moved_report
#check RegexRel.SourceMatch.Trust.MatchCleanup.failed_validation
#check RegexRel.SourceMatch.Trust.MatchCleanup.moved_report_unavailable
#check RegexRel.SourceMatch.Trust.MatchCleanup.missing_report_refuses_failure
#check RegexRel.SourceMatch.Trust.MatchCleanup.finish_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.analyzed_not_frontend
#check RegexRel.SourceMatch.Trust.MatchCleanup.execute_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.public_eq
#check RegexRel.SourceMatch.Trust.MatchCleanup.decode_witness_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.replacement_moves_and_drops
#check RegexRel.SourceMatch.Trust.MatchCleanup.replacement_cannot_overwrite_live
#check RegexRel.SourceMatch.Trust.MatchCleanup.replacement_cannot_reuse_temp
#check RegexRel.SourceMatch.Trust.MatchCleanup.finish_witness_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.validate_witness_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.agreed_releases
#check RegexRel.SourceMatch.Trust.MatchCleanup.disagree_retains
#check RegexRel.SourceMatch.Trust.MatchCleanup.analyze_payload_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.execute_payload_exact
#check RegexRel.SourceMatch.Trust.MatchCleanup.public_payload_eq

-- ZIP 31 · ForwardRows
#check RegexRel.SourceMatch.Resource.ForwardRows.cuts_reachable
#check RegexRel.SourceMatch.Resource.ForwardRows.prefix_history
#check RegexRel.SourceMatch.Resource.ForwardRows.driver_history
#check RegexRel.SourceMatch.Resource.ForwardRows.threshold_iff
#check RegexRel.SourceMatch.Resource.ForwardRows.check_iff
#check RegexRel.SourceMatch.Resource.ForwardRows.tight
#check RegexRel.SourceMatch.Resource.ForwardRows.signed
#check RegexRel.SourceMatch.Resource.ForwardRows.row_bound
#check RegexRel.SourceMatch.Resource.ForwardRows.retained_cut
#check RegexRel.SourceMatch.Resource.ForwardRows.threshold_le_reserve
#check RegexRel.SourceMatch.Resource.ForwardRows.certificate
#check RegexRel.SourceMatch.Resource.ForwardRows.packet_rows
#check RegexRel.SourceMatch.Resource.ForwardRows.paired_rows

-- ZIP 31 · ForwardRowRoute
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.high_water
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.seeded_water
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.bounded
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.verify_sound
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.StoreStep.lengths_eq
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.concrete_cuts
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.StoreCuts.project
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.StoreCuts.last_mem
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.StoreCuts.first_mem
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.StoreCuts.terminal_max
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.StoreCuts.maxima
#check RegexRel.SourceMatch.Resource.ForwardRowRoute.Covered.concrete_rows

-- ZIP 31 · ResidualDrain
#check RegexRel.SourceMatch.Resource.ResidualDrain.schedule_bound
#check RegexRel.SourceMatch.Resource.ResidualDrain.capacity_fits
#check RegexRel.SourceMatch.Resource.ResidualDrain.capacity_padding
#check RegexRel.SourceMatch.Resource.ResidualDrain.live_bound
#check RegexRel.SourceMatch.Resource.ResidualDrain.prefix_checked
#check RegexRel.SourceMatch.Resource.ResidualDrain.completion

-- ZIP 31 · ResidualDrainRoutes
#check RegexRel.SourceMatch.Resource.ResidualDrainRoutes.fit_iff
#check RegexRel.SourceMatch.Resource.ResidualDrainRoutes.estimated
#check RegexRel.SourceMatch.Resource.ResidualDrainRoutes.prechecked
#check RegexRel.SourceMatch.Resource.ResidualDrainRoutes.certified
#check RegexRel.SourceMatch.Resource.ResidualDrainRoutes.live_with_drain
#check RegexRel.SourceMatch.Resource.ResidualDrainRoutes.process

-- ZIP 31 · ResidualIterator
#check RegexRel.SourceMatch.Resource.ResidualIterator.extend_exact
#check RegexRel.SourceMatch.Resource.ResidualIterator.trace_shape
#check RegexRel.SourceMatch.Resource.ResidualIterator.collect_exact
#check RegexRel.SourceMatch.Resource.ResidualIterator.event_charged
#check RegexRel.SourceMatch.Resource.ResidualIterator.collector_peak_attained
#check RegexRel.SourceMatch.Resource.ResidualIterator.recorded
#check RegexRel.SourceMatch.Resource.ResidualIterator.certified
#check RegexRel.SourceMatch.Resource.ResidualIterator.process
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.schedule_bound
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.batches_exact
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.grow_limit
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.flat_trace
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.flat_storage
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.dedup_insert_fits
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.finish_exact
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.live_bound
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.raw_width
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.finished_site
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.certified
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.checked
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.price_bound
#check RegexRel.SourceMatch.Resource.ResidualIterator.DerivativeAlt.admitted

-- ZIP 31 · CallerReport
#check RegexRel.SourceRelation.Checked.CallerReport.report_exact
#check RegexRel.SourceRelation.Checked.CallerReport.input_exact
#check RegexRel.SourceRelation.Checked.CallerReport.early_exact
#check RegexRel.SourceRelation.Checked.CallerReport.parse_fits
#check RegexRel.SourceRelation.Checked.CallerReport.run_early_exact
#check RegexRel.SourceRelation.Checked.CallerReport.planned_early

-- ZIP 31 · OutcomeReport
#check RegexRel.SourceRelation.Checked.OutcomeReport.witness_exact
#check RegexRel.SourceRelation.Checked.OutcomeReport.worker_witness
#check RegexRel.SourceRelation.Checked.OutcomeReport.report_exact
#check RegexRel.SourceRelation.Checked.OutcomeReport.accepted

-- ZIP 31 · ReportReturn
#check RegexRel.SourceRelation.Checked.ReportReturn.run_exact
#check RegexRel.SourceRelation.Checked.ReportReturn.bypass_exact
#check RegexRel.SourceRelation.Checked.ReportReturn.internal_exact
#check RegexRel.SourceRelation.Checked.ReportReturn.write_exact
#check RegexRel.SourceRelation.Checked.ReportReturn.replayed_return
#check RegexRel.SourceRelation.Checked.ReportReturn.rejected_return
#check RegexRel.SourceRelation.Checked.ReportReturn.measured_witness
#check RegexRel.SourceRelation.Checked.ReportReturn.validate_return_stable
#check RegexRel.SourceRelation.Checked.ReportReturn.observed_clock_run
#check RegexRel.SourceRelation.Checked.ReportReturn.measured_exact
#check RegexRel.SourceRelation.Checked.ReportReturn.accepted

-- ZIP 31 · ConfigReceipt
#check RegexRel.SourceRelation.Checked.ConfigReceipt.calls_prefix
#check RegexRel.SourceRelation.Checked.ConfigReceipt.read_text_iff
#check RegexRel.SourceRelation.Checked.ConfigReceipt.invalid_explicit_load
#check RegexRel.SourceRelation.Checked.ConfigReceipt.invalid_local_load
#check RegexRel.SourceRelation.Checked.ConfigReceipt.invalid_startup
#check RegexRel.SourceRelation.Checked.ConfigReceipt.expanded_iff
#check RegexRel.SourceRelation.Checked.ConfigReceipt.invalid_excludes_expanded
#check RegexRel.SourceRelation.Checked.ConfigReceipt.early_iff
#check RegexRel.SourceRelation.Checked.ConfigReceipt.early_no_file

-- ZIP 31 · SyntaxStartup
#check RegexRel.SourceRelation.Checked.SyntaxStartup.same_frame
#check RegexRel.SourceRelation.Checked.SyntaxStartup.run_exact
#check RegexRel.SourceRelation.Checked.SyntaxStartup.paired_run
#check RegexRel.SourceRelation.Checked.SyntaxStartup.parse_iff
#check RegexRel.SourceRelation.Checked.SyntaxStartup.paired_observe
#check RegexRel.SourceRelation.Checked.SyntaxStartup.accepted
#check RegexRel.SourceRelation.Checked.SyntaxStartup.complete

-- ZIP 31 · InlineFlags
#check RegexRel.SourceRelation.Checked.InlineFlags.normalize_suffix
#check RegexRel.SourceRelation.Checked.InlineFlags.admit_iff
#check RegexRel.SourceRelation.Checked.InlineFlags.check_iff
#check RegexRel.SourceRelation.Checked.InlineFlags.delivered
#check RegexRel.SourceRelation.Checked.InlineFlags.direct_iff
#check RegexRel.SourceRelation.Checked.InlineFlags.ordinary_iff
#check RegexRel.SourceRelation.Checked.InlineFlags.direct_start
#check RegexRel.SourceRelation.Checked.InlineFlags.ordinary_delivered
#check RegexRel.SourceRelation.Checked.InlineFlags.ordinary_config_refusal

-- ZIP 31 · WritePair
#check RegexRel.SourceRelation.Checked.WritePair.visible_iff
#check RegexRel.SourceRelation.Checked.WritePair.play
#check RegexRel.SourceRelation.Checked.WritePair.aborted
#check RegexRel.SourceRelation.Checked.WritePair.first_iff
#check RegexRel.SourceRelation.Checked.WritePair.first_unique
#check RegexRel.SourceRelation.Checked.WritePair.visible_change
#check RegexRel.SourceRelation.Checked.WritePair.compare
#check RegexRel.SourceRelation.Checked.WritePair.locality
#check RegexRel.SourceRelation.Checked.WritePair.local_result
#check RegexRel.SourceRelation.Checked.WritePair.previous_local
#check RegexRel.SourceRelation.Checked.WritePair.guarded_local
#check RegexRel.SourceRelation.Checked.WritePair.reject_body
#check RegexRel.SourceRelation.Checked.WritePair.stops_iff

-- ZIP 31 · InterruptedRoute
#check RegexRel.SourceRelation.Checked.InterruptedRoute.inspect_iff
#check RegexRel.SourceRelation.Checked.InterruptedRoute.check_iff
#check RegexRel.SourceRelation.Checked.InterruptedRoute.stopped_iff
#check RegexRel.SourceRelation.Checked.InterruptedRoute.interrupted
#check RegexRel.SourceRelation.Checked.InterruptedRoute.source_io
#check RegexRel.SourceRelation.Checked.InterruptedRoute.executions

-- ZIP 31 · InterruptedEvidence
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.candidate
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.variation
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.tight
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.observations
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.unique
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.reverse_iff
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.reciprocal
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.reschedule
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.reject_extra
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.complete
#check RegexRel.SourceRelation.Checked.InterruptedEvidence.returned

-- ZIP 31 · InterruptedProcess
#check RegexRel.SourceRelation.Checked.InterruptedProcess.read_exact
#check RegexRel.SourceRelation.Checked.InterruptedProcess.complete
#check RegexRel.SourceRelation.Checked.InterruptedProcess.signal
#check RegexRel.SourceRelation.Checked.InterruptedProcess.report_iff
#check RegexRel.SourceRelation.Checked.InterruptedProcess.header_iff
#check RegexRel.SourceRelation.Checked.InterruptedProcess.header_fault
#check RegexRel.SourceRelation.Checked.InterruptedProcess.report_bound
#check RegexRel.SourceRelation.Checked.InterruptedProcess.device_iff
#check RegexRel.SourceRelation.Checked.InterruptedProcess.device_sound
#check RegexRel.SourceRelation.Checked.InterruptedProcess.device_change

-- ZIP 32 · DerivativeOperands
#check RegexRel.SourceMatch.Resource.DerivativeOperands.call_schedule_iff
#check RegexRel.SourceMatch.Resource.DerivativeOperands.call_scheduled
#check RegexRel.SourceMatch.Resource.DerivativeOperands.call_charge
#check RegexRel.SourceMatch.Resource.DerivativeOperands.path_frame
#check RegexRel.SourceMatch.Resource.DerivativeOperands.scheduled
#check RegexRel.SourceMatch.Resource.DerivativeOperands.path_charge
#check RegexRel.SourceMatch.Resource.DerivativeOperands.path_paid
#check RegexRel.SourceMatch.Resource.DerivativeOperands.concat_batches_exact
#check RegexRel.SourceMatch.Resource.DerivativeOperands.concat_windows_sub
#check RegexRel.SourceMatch.Resource.DerivativeOperands.vector_charged
#check RegexRel.SourceMatch.Resource.DerivativeOperands.ceiling_flat
#check RegexRel.SourceMatch.Resource.DerivativeOperands.window_paid

-- ZIP 32 · ForwardRepresentativeStorage
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.numeric_compare
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.raw_words
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.written_le
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.read_before_write
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.request_from_hint
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.References.row_exact
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.collect_history
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.collect_initialized
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.Cut.covered
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.charged_cut
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.groups_exact
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.all_sites
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.walked
#check RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage.verify_sound

-- ZIP 32 · DerivativeProcess
#check RegexRel.SourceMatch.Trust.DerivativeProcess.schedule_in_pin
#check RegexRel.SourceMatch.Trust.DerivativeProcess.schedule_bound
#check RegexRel.SourceMatch.Trust.DerivativeProcess.fits_iff
#check RegexRel.SourceMatch.Trust.DerivativeProcess.base_room
#check RegexRel.SourceMatch.Trust.DerivativeProcess.worker_room
#check RegexRel.SourceMatch.Trust.DerivativeProcess.worker_le_total
#check RegexRel.SourceMatch.Trust.DerivativeProcess.original_stack_room
#check RegexRel.SourceMatch.Trust.DerivativeProcess.prechecked
#check RegexRel.SourceMatch.Trust.DerivativeProcess.estimated
#check RegexRel.SourceMatch.Trust.DerivativeProcess.certified
#check RegexRel.SourceMatch.Trust.DerivativeProcess.live_with_operands
#check RegexRel.SourceMatch.Trust.DerivativeProcess.process

-- ZIP 32 · PublicMatchOwnership
#check RegexRel.SourceMatch.Trust.PublicMatchOwnership.admitted
#check RegexRel.SourceMatch.Trust.PublicMatchOwnership.input_released
#check RegexRel.SourceMatch.Trust.PublicMatchOwnership.input_retained
#check RegexRel.SourceMatch.Trust.PublicMatchOwnership.replacement_requires_drop
#check RegexRel.SourceMatch.Trust.PublicMatchOwnership.report_move_disables_reuse
#check RegexRel.SourceMatch.Trust.PublicMatchOwnership.draft_exact

-- ZIP 32 · RecursiveCleanup
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.decode_exact
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.release_once
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.repeat_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.cat_finish_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.sequence_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.alt_finish_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.branches_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.alternate_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.group_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.all_depths
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.grammar_output
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.parse_exact
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.prepare_exact
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.execute_exact
#check RegexRel.SourceMatch.Trust.RecursiveCleanup.public_eq

-- ZIP 32 · ClassCleanup
#check RegexRel.SourceMatch.Trust.ClassCleanup.decode_exact
#check RegexRel.SourceMatch.Trust.ClassCleanup.reject_base
#check RegexRel.SourceMatch.Trust.ClassCleanup.reject_left
#check RegexRel.SourceMatch.Trust.ClassCleanup.reject_range
#check RegexRel.SourceMatch.Trust.ClassCleanup.commit_unit
#check RegexRel.SourceMatch.Trust.ClassCleanup.commit_range
#check RegexRel.SourceMatch.Trust.ClassCleanup.member_output
#check RegexRel.SourceMatch.Trust.ClassCleanup.member_temporaries
#check RegexRel.SourceMatch.Trust.ClassCleanup.incomplete_temporaries
#check RegexRel.SourceMatch.Trust.ClassCleanup.ranges_output
#check RegexRel.SourceMatch.Trust.ClassCleanup.class_node_output
#check RegexRel.SourceMatch.Trust.ClassCleanup.charset_leaf_output
#check RegexRel.SourceMatch.Trust.ClassCleanup.atom_output
#check RegexRel.SourceMatch.Trust.ClassCleanup.grammar_output

-- ZIP 32 · PublicMatchExecution
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.parse_exit_exact
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.parse_exact
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.prepare_exact
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.prepared_graph
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.analyze_exact
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.execute_exact
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.public_eq
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.complete
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.early
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.early_observation
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.analysis_worker
#check RegexRel.SourceMatch.Trust.PublicMatchExecution.run_worker

-- ZIP 32 · ReceiverSelection
#check RegexRel.SourceRelation.Checked.ReceiverSelection.clone_releases_shared_owner
#check RegexRel.SourceRelation.Checked.ReceiverSelection.exclusive_rejects
#check RegexRel.SourceRelation.Checked.ReceiverSelection.default_no_cell
#check RegexRel.SourceRelation.Checked.ReceiverSelection.resolved_report
#check RegexRel.SourceRelation.Checked.ReceiverSelection.at_report

-- ZIP 32 · ReportContinuation
#check RegexRel.SourceRelation.Checked.ReportContinuation.accepted_report_owner
#check RegexRel.SourceRelation.Checked.ReportContinuation.rejected_report_error
#check RegexRel.SourceRelation.Checked.ReportContinuation.error_cleanup_exact
#check RegexRel.SourceRelation.Checked.ReportContinuation.rejected_caller
#check RegexRel.SourceRelation.Checked.ReportContinuation.rejected_witness
#check RegexRel.SourceRelation.Checked.ReportContinuation.accepted

-- ZIP 32 · RenderContinuation
#check RegexRel.SourceRelation.Checked.RenderContinuation.serializer_residual
#check RegexRel.SourceRelation.Checked.RenderContinuation.first_patch_residual
#check RegexRel.SourceRelation.Checked.RenderContinuation.last_patch_residual
#check RegexRel.SourceRelation.Checked.RenderContinuation.json_ready

-- ZIP 32 · StartupVectors
#check RegexRel.SourceRelation.Checked.StartupVectors.effective_parent_iff
#check RegexRel.SourceRelation.Checked.StartupVectors.canonical_reads
#check RegexRel.SourceRelation.Checked.StartupVectors.flags_read
#check RegexRel.SourceRelation.Checked.StartupVectors.relation_read
#check RegexRel.SourceRelation.Checked.StartupVectors.parse_iff
#check RegexRel.SourceRelation.Checked.StartupVectors.selected_failure
#check RegexRel.SourceRelation.Checked.StartupVectors.bound_exact
#check RegexRel.SourceRelation.Checked.StartupVectors.paired_bind
#check RegexRel.SourceRelation.Checked.StartupVectors.relation_launch
#check RegexRel.SourceRelation.Checked.StartupVectors.relation_check_iff
#check RegexRel.SourceRelation.Checked.StartupVectors.config_blocks_report
#check RegexRel.SourceRelation.Checked.StartupVectors.paired_early_script
#check RegexRel.SourceRelation.Checked.StartupVectors.early_exact
#check RegexRel.SourceRelation.Checked.StartupVectors.paired_early
#check RegexRel.SourceRelation.Checked.StartupVectors.early_relation_refusal
#check RegexRel.SourceRelation.Checked.StartupVectors.early_header_abort

-- ZIP 32 · CommandStart
#check RegexRel.SourceRelation.Checked.CommandStart.decoded
#check RegexRel.SourceRelation.Checked.CommandStart.admit_iff
#check RegexRel.SourceRelation.Checked.CommandStart.run_iff
#check RegexRel.SourceRelation.Checked.CommandStart.proceed_iff
#check RegexRel.SourceRelation.Checked.CommandStart.same_script
#check RegexRel.SourceRelation.Checked.CommandStart.vector_launch
#check RegexRel.SourceRelation.Checked.CommandStart.stopped
#check RegexRel.SourceRelation.Checked.CommandStart.continuation

-- ZIP 32 · CommandReceipt
#check RegexRel.SourceRelation.Checked.CommandReceipt.stop_iff
#check RegexRel.SourceRelation.Checked.CommandReceipt.report_iff
#check RegexRel.SourceRelation.Checked.CommandReceipt.no_report
#check RegexRel.SourceRelation.Checked.CommandReceipt.no_stop
#check RegexRel.SourceRelation.Checked.CommandReceipt.original_trace
#check RegexRel.SourceRelation.Checked.CommandReceipt.guarded_trace
#check RegexRel.SourceRelation.Checked.CommandReceipt.launch_both
#check RegexRel.SourceRelation.Checked.CommandReceipt.report_sound
#check RegexRel.SourceRelation.Checked.CommandReceipt.divergence

-- ZIP 32 · CommandTranscript
#check RegexRel.SourceRelation.Checked.CommandTranscript.predict_iff
#check RegexRel.SourceRelation.Checked.CommandTranscript.recover_iff
#check RegexRel.SourceRelation.Checked.CommandTranscript.unique
#check RegexRel.SourceRelation.Checked.CommandTranscript.verify_iff
#check RegexRel.SourceRelation.Checked.CommandTranscript.transcript_unique
#check RegexRel.SourceRelation.Checked.CommandTranscript.process_stop
#check RegexRel.SourceRelation.Checked.CommandTranscript.process_report

-- ZIP 32 · CommandBudget
#check RegexRel.SourceRelation.Checked.CommandBudget.independent
#check RegexRel.SourceRelation.Checked.CommandBudget.front_peak
#check RegexRel.SourceRelation.Checked.CommandBudget.resize_permits
#check RegexRel.SourceRelation.Checked.CommandBudget.report_budget
#check RegexRel.SourceRelation.Checked.CommandBudget.exact_minimum
#check RegexRel.SourceRelation.Checked.CommandBudget.before_analysis

-- ZIP 32 · CommandDispatch
#check RegexRel.SourceRelation.Checked.CommandDispatch.excludes
#check RegexRel.SourceRelation.Checked.CommandDispatch.no_recovery
#check RegexRel.SourceRelation.Checked.CommandDispatch.main_iff
#check RegexRel.SourceRelation.Checked.CommandDispatch.disjoint
#check RegexRel.SourceRelation.Checked.CommandDispatch.auxiliary_iff
#check RegexRel.SourceRelation.Checked.CommandDispatch.auxiliary_both
#check RegexRel.SourceRelation.Checked.CommandDispatch.validate_iff
#check RegexRel.SourceRelation.Checked.CommandDispatch.main_native
#check RegexRel.SourceRelation.Checked.CommandDispatch.auxiliary_native
#check RegexRel.SourceRelation.Checked.CommandDispatch.unique_native

-- ZIP 32 · CommandWitness
#check RegexRel.SourceRelation.Checked.CommandWitness.from_rows
#check RegexRel.SourceRelation.Checked.CommandWitness.process
#check RegexRel.SourceRelation.Checked.CommandWitness.checked_report

-- ZIP 33
#check RegexRel.SourceMatch.Resource.DerivativeGraphBudget.scratch_mono
#check RegexRel.SourceMatch.Resource.DerivativeGraphBudget.graph_le_input
#check RegexRel.SourceMatch.Resource.DerivativeGraphBudget.validation_le_input
#check RegexRel.SourceMatch.Resource.DerivativeGraphBudget.widths
#check RegexRel.SourceMatch.Resource.DerivativeGraphBudget.payload
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.slice_lower
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.chain_lower
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.References.next_fits
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.row_reserves
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.row_reserve_exact
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.first_allocation
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.reserve_saturation
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.reserve_cuts
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.reserve_words
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.receipt_reserves
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.signed_cut
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.walked
#check RegexRel.SourceMatch.Resource.ForwardHintTrace.verify_sound
#check RegexRel.SourceMatch.Trust.ClassAllocation.decode_exact
#check RegexRel.SourceMatch.Trust.ClassAllocation.accumulate_projects
#check RegexRel.SourceMatch.Trust.ClassAllocation.sufficient
#check RegexRel.SourceMatch.Trust.ClassAllocation.finish_projects
#check RegexRel.SourceMatch.Trust.ClassAllocation.ranges_projects
#check RegexRel.SourceMatch.Trust.ClassAllocation.reserved_merge_prefix
#check RegexRel.SourceMatch.Trust.ClassAllocation.reserve_word
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.plan_refines
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.prechecked
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.estimated
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.cheaper
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.prior_admission
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.live
#check RegexRel.SourceMatch.Trust.DerivativeGraphProcess.process
#check RegexRel.SourceMatch.Trust.PackedArena.epsilon_admitted
#check RegexRel.SourceMatch.Trust.PackedArena.state_canonical
#check RegexRel.SourceMatch.Trust.PackedArena.epsilon_canonical
#check RegexRel.SourceMatch.Trust.PackedArena.transition_canonical
#check RegexRel.SourceMatch.Trust.PackedArena.transition_empty
#check RegexRel.SourceMatch.Trust.PackedArena.replay_canonical
#check RegexRel.SourceMatch.Trust.PackedArena.materialize_canonical
#check RegexRel.SourceMatch.Trust.PackedArena.from_expr_canonical
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.public_program
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.build_exact
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.prepared_graph
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.bound_methods_exact
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.run_exact
#check RegexRel.SourceMatch.Trust.PackedPublicMatch.public_eq
#check RegexRel.SourceMatch.Trust.PackedArena.Graph.unpack_pack
#check RegexRel.SourceMatch.Trust.PackedArena.Graph.pack_unpack
#check RegexRel.SourceMatch.Trust.PackedTraversal.row_at
#check RegexRel.SourceMatch.Trust.PackedTraversal.drain_exact
#check RegexRel.SourceMatch.Trust.PackedTraversal.close_trace_exact
#check RegexRel.SourceMatch.Trust.PackedTraversal.scan_rows_exact
#check RegexRel.SourceMatch.Trust.PackedTraversal.advance_trace_exact
#check RegexRel.SourceMatch.Trust.PackedTraversal.start_exact
#check RegexRel.SourceMatch.Trust.PackedTraversal.methods_agree
#check RegexRel.SourceMatch.Trust.ParserAllocation.decode_exact
#check RegexRel.SourceMatch.Trust.ParserAllocation.layer_output
#check RegexRel.SourceMatch.Trust.ParserAllocation.grammar_output
#check RegexRel.SourceMatch.Trust.ParserAllocation.cursor_cut_exact
#check RegexRel.SourceMatch.Trust.ParserAllocation.lookahead_in_cut
#check RegexRel.SourceMatch.Trust.ParserAllocation.first_denied_split
#check RegexRel.SourceMatch.Trust.ParserAllocation.all_admitted
#check RegexRel.SourceMatch.Trust.ParserAllocation.run_projects
#check RegexRel.SourceMatch.Trust.ParserAllocation.run_source
#check RegexRel.SourceRelation.Checked.AnalysisRender.metadata_exact
#check RegexRel.SourceRelation.Checked.AnalysisRender.base_exact
#check RegexRel.SourceRelation.Checked.AnalysisRender.analyze_exact
#check RegexRel.SourceRelation.Checked.AnalysisRender.timings_exact
#check RegexRel.SourceRelation.Checked.AnalysisRender.finish_exact
#check RegexRel.SourceRelation.Checked.AnalysisRender.json_edits
#check RegexRel.SourceRelation.Checked.AnalysisRender.publish_success
#check RegexRel.SourceRelation.Checked.AnalysisRender.serializer_residual
#check RegexRel.SourceRelation.Checked.AnalysisRender.patch_residual
#check RegexRel.SourceRelation.Checked.AnalysisRender.analysis_reaches
#check RegexRel.SourceRelation.Checked.AnalysisRender.direct_report
#check RegexRel.SourceRelation.Checked.AnalysisRender.cli_report
#check RegexRel.SourceRelation.Checked.AnalysisRender.internal
#check RegexRel.SourceRelation.Checked.AnalysisRender.rejected_witness
#check RegexRel.SourceRelation.Checked.AnalysisRender.verdict_exact
#check RegexRel.SourceRelation.Checked.AnalysisRender.accepted
#check RegexRel.SourceRelation.Checked.AuxiliarySink.Write.prefix_exact
#check RegexRel.SourceRelation.Checked.AuxiliarySink.reads_written
#check RegexRel.SourceRelation.Checked.AuxiliarySink.Plan.play_exact
#check RegexRel.SourceRelation.Checked.AuxiliarySink.Plan.recorded_exact
#check RegexRel.SourceRelation.Checked.AuxiliarySink.Plan.header_abort
#check RegexRel.SourceRelation.Checked.AuxiliarySink.Plan.syntax_abort
#check RegexRel.SourceRelation.Checked.AuxiliarySink.plan_link
#check RegexRel.SourceRelation.Checked.AuxiliarySink.accepts_iff
#check RegexRel.SourceRelation.Checked.AuxiliarySink.dispatch_iff
#check RegexRel.SourceRelation.Checked.AuxiliarySink.launch_exact
#check RegexRel.SourceRelation.Checked.AuxiliarySink.replay_receipts
#check RegexRel.SourceRelation.Checked.AuxiliarySink.unique
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.read_error
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.alternatives
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.read_exclusive
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.apply_stores
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.rejected_iff
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.no_toml_error
#check RegexRel.SourceRelation.Checked.ConfigDiagnostics.independent_display
#check RegexRel.SourceRelation.Checked.ConfigDocument.decimal_iff
#check RegexRel.SourceRelation.Checked.ConfigDocument.readLine_iff
#check RegexRel.SourceRelation.Checked.ConfigDocument.readRows_iff
#check RegexRel.SourceRelation.Checked.ConfigDocument.rows_unique
#check RegexRel.SourceRelation.Checked.ConfigDocument.decode_iff
#check RegexRel.SourceRelation.Checked.ConfigDocument.unique_fields
#check RegexRel.SourceRelation.Checked.ConfigDocument.no_duplicate
#check RegexRel.SourceRelation.Checked.ConfigDocument.rejects_duplicate
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.explicit_only
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.local_only
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.path_unique
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.local_origin
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.explicit_origin
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.typed_file
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.typed_load
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.selected_file
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.invalid_read
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.load_iff
#check RegexRel.SourceRelation.Checked.ConfigSnapshot.resolve_iff
#check RegexRel.SourceRelation.Checked.FileCommand.selected_iff
#check RegexRel.SourceRelation.Checked.FileCommand.selected_path
#check RegexRel.SourceRelation.Checked.FileCommand.check_iff
#check RegexRel.SourceRelation.Checked.FileCommand.unique
#check RegexRel.SourceRelation.Checked.FileCommand.main_iff
#check RegexRel.SourceRelation.Checked.FileCommand.auxiliary_iff
#check RegexRel.SourceRelation.Checked.FileCommand.stopped
#check RegexRel.SourceRelation.Checked.FileCommand.startup
#check RegexRel.SourceRelation.Checked.FileCommand.report

-- ZIP 34
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.peak_bound
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.alt_cuts_iff
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.cut_iff
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.path_charge
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.path_covered
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.callHeap_bound
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.callStack_bound
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.input_covered
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.ideal_normal
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.heap_le_prior
#check RegexRel.SourceMatch.Resource.DerivativePathBudget.stack_le_prior
#check RegexRel.SourceMatch.Resource.ForwardCollectorImage.decoded_profile
#check RegexRel.SourceMatch.Resource.ForwardCollectorImage.walked
#check RegexRel.SourceMatch.Resource.ForwardCollectorImage.verify_sound
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.Cursor.advance_matches
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.Cursor.run_matches
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.compacted_exact
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.collector_words
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.written_exact
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.backing_transfer
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.filter_cut
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.guard_cut
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.returned_cut
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.live_overlap
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.transfer_bill
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.signed_overlap
#check RegexRel.SourceMatch.Resource.ForwardInPlaceCollect.receipt_collect
#check RegexRel.SourceMatch.Trust.ArenaReachability.pack_size
#check RegexRel.SourceMatch.Trust.ArenaReachability.targets_pack
#check RegexRel.SourceMatch.Trust.ArenaReachability.packed_closed
#check RegexRel.SourceMatch.Trust.ArenaReachability.unpack_closed
#check RegexRel.SourceMatch.Trust.ArenaReachability.entry_row
#check RegexRel.SourceMatch.Trust.ArenaReachability.exit_row
#check RegexRel.SourceMatch.Trust.ArenaReachability.epsilon_row
#check RegexRel.SourceMatch.Trust.ArenaReachability.transition_row
#check RegexRel.SourceMatch.Trust.ArenaReachability.checked_write_ready
#check RegexRel.SourceMatch.Trust.ArenaReachability.replay_exact
#check RegexRel.SourceMatch.Trust.ArenaReachability.write_preserves
#check RegexRel.SourceMatch.Trust.ArenaReachability.replay_targets
#check RegexRel.SourceMatch.Trust.ArenaReachability.history_targets
#check RegexRel.SourceMatch.Trust.ArenaReachability.prefix_targets
#check RegexRel.SourceMatch.Trust.ArenaReachability.materialize_exact
#check RegexRel.SourceMatch.Trust.ArenaReachability.from_expr_exact
#check RegexRel.SourceMatch.Trust.ArenaReachability.drain_safe
#check RegexRel.SourceMatch.Trust.ArenaReachability.close_safe
#check RegexRel.SourceMatch.Trust.ArenaReachability.start_safe
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.methods_agree
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.worker_agreement
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.replay_agreement
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.worker_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.replay_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.draft_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.finish_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.build_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.prepared_closed
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.run_exact
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.analysis_worker
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.run_worker
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.public_eq
#check RegexRel.SourceMatch.Trust.ArrayPublicMatch.complete
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.decoded_operands
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.walk_projects
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.entries_projects
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.raw_singleton
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.raw_range
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.step_exact
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.first_refusal
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.step_projects
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.meter_admitted
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.meter_projects
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.run_fault
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.run_first_refusal
#check RegexRel.SourceMatch.Trust.ClassAllocationPrefix.run_published
#check RegexRel.SourceMatch.Trust.DerivativePathProcess.prechecked
#check RegexRel.SourceMatch.Trust.DerivativePathProcess.estimated
#check RegexRel.SourceMatch.Trust.DerivativePathProcess.cheaper
#check RegexRel.SourceMatch.Trust.DerivativePathProcess.prior_admission
#check RegexRel.SourceMatch.Trust.DerivativePathProcess.certified
#check RegexRel.SourceMatch.Trust.DerivativePathProcess.process
#check RegexRel.SourceMatch.Trust.ParserClassAllocation.atom_output
#check RegexRel.SourceMatch.Trust.ParserClassAllocation.layer_output
#check RegexRel.SourceMatch.Trust.ParserClassAllocation.grammar_output
#check RegexRel.SourceMatch.Trust.ParserClassAllocation.first_denied_split
#check RegexRel.SourceMatch.Trust.ParserClassAllocation.run_source
#check RegexRel.SourceMatch.Trust.ParserClassAllocation.run_first_refusal
#check RegexRel.SourceRelation.Checked.AnalysisRenderedReport.writer_failure
#check RegexRel.SourceRelation.Checked.AnalysisRenderedReport.accepted
#check RegexRel.SourceRelation.Checked.ClockWire.label_spec
#check RegexRel.SourceRelation.Checked.ClockWire.decimal_roundtrip
#check RegexRel.SourceRelation.Checked.ClockWire.decimal_iff
#check RegexRel.SourceRelation.Checked.ClockWire.origin_roundtrip
#check RegexRel.SourceRelation.Checked.ClockWire.valid_iff
#check RegexRel.SourceRelation.Checked.ClockWire.row_roundtrip
#check RegexRel.SourceRelation.Checked.ClockWire.read_iff
#check RegexRel.SourceRelation.Checked.ClockWire.unique_bytes
#check RegexRel.SourceRelation.Checked.ClockWire.empty_iff
#check RegexRel.SourceRelation.Checked.DeviceProfile.hook_exact
#check RegexRel.SourceRelation.Checked.DeviceProfile.hook_unique
#check RegexRel.SourceRelation.Checked.DeviceProfile.returned_iff
#check RegexRel.SourceRelation.Checked.DeviceProfile.silent_iff
#check RegexRel.SourceRelation.Checked.DeviceProfile.stdout_iff
#check RegexRel.SourceRelation.Checked.DeviceProfile.hidden_reason
#check RegexRel.SourceRelation.Checked.RecordCommand.issue_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.issue_stops
#check RegexRel.SourceRelation.Checked.RecordCommand.issue_disjoint
#check RegexRel.SourceRelation.Checked.RecordCommand.stop_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.run_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.report_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.pair_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.check_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.both_errors
#check RegexRel.SourceRelation.Checked.RecordCommand.document_iff
#check RegexRel.SourceRelation.Checked.RecordCommand.document_stop
#check RegexRel.SourceRelation.Checked.RecordCommand.ordinary_path
#check RegexRel.SourceRelation.Checked.RecordCommand.report_exact
#check RegexRel.SourceRelation.Checked.RecordCommand.report
#check RegexRel.SourceRelation.Checked.RecordCommand.validated
#check RegexRel.SourceRelation.Checked.RecordCommand.validated_bytes
#check RegexRel.SourceRelation.Checked.RecordCommand.validated_draft
#check RegexRel.SourceRelation.Checked.RecordCommand.claim_meaning
#check RegexRel.SourceRelation.Checked.RecordCommand.independent_agreement
#check RegexRel.SourceRelation.Checked.RenderDerive.serializer_borrow
#check RegexRel.SourceRelation.Checked.RenderDerive.report_callbacks
#check RegexRel.SourceRelation.Checked.RenderDerive.variant_operands
#check RegexRel.SourceRelation.Checked.RenderDerive.query_exact
#check RegexRel.SourceRelation.Checked.RenderDerive.draft_exact
#check RegexRel.SourceRelation.Checked.RenderDerive.chunks_of_draft
#check RegexRel.SourceRelation.Checked.RenderDerive.serializer_writes
#check RegexRel.SourceRelation.Checked.RenderDerive.serializer_collect
#check RegexRel.SourceRelation.Checked.RenderDerive.serializer_write_residual
#check RegexRel.SourceRelation.Checked.TomlFailure.visitor_no_success
#check RegexRel.SourceRelation.Checked.TomlFailure.textIssue_no_decode
#check RegexRel.SourceRelation.Checked.TomlFailure.body_no_decode
#check RegexRel.SourceRelation.Checked.TomlFailure.load_stops
#check RegexRel.SourceRelation.Checked.TomlFailure.startup_stops
#check RegexRel.SourceRelation.Checked.TomlFailure.slot_partition
#check RegexRel.SourceRelation.Checked.TomlFailure.readRow_iff
#check RegexRel.SourceRelation.Checked.TomlFailure.readLines_iff
#check RegexRel.SourceRelation.Checked.TomlFailure.structural_iff
#check RegexRel.SourceRelation.Checked.TomlFailure.visitor_iff
#check RegexRel.SourceRelation.Checked.TomlFailure.recognize_iff
#check RegexRel.SourceRelation.Checked.TomlFailure.diagnostic_iff

-- ZIP 35
#check RegexRel.SourceMatch.Resource.DerivativeMissBudget.charged_path
#check RegexRel.SourceMatch.Resource.DerivativeMissBudget.operands_le_prior
#check RegexRel.SourceMatch.Resource.DerivativeMissBudget.controls_le_prior
#check RegexRel.SourceMatch.Resource.DerivativeMissTrace.at_miss
#check RegexRel.SourceMatch.Resource.DerivativeMissTrace.covered
#check RegexRel.SourceMatch.Resource.DerivativeMissTrace.domain
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.native_sort_width
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.permits_iff
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.refuses
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.site_fits
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.paid_sort_stack
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.joint_sort_width
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.walked
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.verify_sound
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.preflight_sound
#check RegexRel.SourceMatch.Resource.ForwardSortAdmission.checked
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.fuel_low_bit
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.fuel_llvm
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.QuickNest.within
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.PivotNest.within
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.pivot_budget
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.Cost.mono
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.Activations.within
#check RegexRel.SourceMatch.Resource.ForwardSortFrames.Image.cost_sound
#check RegexRel.SourceMatch.Resource.ForwardSortImage.sort_bound
#check RegexRel.SourceMatch.Resource.ForwardSortImage.decoded_bound
#check RegexRel.SourceMatch.Trust.ClassPublicationStorage.decoded_operations
#check RegexRel.SourceMatch.Trust.ClassPublicationStorage.compiler_capacity
#check RegexRel.SourceMatch.Trust.ClassPublicationStorage.empty_transition_bytes
#check RegexRel.SourceMatch.Trust.ClassPublicationStorage.single_transition_bytes
#check RegexRel.SourceMatch.Trust.ClassPublicationStorage.compiler_class
#check RegexRel.SourceMatch.Trust.ClassScannerStorage.member_typed
#check RegexRel.SourceMatch.Trust.ClassScannerStorage.scan_typed
#check RegexRel.SourceMatch.Trust.ClassScannerStorage.entries_typed
#check RegexRel.SourceMatch.Trust.ClassScannerStorage.lower_typed
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.overlap_drop
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.release_sites
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.union_append_reuses
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.prepare_projects
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.meter_first
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.retained_last
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.meter_success_projects
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.run_fault_order
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.run_invariant
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.run_success_projects
#check RegexRel.SourceMatch.Trust.ClassUnionBudget.run_published
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.decoded_operations
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.singleton_ready
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.union_ready
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.union_width
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.push_capacity_covers
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.push_capacity_bound
#check RegexRel.SourceMatch.Trust.ClassUnionStorage.growth_iff_full
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.advance_exact
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.methods_equal
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.start_bounded
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.advance_safe
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.advance_bounded
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.prepared_advance_safe
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.worker_exact
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.replay_exact
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.run_exact
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.run_worker
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.public_eq
#check RegexRel.SourceMatch.Trust.CursorPublicMatch.complete
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.plan_refines
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.prechecked
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.limits_iff
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.estimated
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.cheaper
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.prior_admission
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.certified
#check RegexRel.SourceMatch.Trust.DerivativeMissProcess.process
#check RegexRel.SourceMatch.Trust.PackedCursor.scan_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.drain_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.initial_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.callbacks_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.finish_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.close_trace_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.close_exact
#check RegexRel.SourceMatch.Trust.PackedCursor.completed_ids_within
#check RegexRel.SourceMatch.Trust.PackedStepState.Scan.safe_follow
#check RegexRel.SourceMatch.Trust.PackedStepState.visit_safe
#check RegexRel.SourceMatch.Trust.PackedStepState.scan_safe
#check RegexRel.SourceMatch.Trust.PackedStepState.collect_safe
#check RegexRel.SourceMatch.Trust.PackedStepState.execute_safe
#check RegexRel.SourceMatch.Trust.PackedStepState.visit_exact
#check RegexRel.SourceMatch.Trust.PackedStepState.denied_push_keeps_store
#check RegexRel.SourceMatch.Trust.PackedStepState.scan_exact
#check RegexRel.SourceMatch.Trust.PackedStepState.collect_exact
#check RegexRel.SourceMatch.Trust.PackedStepState.execute_exact
#check RegexRel.SourceRelation.Checked.ClapNumber.magnitude_bounded
#check RegexRel.SourceRelation.Checked.ClapNumber.signed_bounded
#check RegexRel.SourceRelation.Checked.ClapRejection.numeric_fields
#check RegexRel.SourceRelation.Checked.ClapRejection.diagnostic_iff
#check RegexRel.SourceRelation.Checked.ClapRejection.diagnostic_disjoint
#check RegexRel.SourceRelation.Checked.ClapRejection.selected_iff
#check RegexRel.SourceRelation.Checked.ClapRejection.selected_disjoint
#check RegexRel.SourceRelation.Checked.ClapRejection.paired_selection
#check RegexRel.SourceRelation.Checked.ClapRejection.paired_check
#check RegexRel.SourceRelation.Checked.ClapRejection.check_iff
#check RegexRel.SourceRelation.Checked.ClapStream.check_iff
#check RegexRel.SourceRelation.Checked.ClapStream.paired
#check RegexRel.SourceRelation.Checked.ClapStream.before_config
#check RegexRel.SourceRelation.Checked.ClapStream.complete
#check RegexRel.SourceRelation.Checked.ClapStream.inferred
#check RegexRel.SourceRelation.Checked.ClapStream.disjoint
#check RegexRel.SourceRelation.Checked.StreamRecord.recover_healthy
#check RegexRel.SourceRelation.Checked.StreamRecord.read_prefix
#check RegexRel.SourceRelation.Checked.StreamRecord.check_ceiling
#check RegexRel.SourceRelation.Checked.StreamRecord.cuts_agree
#check RegexRel.SourceRelation.Checked.StreamCapture.panic_iff
#check RegexRel.SourceRelation.Checked.StreamCapture.stdout_iff
#check RegexRel.SourceRelation.Checked.StreamCapture.stderr_iff
#check RegexRel.SourceRelation.Checked.StreamCapture.restore_stdout
#check RegexRel.SourceRelation.Checked.StreamCapture.stderr_receipt
#check RegexRel.SourceRelation.Checked.StreamCapture.header_receipt
#check RegexRel.SourceRelation.Checked.StreamCapture.body_receipt
#check RegexRel.SourceRelation.Checked.StreamLimit.visible
#check RegexRel.SourceRelation.Checked.StreamLimit.succeeds
#check RegexRel.SourceRelation.Checked.StreamLimit.first
#check RegexRel.SourceRelation.Checked.StreamLimit.infer
#check RegexRel.SourceRelation.Checked.StreamLimit.rechunk
#check RegexRel.SourceRelation.Checked.StreamLimit.two_frames
#check RegexRel.SourceRelation.Checked.StreamLimit.body_bytes
#check RegexRel.SourceRelation.Checked.StreamLimit.report_abort
#check RegexRel.SourceRelation.Checked.StreamReceiver.extract_iff
#check RegexRel.SourceRelation.Checked.StreamReceiver.stopped
#check RegexRel.SourceRelation.Checked.StreamReceiver.callers
#check RegexRel.SourceRelation.Checked.StreamReceiver.original_bytes
#check RegexRel.SourceRelation.Checked.StreamReceiver.command_semantics
#check RegexRel.SourceRelation.Checked.StreamRecord.selected_header
#check RegexRel.SourceRelation.Checked.StreamRecord.check_iff
#check RegexRel.SourceRelation.Checked.StreamRecord.header_stop
#check RegexRel.SourceRelation.Checked.StreamRecord.first_incomplete
#check RegexRel.SourceRelation.Checked.StreamRecord.report_evidence
#check RegexRel.SourceRelation.Checked.StreamRecord.validated
#check RegexRel.SourceRelation.Checked.StreamRecord.report_prefix
#check RegexRel.SourceRelation.Checked.StreamRecord.thresholds
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.draft_at_times
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.refreshed_serialization
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.print_suffix
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.edits_reserialize
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.certified_edits_reserialize
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.accepted
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.refresh_report
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.refresh_overflow
#check RegexRel.SourceRelation.Checked.TimedJsonDraft.certified_refresh_same

-- ZIP 36
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.Branch.native_room
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.remaining_llvm
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.first_partition
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.first_left_total
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.insertion_total
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.paid
#check RegexRel.SourceMatch.Resource.ForwardSortBranch.reached_insertion
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.pivot_shallow
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.left_shrinks
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.right_llvm
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.pivot_llvm
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.QuickCut.split
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.QuickCut.within
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.pivot_within
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.Active.within
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.cost_sound
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.ceiling
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.ceiling_le
#check RegexRel.SourceMatch.Resource.ForwardSortDepth.sort_bound
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.permits_iff
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.reduces
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.refuses
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.site_fits
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.paid_sort_stack
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.joint_sort_width
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.walked
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.verify_sound
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.preflight_sound
#check RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission.checked
#check RegexRel.SourceMatch.Resource.ForwardSortSliceImage.decoded_bound
#check RegexRel.SourceMatch.Resource.PartialCollectorBudget.completion
#check RegexRel.SourceMatch.Resource.PartialMissBudget.covered
#check RegexRel.SourceMatch.Resource.PartialMissBudget.heap_extra_le_floor
#check RegexRel.SourceMatch.Resource.PartialMissBudget.pad_member
#check RegexRel.SourceMatch.Resource.PartialMissBudget.sort_member
#check RegexRel.SourceMatch.Trust.ClassCompilerTimeline.decoded
#check RegexRel.SourceMatch.Trust.ClassCompilerTimeline.publish_label
#check RegexRel.SourceMatch.Trust.ClassCompilerTimeline.closing_label
#check RegexRel.SourceMatch.Trust.ClassCompilerTimeline.build_class
#check RegexRel.SourceMatch.Trust.ClassCompilerTimeline.retained_graph_bytes
#check RegexRel.SourceMatch.Trust.ClassCompilerTimeline.compile_published
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.decoded_bodies
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.domain_length
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.domain_sort_path
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.push_slots_exact
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.push_cut
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.last_cut
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.cut_bound
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.first_denial_exact
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.admitted_iff
#check RegexRel.SourceMatch.Trust.ClassPublicationTimeline.published_iff
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.stored_label
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.prepared_label
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.prepared_probes
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.advance_exact
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.methods_exact
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.worker_exact
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.replay_exact
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.run_exact
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.run_worker
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.public_eq
#check RegexRel.SourceMatch.Trust.LabelPublicMatch.complete
#check RegexRel.SourceMatch.Trust.MeteredLabelMatch.finish_exact
#check RegexRel.SourceMatch.Trust.MeteredLabelMatch.returned
#check RegexRel.SourceMatch.Trust.MeteredLabelMatch.first_refusal
#check RegexRel.SourceMatch.Trust.MeteredLabelMatch.complete
#check RegexRel.SourceMatch.Trust.PackedAccept.scan_eq
#check RegexRel.SourceMatch.Trust.PackedAccept.scan_array
#check RegexRel.SourceMatch.Trust.PackedAccept.run_exact
#check RegexRel.SourceMatch.Trust.PackedAccept.accept_exact
#check RegexRel.SourceMatch.Trust.PackedLabel.loop_correct
#check RegexRel.SourceMatch.Trust.PackedLabel.loop_word
#check RegexRel.SourceMatch.Trust.PackedLabel.search_word
#check RegexRel.SourceMatch.Trust.PackedLabel.probe_exact
#check RegexRel.SourceMatch.Trust.PackedLabel.search_exact
#check RegexRel.SourceMatch.Trust.PackedLabel.conclude_exact
#check RegexRel.SourceMatch.Trust.PackedLabel.run_exact
#check RegexRel.SourceMatch.Trust.PackedLabel.contains_exact
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.atom_output
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.layer_output
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.grammar_output
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.finish_exact
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.run_source
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.run_first_refusal
#check RegexRel.SourceMatch.Trust.ParserClassTimeline.prepare_compiles
#check RegexRel.SourceMatch.Trust.PartialMissProcess.fits_iff
#check RegexRel.SourceMatch.Trust.PartialMissProcess.limits_iff
#check RegexRel.SourceMatch.Trust.PartialMissProcess.estimated
#check RegexRel.SourceMatch.Trust.PartialMissProcess.prior_admission
#check RegexRel.SourceMatch.Trust.PartialMissProcess.process
#check RegexRel.SourceRelation.Checked.ArgumentStream.check_iff
#check RegexRel.SourceRelation.Checked.ArgumentStream.paired
#check RegexRel.SourceRelation.Checked.ArgumentStream.before_config
#check RegexRel.SourceRelation.Checked.ArgumentStream.complete
#check RegexRel.SourceRelation.Checked.ArgumentStream.strict
#check RegexRel.SourceRelation.Checked.ArgumentStream.inferred
#check RegexRel.SourceRelation.Checked.ArgumentStream.disjoint
#check RegexRel.SourceRelation.Checked.ArgumentStream.legacy_none
#check RegexRel.SourceRelation.Checked.ArgumentStream.records_none
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.suggestion_mem
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.diagnostic_iff
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.diagnostic_disjoint
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.selected_iff
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.selected_disjoint
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.legacy_selected_none
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.paired_selection
#check RegexRel.SourceRelation.Checked.ClapArgumentRejection.check_iff
#check RegexRel.SourceRelation.Checked.PredecessorArray.exact_word
#check RegexRel.SourceRelation.Checked.PredecessorArray.bounds
#check RegexRel.SourceRelation.Checked.PredecessorArray.ordered
#check RegexRel.SourceRelation.Checked.PredecessorArray.trace_size
#check RegexRel.SourceRelation.Checked.PredecessorArray.extract_exact
#check RegexRel.SourceRelation.Checked.PredecessorArray.draft_exact
#check RegexRel.SourceRelation.Checked.PredecessorArray.validate_exact
#check RegexRel.SourceRelation.Checked.PredecessorArray.precise
#check RegexRel.SourceRelation.Checked.PredecessorArray.healthy
#check RegexRel.SourceRelation.Checked.PredecessorArray.restore
#check RegexRel.SourceRelation.Checked.StreamEmission.complete_budget
#check RegexRel.SourceRelation.Checked.StreamEmission.header_independent
#check RegexRel.SourceRelation.Checked.StreamEmission.all_limits
#check RegexRel.SourceRelation.Checked.StreamEmission.original_meaning
#check RegexRel.SourceRelation.Checked.StreamEmission.full_iff
#check RegexRel.SourceRelation.Checked.StreamEmission.original
#check RegexRel.SourceRelation.Checked.StreamEmission.emit_iff
#check RegexRel.SourceRelation.Checked.StreamEmission.generated_report
#check RegexRel.SourceRelation.Checked.StreamEmission.generated_header
#check RegexRel.SourceRelation.Checked.StreamEmission.accepted
#check RegexRel.SourceRelation.Checked.StreamEmission.restore_iff
#check RegexRel.SourceRelation.Checked.StreamEmission.restored
#check RegexRel.SourceRelation.Checked.StreamEmission.image
#check RegexRel.SourceRelation.Checked.StreamEmission.identifies
#check RegexRel.SourceRelation.Checked.StreamEmission.unique
#check RegexRel.SourceRelation.Checked.StreamEmission.split_start
#check RegexRel.SourceRelation.Checked.StreamEmission.launch_header
#check RegexRel.SourceRelation.Checked.StreamEmission.healthy_iff
#check RegexRel.SourceRelation.Checked.StreamEmission.healthy_shape
#check RegexRel.SourceRelation.Checked.StreamEmission.paid_report
#check RegexRel.SourceRelation.Checked.StreamEmission.truncate_twice
#check RegexRel.SourceRelation.Checked.StreamEmission.project
#check RegexRel.SourceRelation.Checked.StreamEmission.frames
#check RegexRel.SourceRelation.Checked.StreamEmission.pair_projection
#check RegexRel.SourceRelation.Checked.StreamEmission.boundary_iff
#check RegexRel.SourceRelation.Checked.StreamEmission.no_boundary
#check RegexRel.SourceRelation.Checked.StreamEmission.visible
#check RegexRel.SourceRelation.Checked.StreamEmission.termination
#check RegexRel.SourceRelation.Checked.StreamEmission.expand_iff
#check RegexRel.SourceRelation.Checked.StreamEmission.reconstructed
#check RegexRel.SourceRelation.Checked.TypedText.label_exact
#check RegexRel.SourceRelation.Checked.TypedText.bit_exact
#check RegexRel.SourceRelation.Checked.TypedText.verdict_exact
#check RegexRel.SourceRelation.Checked.TypedText.witness_exact
#check RegexRel.SourceRelation.Checked.TypedText.draft_exact
#check RegexRel.SourceRelation.Checked.TypedText.finalize_exact
#check RegexRel.SourceRelation.Checked.TypedText.execute_exact
#check RegexRel.SourceRelation.Checked.TypedText.accepted
#check RegexRel.SourceRelation.Checked.TypedTextFrames.frames
#check RegexRel.SourceRelation.Checked.TypedTextFrames.accepted

-- ZIP 37
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.word_width
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.reached_partition
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.paid
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.joint_paid
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.thresholds
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.walked
#check RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission.checked
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.scan_total
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.cyclic_total
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.partition_total
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.split_total
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.continuation_smaller
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.continuation_native
#check RegexRel.SourceMatch.Resource.ForwardSortOperands.index_width
#check RegexRel.SourceMatch.Resource.ForwardSortPartitionImage.slice_image
#check RegexRel.SourceMatch.Resource.PartialSortProfile.frames_le_height
#check RegexRel.SourceMatch.Resource.PartialSortProfile.zip_le_height
#check RegexRel.SourceMatch.Resource.PartialSortProfile.self_frames
#check RegexRel.SourceMatch.Resource.PartialSortProfile.self_zip
#check RegexRel.SourceMatch.Resource.PartialSortProfile.depth_eq
#check RegexRel.SourceMatch.Resource.PartialSortProfile.peak_perm
#check RegexRel.SourceMatch.Resource.PartialSurvey.unbounded
#check RegexRel.SourceMatch.Resource.PartialSurvey.bounded_iff
#check RegexRel.SourceMatch.Trust.MaterializedLabel.Edge.intervals_exact
#check RegexRel.SourceMatch.Trust.MaterializedLabel.Edge.lookup_exact
#check RegexRel.SourceMatch.Trust.MaterializedLabel.interval_origin
#check RegexRel.SourceMatch.Trust.MaterializedLabel.interval_bounds
#check RegexRel.SourceMatch.Trust.MaterializedLabel.lookup_provenance
#check RegexRel.SourceMatch.Trust.MaterializedLabel.lookup_budget
#check RegexRel.SourceMatch.Trust.MaterializedLabel.scan_exact
#check RegexRel.SourceMatch.Trust.MaterializedLabel.collect_exact
#check RegexRel.SourceMatch.Trust.MaterializedLabel.execute_exact
#check RegexRel.SourceMatch.Trust.MaterializedMatch.worker_exact
#check RegexRel.SourceMatch.Trust.MaterializedMatch.replay_exact
#check RegexRel.SourceMatch.Trust.MaterializedMatch.validate_exact
#check RegexRel.SourceMatch.Trust.MaterializedMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.MaterializedMatch.run_exact
#check RegexRel.SourceMatch.Trust.MaterializedMatch.complete
#check RegexRel.SourceMatch.Trust.MaterializedMatch.returned_worker
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.decoded_caller
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.chronological_covers
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.Built.compiler_exact
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.build_operand_cuts
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.parse_operand_exact
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.trace_source
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.trace_phases
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.trace_right_fault
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.first_denial
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.admitted
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.run_admitted
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.run_refused
#check RegexRel.SourceMatch.Trust.NestedOperandStorage.right_compiler_live
#check RegexRel.SourceMatch.Trust.NestedParserStorage.class_frame_liveness
#check RegexRel.SourceMatch.Trust.NestedParserStorage.class_leaf_output
#check RegexRel.SourceMatch.Trust.NestedParserStorage.class_leaf_handoff
#check RegexRel.SourceMatch.Trust.NestedParserStorage.atom_result
#check RegexRel.SourceMatch.Trust.NestedParserStorage.measure_result
#check RegexRel.SourceMatch.Trust.NestedParserStorage.measure_checked
#check RegexRel.SourceMatch.Trust.NestedParserStorage.first_denial
#check RegexRel.SourceMatch.Trust.NestedParserStorage.admitted
#check RegexRel.SourceMatch.Trust.NestedParserStorage.nested_holds
#check RegexRel.SourceMatch.Trust.NestedParserStorage.nested_first_branch
#check RegexRel.SourceMatch.Trust.NestedParserStorage.nested_concat_atom
#check RegexRel.SourceMatch.Trust.NestedParserStorage.nested_later_branch
#check RegexRel.SourceMatch.Trust.NestedParserStorage.nested_first_class
#check RegexRel.SourceMatch.Trust.NestedParserStorage.nested_denial
#check RegexRel.SourceMatch.Trust.PartialSurveyProcess.bounded_iff
#check RegexRel.SourceMatch.Trust.PartialSurveyProcess.same_quote
#check RegexRel.SourceMatch.Trust.PartialSurveyProcess.check_iff
#check RegexRel.SourceMatch.Trust.PartialSurveyProcess.process
#check RegexRel.SourceRelation.Checked.AnalysisCallerEntry.debug_exact
#check RegexRel.SourceRelation.Checked.AnalysisCallerEntry.binary_exact
#check RegexRel.SourceRelation.Checked.AnalysisCallerEntry.selected
#check RegexRel.SourceRelation.Checked.AnalysisCallerEntry.invoke_exact
#check RegexRel.SourceRelation.Checked.AnalysisCallerEntry.run_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.unary_run_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.binary_run_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.validate_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.unary_rejected
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.binary_rejected
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.returned_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.cli_arguments_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.handoff_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.run_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.rejects
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.measured_exact
#check RegexRel.SourceRelation.Checked.AnalysisValidatorFormat.accepted
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.absent_value_first
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.repeated_before_value
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.buffer_split
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.trailing_excess
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.flush_before_arity
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.step_error
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.rejected_prefix
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.child_before_root
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.root_after_child
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.diagnostic_iff
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.no_dispatch
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.selected_iff
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.selected_replacement
#check RegexRel.SourceRelation.Checked.ClapArgumentOrder.paired_selection
#check RegexRel.SourceRelation.Checked.Coupled.agrees_iff
#check RegexRel.SourceRelation.Checked.Coupled.Written.hook
#check RegexRel.SourceRelation.Checked.Coupled.inferred
#check RegexRel.SourceRelation.Checked.Coupled.equivalence_class
#check RegexRel.SourceRelation.Checked.Coupled.solve_iff
#check RegexRel.SourceRelation.Checked.Coupled.solve_none
#check RegexRel.SourceRelation.Checked.Coupled.all_reports
#check RegexRel.SourceRelation.Checked.Coupled.all_headers
#check RegexRel.SourceRelation.Checked.Coupled.measured
#check RegexRel.SourceRelation.Checked.Coupled.differences
#check RegexRel.SourceRelation.Checked.Coupled.guard_only
#check RegexRel.SourceRelation.Checked.Coupled.complete_ends
#check RegexRel.SourceRelation.Checked.Coupled.priced
#check RegexRel.SourceRelation.Checked.Coupled.read_iff
#check RegexRel.SourceRelation.Checked.Coupled.report_iff
#check RegexRel.SourceRelation.Checked.Coupled.header_iff
#check RegexRel.SourceRelation.Checked.Coupled.header_erases
#check RegexRel.SourceRelation.Checked.Coupled.header_free
#check RegexRel.SourceRelation.Checked.Coupled.sound
#check RegexRel.SourceRelation.Checked.Coupled.complete
#check RegexRel.SourceRelation.Checked.Coupled.rejects_iff
#check RegexRel.SourceRelation.Checked.Coupled.unique
#check RegexRel.SourceRelation.Checked.Coupled.smallest
#check RegexRel.SourceRelation.Checked.Coupled.identifiable
#check RegexRel.SourceRelation.Checked.Coupled.Written.frames
#check RegexRel.SourceRelation.Checked.Coupled.both_writes
#check RegexRel.SourceRelation.Checked.Coupled.header_writes
#check RegexRel.SourceRelation.Checked.Coupled.original_inverse
#check RegexRel.SourceRelation.Checked.Coupled.meaning
#check RegexRel.SourceRelation.Checked.DiagnosticPriority.prioritized
#check RegexRel.SourceRelation.Checked.DiagnosticPriority.legacy_preserved
#check RegexRel.SourceRelation.Checked.DiagnosticPriority.check_iff
#check RegexRel.SourceRelation.Checked.DiagnosticPriority.no_fallback
#check RegexRel.SourceRelation.Checked.DiagnosticPriority.competing_stderr_none
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.check_iff
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.paired
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.before_config
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.later_evidence_rejected
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.benchmark_failure
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.complete
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.strict
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.inferred
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.disjoint
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.competing_stderr_none
#check RegexRel.SourceRelation.Checked.OrderedArgumentStream.records_none

#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.built
#check RegexRel.SourceMatch.Resource.ForwardSortTree.total
#check RegexRel.SourceMatch.Resource.ForwardSortTree.certified
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.histories
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Tree.positive
#check RegexRel.SourceMatch.Resource.ForwardSortTree.left_length
#check RegexRel.SourceMatch.Resource.ForwardSortTree.suffix_length
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.peak_cut
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.peak_within
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Tree.active_bound
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Tree.active_deepest
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Tree.steps_some
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.active_matches
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.deepest_observed
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.read_bound
#check RegexRel.SourceMatch.Resource.ForwardSortTree.Valid.native
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.Result.replayed
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.total
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.Result.native
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.quick_cut
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.prefix_cut
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.covered
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.walked
#check RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission.checked
#check RegexRel.SourceMatch.Resource.PartialExecutionMeter.intern_cost
#check RegexRel.SourceMatch.Resource.PartialExecutionMeter.step_cost
#check RegexRel.SourceMatch.Resource.PartialExecutionMeter.exact
#check RegexRel.SourceMatch.Resource.PartialExecutionMeter.bounded_iff
#check RegexRel.SourceMatch.Resource.PartialPlanMeter.build_cost
#check RegexRel.SourceMatch.Resource.PartialResolverMeter.probe_cost
#check RegexRel.SourceMatch.Resource.PartialResolverMeter.term_cost
#check RegexRel.SourceMatch.Resource.PartialResolverMeter.resolve_cost
#check RegexRel.SourceMatch.Resource.PartialWork.Room.mono
#check RegexRel.SourceMatch.Resource.PartialWork.HasCost.pure
#check RegexRel.SourceMatch.Resource.PartialWork.HasCost.charge
#check RegexRel.SourceMatch.Resource.PartialWork.HasCost.bind
#check RegexRel.SourceMatch.Resource.PartialWork.HasCost.then
#check RegexRel.SourceMatch.Resource.PartialWork.HasCost.run_iff
#check RegexRel.SourceMatch.Trust.BudgetedMatch.build_fits_iff
#check RegexRel.SourceMatch.Trust.BudgetedMatch.finish_receiver_exact
#check RegexRel.SourceMatch.Trust.BudgetedMatch.receiver_release
#check RegexRel.SourceMatch.Trust.BudgetedMatch.tree_returned
#check RegexRel.SourceMatch.Trust.BudgetedMatch.finish_returned
#check RegexRel.SourceMatch.Trust.BudgetedMatch.returned
#check RegexRel.SourceMatch.Trust.BudgetedMatch.source_room
#check RegexRel.SourceMatch.Trust.BudgetedMatch.complete
#check RegexRel.SourceMatch.Trust.CompilerRefusal.attempts_valid
#check RegexRel.SourceMatch.Trust.CompilerRefusal.attempts_prefix
#check RegexRel.SourceMatch.Trust.CompilerRefusal.attempts_terminal
#check RegexRel.SourceMatch.Trust.CompilerRefusal.blocked_none
#check RegexRel.SourceMatch.Trust.CompilerRefusal.first_spec
#check RegexRel.SourceMatch.Trust.CompilerRefusal.first_prefix
#check RegexRel.SourceMatch.Trust.CompilerRefusal.first_admitted
#check RegexRel.SourceMatch.Trust.CompilerRefusal.admitted_resident
#check RegexRel.SourceMatch.Trust.CompilerRefusal.denied_before_slots
#check RegexRel.SourceMatch.Trust.CompilerRefusal.relocation_overlap
#check RegexRel.SourceMatch.Trust.CompilerRefusal.collect_exact
#check RegexRel.SourceMatch.Trust.CompilerRefusal.collect_computed
#check RegexRel.SourceMatch.Trust.MatchPhaseLimits.both
#check RegexRel.SourceMatch.Trust.MatchPhaseLimits.successful
#check RegexRel.SourceMatch.Trust.MatchPhaseLimits.relocation
#check RegexRel.SourceMatch.Trust.OperandRefusal.decoded_error_site
#check RegexRel.SourceMatch.Trust.OperandRefusal.build_checked
#check RegexRel.SourceMatch.Trust.OperandRefusal.build_admitted
#check RegexRel.SourceMatch.Trust.OperandRefusal.computed_tape
#check RegexRel.SourceMatch.Trust.OperandRefusal.release_receipt
#check RegexRel.SourceMatch.Trust.OperandRefusal.wrong_right_build_release
#check RegexRel.SourceMatch.Trust.OperandRefusal.cleanup_complete
#check RegexRel.SourceMatch.Trust.OperandRefusal.parser_error_exact
#check RegexRel.SourceMatch.Trust.OperandRefusal.left_error_first
#check RegexRel.SourceMatch.Trust.OperandRefusal.right_error_releases_left
#check RegexRel.SourceMatch.Trust.OperandRefusal.right_build_refusal
#check RegexRel.SourceMatch.Trust.OperandRefusal.parse_operand_success
#check RegexRel.SourceMatch.Trust.OperandRefusal.run_original_texts
#check RegexRel.SourceMatch.Trust.OperandRefusal.both_graphs_checked
#check RegexRel.SourceMatch.Trust.OperandRefusal.run_checked
#check RegexRel.SourceMatch.Trust.PartialExecutionProcess.bounded_iff
#check RegexRel.SourceMatch.Trust.PartialExecutionProcess.same_quote
#check RegexRel.SourceMatch.Trust.PartialExecutionProcess.check_iff
#check RegexRel.SourceMatch.Trust.PartialExecutionProcess.process
#check RegexRel.SourceMatch.Trust.ReservedLabel.intervals_exact
#check RegexRel.SourceMatch.Trust.ReservedLabel.edge_exact
#check RegexRel.SourceMatch.Trust.ReservedLabel.extra_exact
#check RegexRel.SourceMatch.Trust.ReservedLabel.source_bytes_exact
#check RegexRel.SourceMatch.Trust.ReservedLabel.packed_exact
#check RegexRel.SourceMatch.Trust.ReservedLabel.check_iff
#check RegexRel.SourceMatch.Trust.ReservedLabel.prepare_exact
#check RegexRel.SourceMatch.Trust.ReservedLabel.compile_row_bytes_le
#check RegexRel.SourceMatch.Trust.ReservedLabel.compile_interval_bytes_le
#check RegexRel.SourceMatch.Trust.ReservedLabel.prepared_tables
#check RegexRel.SourceMatch.Trust.ReservedLabel.prepared_slice
#check RegexRel.SourceRelation.Checked.ByteWitness.Buffer.read_text
#check RegexRel.SourceRelation.Checked.ByteWitness.member_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.validate_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.fetch_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.draft_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.report_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.returned_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.run_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.measured_exact
#check RegexRel.SourceRelation.Checked.ByteWitness.accepted
#check RegexRel.SourceRelation.Checked.ForwardReceiver.forward_exact
#check RegexRel.SourceRelation.Checked.ForwardReceiver.clear_exact
#check RegexRel.SourceRelation.Checked.ForwardReceiver.clear_open_loan
#check RegexRel.SourceRelation.Checked.ForwardReceiver.enter_exact
#check RegexRel.SourceRelation.Checked.ForwardReceiver.at_report_exact
#check RegexRel.SourceRelation.Checked.Separate.prepare_iff
#check RegexRel.SourceRelation.Checked.Separate.same_launch
#check RegexRel.SourceRelation.Checked.Separate.source_iff
#check RegexRel.SourceRelation.Checked.Separate.plan
#check RegexRel.SourceRelation.Checked.Separate.evidence
#check RegexRel.SourceRelation.Checked.Separate.validated
#check RegexRel.SourceRelation.Checked.Separate.transport
#check RegexRel.SourceRelation.Checked.Separate.inverse
#check RegexRel.SourceRelation.Checked.Separate.source_unique
#check RegexRel.SourceRelation.Checked.Separate.shape
#check RegexRel.SourceRelation.Checked.Separate.lengths
#check RegexRel.SourceRelation.Checked.Separate.check_iff
#check RegexRel.SourceRelation.Checked.Separate.sound
#check RegexRel.SourceRelation.Checked.Separate.complete
#check RegexRel.SourceRelation.Checked.Separate.least
#check RegexRel.SourceRelation.Checked.Separate.rejects
#check RegexRel.SourceRelation.Checked.Separate.unique
#check RegexRel.SourceRelation.Checked.Separate.common
#check RegexRel.SourceRelation.Checked.Separate.clocks
#check RegexRel.SourceRelation.Checked.Separate.decisions
#check RegexRel.SourceRelation.Checked.Separate.reconstruct
#check RegexRel.SourceRelation.Checked.Separate.frames
#check RegexRel.SourceRelation.Checked.Separate.exits
#check RegexRel.SourceRelation.Checked.Separate.all_limits
#check RegexRel.SourceRelation.Checked.Separate.shared_clock
#check RegexRel.SourceRelation.Checked.Separate.shared_iff
#check RegexRel.SourceRelation.Checked.StartupAcquisition.decode_iff
#check RegexRel.SourceRelation.Checked.StartupAcquisition.document_before_overrides
#check RegexRel.SourceRelation.Checked.StartupAcquisition.typed_before_render
#check RegexRel.SourceRelation.Checked.StartupAcquisition.executable
#check RegexRel.SourceRelation.Checked.StartupAcquisition.accepted_stores
#check RegexRel.SourceRelation.Checked.StartupPublication.same_file
#check RegexRel.SourceRelation.Checked.StartupPublication.check_iff
#check RegexRel.SourceRelation.Checked.StartupPublication.benchmark_order
#check RegexRel.SourceRelation.Checked.StartupPublication.argument_order
#check RegexRel.SourceRelation.Checked.StartupPublication.selected_configuration
#check RegexRel.SourceRelation.Checked.StartupPublication.requires_same_file
#check RegexRel.SourceRelation.Checked.StartupPublication.configOnly_values
#check RegexRel.SourceRelation.Checked.StartupPublication.resumes_command
#check RegexRel.SourceRelation.Checked.StartupPublication.paired
#check RegexRel.SourceRelation.Checked.StartupPublication.competing_output
#check RegexRel.SourceRelation.Checked.StartupPublication.excludes_late_evidence
#check RegexRel.SourceRelation.Checked.WitnessConstructor.countFrom_exact
#check RegexRel.SourceRelation.Checked.WitnessConstructor.count_exact
#check RegexRel.SourceRelation.Checked.WitnessConstructor.execute_exact
#check RegexRel.SourceRelation.Checked.WitnessConstructor.execute_pinned

-- Canonical Match, relation analysis and event-derived publication
#check RegexRel.SourceMatch.Trust.AtomBlocks.admitted
#check RegexRel.SourceMatch.Trust.AtomBlocks.state_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.epsilon_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.transition_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.no_second_move
#check RegexRel.SourceMatch.Trust.AtomBlocks.labelArm_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.emptyArm_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.altArm_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.atom_exact
#check RegexRel.SourceMatch.Trust.AtomBlocks.leaf_exact
#check RegexRel.SourceMatch.Trust.BuilderDispatch.borrow_exact
#check RegexRel.SourceMatch.Trust.BuilderDispatch.borrow_safe
#check RegexRel.SourceMatch.Trust.BuilderDispatch.step_exact
#check RegexRel.SourceMatch.Trust.BuilderDispatch.recursive
#check RegexRel.SourceMatch.Trust.BuilderDispatch.exact_graph
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Script.all_bind
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Script.all_pure
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Script.schedule_bind
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Script.refused_continuation
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Script.run_adequate
#check RegexRel.SourceMatch.Trust.CompilerPrefix.state_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.epsilon_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.transition_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.edge_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.atom_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Lifts.at
#check RegexRel.SourceMatch.Trust.CompilerPrefix.concatTail_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.concat_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.altTail_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.alt_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.required_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.optionalStep_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.optional_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.unbounded_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.repeat_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.node_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.build_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.for_tree_all
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Follows.pure
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Follows.none
#check RegexRel.SourceMatch.Trust.CompilerPrefix.Follows.bind
#check RegexRel.SourceMatch.Trust.CompilerPrefix.build_follows
#check RegexRel.SourceMatch.Trust.CompilerPrefix.for_tree_schedule
#check RegexRel.SourceMatch.Trust.CompilerPrefix.run_exact
#check RegexRel.SourceMatch.Trust.CompilerPrefix.run_collect
#check RegexRel.SourceMatch.Trust.CompilerPrefix.run_success
#check RegexRel.SourceMatch.Trust.CompilerPrefix.run_refusal
#check RegexRel.SourceMatch.Trust.CompilerPrefix.original_refusal
#check RegexRel.SourceMatch.Trust.CompilerPrefix.original_progress
#check RegexRel.SourceMatch.Trust.CompilerPrefix.graph_exact
#check RegexRel.SourceMatch.Trust.CompilerPrefix.graph_closed
#check RegexRel.SourceMatch.Trust.DefaultMatchCall.parse_pinned
#check RegexRel.SourceMatch.Trust.DefaultMatchCall.run_exact
#check RegexRel.SourceMatch.Trust.ErrorBlocks.decode_exact
#check RegexRel.SourceMatch.Trust.ErrorBlocks.lookup_erased
#check RegexRel.SourceMatch.Trust.ErrorBlocks.moved_slot_dead
#check RegexRel.SourceMatch.Trust.ErrorBlocks.copied_slot_live
#check RegexRel.SourceMatch.Trust.ErrorBlocks.construct_canonical
#check RegexRel.SourceMatch.Trust.ErrorBlocks.run_canonical
#check RegexRel.SourceMatch.Trust.ErrorBlocks.run_exact
#check RegexRel.SourceMatch.Trust.ErrorBlocks.public_error
#check RegexRel.SourceMatch.Trust.ErrorBlocks.returned_fault_before_hint
#check RegexRel.SourceMatch.Trust.FaultReturn.hint_site_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.construct_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.attach_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.before_default_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.run_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.public_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.parse_parser_exact
#check RegexRel.SourceMatch.Trust.FaultReturn.parse_exact
#check RegexRel.SourceMatch.Trust.ForwardMatch.library_image
#check RegexRel.SourceMatch.Trust.ForwardMatch.methods_exact
#check RegexRel.SourceMatch.Trust.ForwardMatch.draft_exact
#check RegexRel.SourceMatch.Trust.ForwardMatch.draft_rejects
#check RegexRel.SourceMatch.Trust.ForwardMatch.analyzed
#check RegexRel.SourceMatch.Trust.ForwardMatch.analyze_exact
#check RegexRel.SourceMatch.Trust.ForwardMatch.run_exact
#check RegexRel.SourceMatch.Trust.ForwardMatch.early_result
#check RegexRel.SourceMatch.Trust.ForwardMatch.returned_analysis
#check RegexRel.SourceMatch.Trust.ForwardMatch.full_return
#check RegexRel.SourceMatch.Trust.FrontendPrefix.pair_replay
#check RegexRel.SourceMatch.Trust.FrontendPrefix.release_iff
#check RegexRel.SourceMatch.Trust.FrontendPrefix.cleanup
#check RegexRel.SourceMatch.Trust.FrontendPrefix.omitted_drop
#check RegexRel.SourceMatch.Trust.FrontendPrefix.source_operand_ok
#check RegexRel.SourceMatch.Trust.FrontendPrefix.left_error_first
#check RegexRel.SourceMatch.Trust.FrontendPrefix.right_error_second
#check RegexRel.SourceMatch.Trust.FrontendPrefix.compiler_checked
#check RegexRel.SourceMatch.Trust.FrontendPrefix.run_checked
#check RegexRel.SourceMatch.Trust.FrontendPrefix.right_build_stop
#check RegexRel.SourceMatch.Trust.FrontendPrefix.PairEvidence.prepared_exact
#check RegexRel.SourceMatch.Trust.FrontendPrefix.PairEvidence.languages
#check RegexRel.SourceMatch.Trust.GraphServices.contains_exact
#check RegexRel.SourceMatch.Trust.GraphServices.calls_exact
#check RegexRel.SourceMatch.Trust.GraphServices.methods_exact
#check RegexRel.SourceMatch.Trust.GraphServices.agrees
#check RegexRel.SourceMatch.Trust.GraphServices.any_exact
#check RegexRel.SourceMatch.Trust.GraphServices.filter_exact
#check RegexRel.SourceMatch.Trust.GraphServices.letters_exact
#check RegexRel.SourceMatch.Trust.GraphServices.history_independent
#check RegexRel.SourceMatch.Trust.GraphServices.ordered_cover
#check RegexRel.SourceMatch.Trust.HintOwnership.pinned_read
#check RegexRel.SourceMatch.Trust.HintOwnership.no_store_before_drop
#check RegexRel.SourceMatch.Trust.HintOwnership.replaced_empty_slot
#check RegexRel.SourceMatch.Trust.HintOwnership.retained_explicit_hint
#check RegexRel.SourceMatch.Trust.HintOwnership.apply_exact
#check RegexRel.SourceMatch.Trust.HintOwnership.parse_exact
#check RegexRel.SourceMatch.Trust.HintOwnership.prepare_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.decoded_site
#check RegexRel.SourceMatch.Trust.NumberClosure.stale_capture
#check RegexRel.SourceMatch.Trust.NumberClosure.arithmetic_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.overflow_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.scan_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.number_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.braces_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.quant_exact
#check RegexRel.SourceMatch.Trust.NumberClosure.after_atom_exact
#check RegexRel.SourceMatch.Trust.ParserReleases.decode_exact
#check RegexRel.SourceMatch.Trust.ParserReleases.inner_grammar_failure
#check RegexRel.SourceMatch.Trust.ParserReleases.inner_trailing_failure
#check RegexRel.SourceMatch.Trust.ParserReleases.inner_anchor_failure
#check RegexRel.SourceMatch.Trust.ParserReleases.inner_success
#check RegexRel.SourceMatch.Trust.ParserReleases.inner_exact
#check RegexRel.SourceMatch.Trust.ParserReleases.parse_exact
#check RegexRel.SourceMatch.Trust.ParserReleases.alternate_failures
#check RegexRel.SourceMatch.Trust.ParserReleases.alternate_returns
#check RegexRel.SourceMatch.Trust.ParserReleases.concat_failure
#check RegexRel.SourceMatch.Trust.ParserReleases.concat_returns
#check RegexRel.SourceMatch.Trust.ParserReleases.repeat_failures
#check RegexRel.SourceMatch.Trust.ParserReleases.repeat_returns
#check RegexRel.SourceMatch.Trust.ParserReleases.atom_child_failures
#check RegexRel.SourceMatch.Trust.ParserReleases.atom_local_failures
#check RegexRel.SourceMatch.Trust.ParserReleases.atom_returns
#check RegexRel.SourceMatch.Trust.ParserReleases.class_child_failures
#check RegexRel.SourceMatch.Trust.ParserReleases.class_local_failures
#check RegexRel.SourceMatch.Trust.ParserReleases.class_return
#check RegexRel.SourceMatch.Trust.ParserReleases.class_unit_replace
#check RegexRel.SourceMatch.Trust.ParserReleases.class_range_replace
#check RegexRel.SourceMatch.Trust.ParserReleases.reject_stale_flag
#check RegexRel.SourceMatch.Trust.ParserReleases.reject_overwritten_owner
#check RegexRel.SourceMatch.Trust.ParserReleases.reject_live_at_return
#check RegexRel.SourceMatch.Trust.ParserReleases.reject_missing_drop
#check RegexRel.SourceMatch.Trust.ParserReleases.reject_failed_residual
#check RegexRel.SourceMatch.Trust.ParserReleases.use_converted_residual
#check RegexRel.SourceMatch.Trust.RepeatBlocks.follow_prefix
#check RegexRel.SourceMatch.Trust.RepeatBlocks.exec_prefix
#check RegexRel.SourceMatch.Trust.RepeatBlocks.follow_return
#check RegexRel.SourceMatch.Trust.RepeatBlocks.exec_return
#check RegexRel.SourceMatch.Trust.RepeatBlocks.admitted
#check RegexRel.SourceMatch.Trust.RepeatBlocks.run_exact
#check RegexRel.SourceMatch.Trust.RepeatBlocks.run_from_exact
#check RegexRel.SourceMatch.Trust.RepeatParser.sequence_exact
#check RegexRel.SourceMatch.Trust.RepeatParser.layer_exact
#check RegexRel.SourceMatch.Trust.RepeatParser.recurse_exact
#check RegexRel.SourceMatch.Trust.RepeatParser.inner_exact
#check RegexRel.SourceMatch.Trust.RepeatParser.parse_image
#check RegexRel.SourceMatch.Trust.RepeatParser.parse_exact
#check RegexRel.SourceMatch.Trust.ReportText.decoded_alphabet
#check RegexRel.SourceMatch.Trust.ReportText.alphabet_exact
#check RegexRel.SourceMatch.Trust.ReportText.assumptions_exact
#check RegexRel.SourceMatch.Trust.ReportText.runtime_exact
#check RegexRel.SourceMatch.Trust.ReportText.draft_exact
#check RegexRel.SourceMatch.Trust.SequenceBlocks.admitted
#check RegexRel.SourceMatch.Trust.SequenceBlocks.concat_exact
#check RegexRel.SourceMatch.Trust.SequenceBlocks.alt_exact
#check RegexRel.SourceMatch.Trust.SyntaxHints.body_exact
#check RegexRel.SourceMatch.Trust.SyntaxHints.stale_convert_destination
#check RegexRel.SourceMatch.Trust.SyntaxHints.stale_some_destination
#check RegexRel.SourceMatch.Trust.SyntaxHints.stale_return_destination
#check RegexRel.SourceMatch.Trust.SyntaxHints.stale_hint_destination
#check RegexRel.SourceMatch.Trust.SyntaxHints.run_exact
#check RegexRel.SourceMatch.Trust.SyntaxHints.preserves_public_hint
#check RegexRel.SourceMatch.Trust.ThompsonBlocks.arms
#check RegexRel.SourceMatch.Trust.ThompsonBlocks.all_arenas
#check RegexRel.SourceMatch.Trust.ThompsonBlocks.run_exact
#check RegexRel.SourceMatch.Trust.ThompsonBlocks.language
#check RegexRel.SourceRelation.Checked.AnalysisRejection.invalid_buffer
#check RegexRel.SourceRelation.Checked.AnalysisSearch.found_node
#check RegexRel.SourceRelation.Checked.AnalysisSearch.draft_exact
#check RegexRel.SourceRelation.Checked.AnalysisSearch.fetched_path
#check RegexRel.SourceRelation.Checked.AnalysisSearch.observe_exact
#check RegexRel.SourceRelation.Checked.AnalysisSearch.finish_exact
#check RegexRel.SourceRelation.Checked.AnalysisSearch.certified
#check RegexRel.SourceRelation.Checked.BlockCommand.operand_exact
#check RegexRel.SourceRelation.Checked.BlockCommand.match_graph
#check RegexRel.SourceRelation.Checked.BlockCommand.build_exact
#check RegexRel.SourceRelation.Checked.BlockCommand.prepare_exact
#check RegexRel.SourceRelation.Checked.BlockCommand.analysis_exact
#check RegexRel.SourceRelation.Checked.BlockCommand.run_exact
#check RegexRel.SourceRelation.Checked.BlockCommand.published
#check RegexRel.SourceRelation.Checked.BlockParser.parse_exact
#check RegexRel.SourceRelation.Checked.BlockParser.fault_path
#check RegexRel.SourceRelation.Checked.BlockParser.side_exact
#check RegexRel.SourceRelation.Checked.BlockParser.same_return
#check RegexRel.SourceRelation.Checked.BlockParser.read_exact
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.frontend_return
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.searched_ready
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.analysis_iff
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.includes_analysis_iff
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.overlap_analysis_iff
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.equivalent_analysis_iff
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.empty_analysis_iff
#check RegexRel.SourceRelation.Checked.CanonicalAnalysis.canonical_analysis_complete
#check RegexRel.SourceRelation.Checked.CanonicalEntry.recognize_iff
#check RegexRel.SourceRelation.Checked.CanonicalEntry.read_iff
#check RegexRel.SourceRelation.Checked.CanonicalEntry.Ordinary.no_expansion
#check RegexRel.SourceRelation.Checked.CanonicalEntry.Ordinary.decoded
#check RegexRel.SourceRelation.Checked.CanonicalEntry.select_iff
#check RegexRel.SourceRelation.Checked.CanonicalEntry.run_ok_iff
#check RegexRel.SourceRelation.Checked.CanonicalEntry.run_error_iff
#check RegexRel.SourceRelation.Checked.CanonicalEntry.source
#check RegexRel.SourceRelation.Checked.CanonicalEntry.agrees
#check RegexRel.SourceRelation.Checked.CanonicalEntry.reversed
#check RegexRel.SourceRelation.Checked.CanonicalEntry.wrong_policy
#check RegexRel.SourceRelation.Checked.CanonicalEntry.dispatch_bound
#check RegexRel.SourceRelation.Checked.CanonicalFailures.loaded_command
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_iff
#check RegexRel.SourceRelation.Checked.CanonicalFailures.config_iff
#check RegexRel.SourceRelation.Checked.CanonicalFailures.run_iff
#check RegexRel.SourceRelation.Checked.CanonicalFailures.config_source
#check RegexRel.SourceRelation.Checked.CanonicalFailures.source
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_launch
#check RegexRel.SourceRelation.Checked.CanonicalFailures.config_launch
#check RegexRel.SourceRelation.Checked.CanonicalFailures.startup_has_no_frontend
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_receipts
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_full
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_abort
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_short
#check RegexRel.SourceRelation.Checked.CanonicalFailures.frontend_order
#check RegexRel.SourceRelation.Checked.CanonicalFailures.verify_frontend_iff
#check RegexRel.SourceRelation.Checked.CanonicalFailures.inconsistent_side
#check RegexRel.SourceRelation.Checked.CanonicalPhases.components
#check RegexRel.SourceRelation.Checked.CanonicalPhases.append_unread
#check RegexRel.SourceRelation.Checked.phase_trace_agrees
#check RegexRel.SourceRelation.Checked.CanonicalProcess.ordinary_iff
#check RegexRel.SourceRelation.Checked.CanonicalProcess.diagnostic_source
#check RegexRel.SourceRelation.Checked.CanonicalProcess.issue_exact
#check RegexRel.SourceRelation.Checked.CanonicalProcess.ordinary_agrees
#check RegexRel.SourceRelation.Checked.CanonicalProcess.ordinary_complete
#check RegexRel.SourceRelation.Checked.CanonicalProcess.witness_fields
#check RegexRel.SourceRelation.Checked.CanonicalProcess.delivered_order
#check RegexRel.SourceRelation.Checked.CanonicalProcess.append_unread
#check RegexRel.SourceRelation.Checked.CanonicalProcess.policy_code
#check RegexRel.SourceRelation.Checked.CanonicalProcess.short_write
#check RegexRel.SourceRelation.Checked.CanonicalProcess.aborted_write
#check RegexRel.SourceRelation.Checked.canonical_process_sound
#check RegexRel.SourceRelation.Checked.canonical_process_complete
#check RegexRel.SourceRelation.Checked.CanonicalRender.script_exact
#check RegexRel.SourceRelation.Checked.CanonicalRender.frame_exact
#check RegexRel.SourceRelation.Checked.CanonicalRender.detailed_exact
#check RegexRel.SourceRelation.Checked.CanonicalRender.compact_original
#check RegexRel.SourceRelation.Checked.CanonicalRender.compact_guarded
#check RegexRel.SourceRelation.Checked.CanonicalRender.json_exact
#check RegexRel.SourceRelation.Checked.CanonicalRender.heading_lf
#check RegexRel.SourceRelation.Checked.CanonicalRender.final_lf
#check RegexRel.SourceRelation.Checked.CanonicalRender.json_patch_order
#check RegexRel.SourceRelation.Checked.CanonicalWitnessFault.seen
#check RegexRel.SourceRelation.Checked.CanonicalWitnessFault.order
#check RegexRel.SourceRelation.Checked.CanonicalWitnessFault.issued
#check RegexRel.SourceRelation.Checked.CommandSchedule.total
#check RegexRel.SourceRelation.Checked.CommandSchedule.necessary
#check RegexRel.SourceRelation.Checked.CommandSchedule.sufficient
#check RegexRel.SourceRelation.Checked.CommandSchedule.compatible_iff
#check RegexRel.SourceRelation.Checked.CommandSchedule.ordinary_iff
#check RegexRel.SourceRelation.Checked.CommandSchedule.published
#check RegexRel.SourceRelation.Checked.FrontendReturn.resume_exact
#check RegexRel.SourceRelation.Checked.FrontendReturn.recheck_exact
#check RegexRel.SourceRelation.Checked.FrontendReturn.first_error
#check RegexRel.SourceRelation.Checked.FrontendReturn.second_error
#check RegexRel.SourceRelation.Checked.FrontendReturn.unary_error
#check RegexRel.SourceRelation.Checked.FrontendReturn.original_error
#check RegexRel.SourceRelation.Checked.FrontendReturn.projects
#check RegexRel.SourceRelation.Checked.FrontendReturn.return_early_exact
#check RegexRel.SourceRelation.Checked.JoinedCommand.preparation
#check RegexRel.SourceRelation.Checked.JoinedCommand.search
#check RegexRel.SourceRelation.Checked.JoinedCommand.analysis
#check RegexRel.SourceRelation.Checked.JoinedCommand.analyze_none
#check RegexRel.SourceRelation.Checked.JoinedCommand.continuation
#check RegexRel.SourceRelation.Checked.JoinedCommand.ordinary_exact
#check RegexRel.SourceRelation.Checked.JoinedCommand.run_exact
#check RegexRel.SourceRelation.Checked.JoinedCommand.read_exact
#check RegexRel.SourceRelation.Checked.JoinedCommand.shared
#check RegexRel.SourceRelation.Checked.JoinedCommand.complete
#check RegexRel.SourceRelation.Checked.JoinedCommand.delivered
#check RegexRel.SourceRelation.Checked.SharedFrontend.common_image
#check RegexRel.SourceRelation.Checked.SharedFrontend.grammar
#check RegexRel.SourceRelation.Checked.SharedFrontend.compiled
#check RegexRel.SourceRelation.Checked.SharedFrontend.match_graph
#check RegexRel.SourceRelation.Checked.SharedFrontend.subject
#check RegexRel.SourceRelation.Checked.SharedFrontend.prefix_graph
#check RegexRel.SourceRelation.Checked.TextEntry.calls_bound
#check RegexRel.SourceRelation.Checked.TextEntry.select_if
#check RegexRel.SourceRelation.Checked.TextEntry.select_exact
#check RegexRel.SourceRelation.Checked.TextEntry.rejects_inner
#check RegexRel.SourceRelation.Checked.TextEntry.rejects_orientation
#check RegexRel.SourceRelation.Checked.TextEntry.rejects_zero
#check RegexRel.SourceRelation.Checked.TextEntry.resume_exact
#check RegexRel.SourceRelation.Checked.TextEntry.report_exact
#check RegexRel.SourceRelation.Checked.TextEntry.captures
#check RegexRel.SourceRelation.Checked.TextEntry.rejects_mismatched_cli
#check RegexRel.SourceRelation.Checked.TextPreparation.parse_at_exact
#check RegexRel.SourceRelation.Checked.TextPreparation.read_exact
#check RegexRel.SourceRelation.Checked.TextPreparation.read_pipeline
#check RegexRel.SourceRelation.Checked.TextPreparation.operand_exact
#check RegexRel.SourceRelation.Checked.TextPreparation.build_exact
#check RegexRel.SourceRelation.Checked.TextPreparation.run_exact
#check RegexRel.SourceRelation.Checked.TextPreparation.read_source_pipeline
#check RegexRel.SourceRelation.Checked.TextPreparation.checked_ready
#check RegexRel.SourceRelation.Checked.TextPreparation.selected_ready
#check RegexRel.SourceRelation.Checked.TextPreparation.first_error
#check RegexRel.SourceRelation.Checked.TextPreparation.second_error
#check RegexRel.SourceRelation.Checked.TextPreparation.ready_model
#check RegexRel.SourceRelation.Checked.TextPreparation.same_preparation
#check RegexRel.SourceRelation.Checked.TextPreparation.computed
#check RegexRel.SourceRelation.Checked.TextPreparation.unary_operand
#check RegexRel.SourceRelation.Checked.TextPreparation.pair_operands
#check RegexRel.SourceRelation.Checked.preparation_refines

-- Compiler refusal and the state left by the accepted operations
#check RegexRel.SourceMatch.Trust.CompilerRollback.Tracks.pure
#check RegexRel.SourceMatch.Trust.CompilerRollback.Tracks.bind
#check RegexRel.SourceMatch.Trust.CompilerRollback.paid_admitted
#check RegexRel.SourceMatch.Trust.CompilerRollback.Tracks.denied
#check RegexRel.SourceMatch.Trust.CompilerRollback.build_tracks
#check RegexRel.SourceMatch.Trust.CompilerRollback.for_tree_tracks
#check RegexRel.SourceMatch.Trust.CompilerRollback.refusal_exact

-- Witness validation and analyzer returns
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.report_decoded
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.pinned_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.discriminant_equal
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.makeUnsupported_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.finish_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.library_code
#check RegexRel.SourceMatch.Trust.LeafAnalyzeReturns.finish_decoded
#check RegexRel.SourceMatch.Trust.LeafAnalyzeValidation.pinned_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeValidation.run_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeValidation.finishValidation_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeValidation.library_decode
#check RegexRel.SourceMatch.Trust.LeafAnalyzeValidation.finishValidation_decoded
#check RegexRel.SourceMatch.Trust.LeafDotFrames.pinned_exact
#check RegexRel.SourceMatch.Trust.LeafDotFrames.decode_bound
#check RegexRel.SourceMatch.Trust.LeafDotFrames.newline_exact
#check RegexRel.SourceMatch.Trust.LeafDotFrames.execute_exact
#check RegexRel.SourceMatch.Trust.LeafDotFrames.run_exact
#check RegexRel.SourceMatch.Trust.LeafDotFrames.expected_rows
#check RegexRel.SourceMatch.Trust.LeafDotFrames.admitted_exact
#check RegexRel.SourceMatch.Trust.LeafDotFrames.parsed_exact
#check RegexRel.SourceMatch.Trust.LeafDotFrames.run_decoded
#check RegexRel.SourceMatch.Trust.LeafDotFrames.library_body
#check RegexRel.SourceMatch.Trust.LeafDotFrames.library_run
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.verdict_tags_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.pinned_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.message_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.compare_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.execute_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.run_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.library_code
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.validate_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.analyze_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.mismatch_retains
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.mismatch_residual
#check RegexRel.SourceMatch.Trust.ParserFrames.Image
#check RegexRel.SourceMatch.Trust.ParserFrames.Event
#check RegexRel.SourceMatch.Trust.ParserFrames.raw
#check RegexRel.SourceMatch.Trust.ParserFrames.Event.drops
#check RegexRel.SourceMatch.Trust.ParserFrames.Event.mk
#check RegexRel.SourceMatch.Trust.ParserFrames.Event.pc
#check RegexRel.SourceMatch.Trust.ParserFrames.Event.pos
#check RegexRel.SourceMatch.Trust.ParserFrames.Event.routine
#check RegexRel.SourceMatch.Trust.ParserFrames.Image.base
#check RegexRel.SourceMatch.Trust.ParserFrames.Image.faults
#check RegexRel.SourceMatch.Trust.ParserFrames.Image.mk
#check RegexRel.SourceMatch.Trust.ParserFrames.instCoeImageImage
#check RegexRel.SourceMatch.Trust.ParserFrames.instDecidableEqEvent
#check RegexRel.SourceMatch.Trust.ParserFrames.instReprEvent

-- Parser cleanup and the complete forward Match result
#check RegexRel.SourceMatch.Trust.AtomFrames.literal
#check RegexRel.SourceMatch.Trust.AtomFrames.direct
#check RegexRel.SourceMatch.Trust.AtomFrames.direct_return
#check RegexRel.SourceMatch.Trust.AtomFrames.run
#check RegexRel.SourceMatch.Trust.AtomFrames.ordinary_target
#check RegexRel.SourceMatch.Trust.AtomFrames.run_literal
#check RegexRel.SourceMatch.Trust.AtomFrames.unconditional_leaf
#check RegexRel.SourceMatch.Trust.AtomFrames.project_literal
#check RegexRel.SourceMatch.Trust.AtomFrames.diagnostic
#check RegexRel.SourceMatch.Trust.FrameHistory.pushed
#check RegexRel.SourceMatch.Trust.FrameHistory.localEvents
#check RegexRel.SourceMatch.Trust.FrameHistory.projectFrom
#check RegexRel.SourceMatch.Trust.FrameHistory.project
#check RegexRel.SourceMatch.Trust.FrameHistory.malformed_releases
#check RegexRel.SourceMatch.Trust.FrameHistory.cur
#check RegexRel.SourceMatch.Trust.FrameHistory.layer
#check RegexRel.SourceMatch.Trust.FrameHistory.concat
#check RegexRel.SourceMatch.Trust.FrameHistory.events
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate
#check RegexRel.SourceMatch.Trust.FrameMatch.certify
#check RegexRel.SourceMatch.Trust.FrameMatch.image
#check RegexRel.SourceMatch.Trust.FrameMatch.project
#check RegexRel.SourceMatch.Trust.FrameMatch.child_projection
#check RegexRel.SourceMatch.Trust.FrameMatch.parser_exact
#check RegexRel.SourceMatch.Trust.FrameMatch.prepare
#check RegexRel.SourceMatch.Trust.FrameMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.FrameMatch.run
#check RegexRel.SourceMatch.Trust.FrameMatch.run_exact
#check RegexRel.SourceMatch.Trust.FrameMatch.execute
#check RegexRel.SourceMatch.Trust.FrameMatch.full_return
#check RegexRel.SourceMatch.Trust.FrameMatch.malformed
#check RegexRel.SourceMatch.Trust.FrameMatch.returned_analysis
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate.base
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate.decoded
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate.exits
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate.faults
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate.mk
#check RegexRel.SourceMatch.Trust.FrameMatch.Certificate.number
#check RegexRel.SourceMatch.Trust.FrameOwnership.key
#check RegexRel.SourceMatch.Trust.FrameOwnership.childSite
#check RegexRel.SourceMatch.Trust.FrameOwnership.sites
#check RegexRel.SourceMatch.Trust.FrameOwnership.calls
#check RegexRel.SourceMatch.Trust.FrameOwnership.children_calls
#check RegexRel.SourceMatch.Trust.FrameOwnership.inventory
#check RegexRel.SourceMatch.Trust.FrameOwnership.child_drops
#check RegexRel.SourceMatch.Trust.FrameOwnership.releases
#check RegexRel.SourceMatch.Trust.FrameOwnership.cleanup
#check RegexRel.SourceMatch.Trust.ParserLimits.cursor
#check RegexRel.SourceMatch.Trust.ParserLimits.seed
#check RegexRel.SourceMatch.Trust.ParserLimits.Stop
#check RegexRel.SourceMatch.Trust.ParserLimits.beginCalls
#check RegexRel.SourceMatch.Trust.ParserLimits.cursor_stop
#check RegexRel.SourceMatch.Trust.ParserLimits.first_stop
#check RegexRel.SourceMatch.Trust.ParserLimits.entered
#check RegexRel.SourceMatch.Trust.ParserLimits.seed_prefix
#check RegexRel.SourceMatch.Trust.ParserLimits.reference_stop
#check RegexRel.SourceMatch.Trust.ParserLimits.peak
#check RegexRel.SourceMatch.Trust.ParserLimits.withIndex
#check RegexRel.SourceMatch.Trust.ParserLimits.index_stop
#check RegexRel.SourceMatch.Trust.ParserLimits.index_paid
#check RegexRel.SourceMatch.Trust.ParserLimits.index_first
#check RegexRel.SourceMatch.Trust.ParserLimits.Stop.admitted
#check RegexRel.SourceMatch.Trust.ParserLimits.Stop.liveCursor
#check RegexRel.SourceMatch.Trust.ParserLimits.Stop.mk
#check RegexRel.SourceMatch.Trust.ParserLimits.Stop.refused
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Lower
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Family
#check RegexRel.SourceMatch.Trust.RecursiveFrames.examples
#check RegexRel.SourceMatch.Trust.RecursiveFrames.lower_admitted
#check RegexRel.SourceMatch.Trust.RecursiveFrames.fits
#check RegexRel.SourceMatch.Trust.RecursiveFrames.fuel
#check RegexRel.SourceMatch.Trust.RecursiveFrames.room
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Receipt
#check RegexRel.SourceMatch.Trust.RecursiveFrames.atExit
#check RegexRel.SourceMatch.Trust.RecursiveFrames.finish
#check RegexRel.SourceMatch.Trust.RecursiveFrames.attach
#check RegexRel.SourceMatch.Trust.RecursiveFrames.fromCursor
#check RegexRel.SourceMatch.Trust.RecursiveFrames.entry
#check RegexRel.SourceMatch.Trust.RecursiveFrames.checked_prefix
#check RegexRel.SourceMatch.Trust.RecursiveFrames.reached
#check RegexRel.SourceMatch.Trust.RecursiveFrames.outer_steps
#check RegexRel.SourceMatch.Trust.RecursiveFrames.tree
#check RegexRel.SourceMatch.Trust.RecursiveFrames.anchors_clear
#check RegexRel.SourceMatch.Trust.RecursiveFrames.finish_literal
#check RegexRel.SourceMatch.Trust.RecursiveFrames.success
#check RegexRel.SourceMatch.Trust.RecursiveFrames.diagnostic
#check RegexRel.SourceMatch.Trust.RecursiveFrames.failure
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Receipt.hints
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Receipt.mk
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Receipt.nested
#check RegexRel.SourceMatch.Trust.RecursiveFrames.Receipt.outer
#check RegexRel.SourceMatch.Trust.RepeatFrames.literal
#check RegexRel.SourceMatch.Trust.RepeatFrames.malformed
#check RegexRel.SourceMatch.Trust.RepeatFrames.plainEvents
#check RegexRel.SourceMatch.Trust.RepeatFrames.badEvents
#check RegexRel.SourceMatch.Trust.RepeatFrames.transfer
#check RegexRel.SourceMatch.Trust.RepeatFrames.finish
#check RegexRel.SourceMatch.Trust.RepeatFrames.after
#check RegexRel.SourceMatch.Trust.RepeatFrames.run
#check RegexRel.SourceMatch.Trust.RepeatFrames.tail_length
#check RegexRel.SourceMatch.Trust.RepeatFrames.open_brace
#check RegexRel.SourceMatch.Trust.RepeatFrames.read_two
#check RegexRel.SourceMatch.Trust.RepeatFrames.braces_bad
#check RegexRel.SourceMatch.Trust.RepeatFrames.byte_span
#check RegexRel.SourceMatch.Trust.RepeatFrames.diagnostic
#check RegexRel.SourceMatch.Trust.RepeatFrames.look_edge
#check RegexRel.SourceMatch.Trust.RepeatFrames.run_plain
#check RegexRel.SourceMatch.Trust.RepeatFrames.run_bad
#check RegexRel.SourceMatch.Trust.RepeatFrames.project_plain
#check RegexRel.SourceMatch.Trust.RepeatFrames.project_bad
#check RegexRel.SourceMatch.Trust.RepeatFrames.cleanup_plain
#check RegexRel.SourceMatch.Trust.RepeatFrames.cleanup_bad
#check RegexRel.SourceMatch.Trust.VectorFrames.suffix
#check RegexRel.SourceMatch.Trust.VectorFrames.Admitted
#check RegexRel.SourceMatch.Trust.VectorFrames.head_drop
#check RegexRel.SourceMatch.Trust.VectorFrames.drop_step
#check RegexRel.SourceMatch.Trust.VectorFrames.admitted_lookahead
#check RegexRel.SourceMatch.Trust.VectorFrames.literal_decision
#check RegexRel.SourceMatch.Trust.VectorFrames.eof_decision
#check RegexRel.SourceMatch.Trust.VectorFrames.cursor
#check RegexRel.SourceMatch.Trust.VectorFrames.Return
#check RegexRel.SourceMatch.Trust.VectorFrames.leave
#check RegexRel.SourceMatch.Trust.VectorFrames.prepend
#check RegexRel.SourceMatch.Trust.VectorFrames.finish
#check RegexRel.SourceMatch.Trust.VectorFrames.scan
#check RegexRel.SourceMatch.Trust.VectorFrames.resume
#check RegexRel.SourceMatch.Trust.VectorFrames.run
#check RegexRel.SourceMatch.Trust.VectorFrames.pieces
#check RegexRel.SourceMatch.Trust.VectorFrames.children
#check RegexRel.SourceMatch.Trust.VectorFrames.concatEvent
#check RegexRel.SourceMatch.Trust.VectorFrames.altEvent
#check RegexRel.SourceMatch.Trust.VectorFrames.history
#check RegexRel.SourceMatch.Trust.VectorFrames.expected
#check RegexRel.SourceMatch.Trust.VectorFrames.finish_exact
#check RegexRel.SourceMatch.Trust.VectorFrames.reject_moved_concat_flag
#check RegexRel.SourceMatch.Trust.VectorFrames.reject_empty_alt_flag
#check RegexRel.SourceMatch.Trust.VectorFrames.reject_duplicate_part
#check RegexRel.SourceMatch.Trust.VectorFrames.reject_swapped_alt_target
#check RegexRel.SourceMatch.Trust.VectorFrames.pieces_end
#check RegexRel.SourceMatch.Trust.VectorFrames.seqAnswer
#check RegexRel.SourceMatch.Trust.VectorFrames.scanAnswer
#check RegexRel.SourceMatch.Trust.VectorFrames.scan_exact
#check RegexRel.SourceMatch.Trust.VectorFrames.layer_shape
#check RegexRel.SourceMatch.Trust.VectorFrames.run_shape
#check RegexRel.SourceMatch.Trust.VectorFrames.run_exact

-- First denied charge and retained operands
#check RegexRel.SourceMatch.Trust.CostProjection.retained
#check RegexRel.SourceMatch.Trust.CostProjection.trail
#check RegexRel.SourceMatch.Trust.CostProjection.measured
#check RegexRel.SourceMatch.Trust.FramePrefix.call
#check RegexRel.SourceMatch.Trust.FramePrefix.build
#check RegexRel.SourceMatch.Trust.FramePrefix.run
#check RegexRel.SourceMatch.Trust.FramePrefix.call_exact
#check RegexRel.SourceMatch.Trust.FramePrefix.run_exact
#check RegexRel.SourceMatch.Trust.FramePrefix.both_graphs
#check RegexRel.SourceMatch.Trust.FramePrefix.left_stop
#check RegexRel.SourceMatch.Trust.FramePrefix.right_stop
#check RegexRel.SourceMatch.Trust.FramePrefix.right_syntax
#check RegexRel.SourceMatch.Trust.LiteralCosts.finish
#check RegexRel.SourceMatch.Trust.LiteralCosts.cuts
#check RegexRel.SourceMatch.Trust.LiteralCosts.pushes
#check RegexRel.SourceMatch.Trust.LiteralCosts.summary
#check RegexRel.SourceMatch.Trust.LiteralCosts.concat_cost
#check RegexRel.SourceMatch.Trust.LiveBudget.Site
#check RegexRel.SourceMatch.Trust.LiveBudget.Request
#check RegexRel.SourceMatch.Trust.LiveBudget.Output
#check RegexRel.SourceMatch.Trust.LiveBudget.Output.record
#check RegexRel.SourceMatch.Trust.LiveBudget.charge
#check RegexRel.SourceMatch.Trust.LiveBudget.scan
#check RegexRel.SourceMatch.Trust.LiveBudget.run
#check RegexRel.SourceMatch.Trust.LiveBudget.View
#check RegexRel.SourceMatch.Trust.LiveBudget.view
#check RegexRel.SourceMatch.Trust.LiveBudget.step
#check RegexRel.SourceMatch.Trust.LiveBudget.follow
#check RegexRel.SourceMatch.Trust.LiveBudget.observe
#check RegexRel.SourceMatch.Trust.LiveBudget.followed
#check RegexRel.SourceMatch.Trust.LiveBudget.charges
#check RegexRel.SourceMatch.Trust.LiveBudget.scan_exact
#check RegexRel.SourceMatch.Trust.LiveBudget.run_exact
#check RegexRel.SourceMatch.Trust.LiveBudget.accepted
#check RegexRel.SourceMatch.Trust.LiveBudget.refused
#check RegexRel.SourceMatch.Trust.LiveBudget.projection
#check RegexRel.SourceMatch.Trust.LiveBudget.first_stop
#check RegexRel.SourceMatch.Trust.LiveBudget.paid
#check RegexRel.SourceMatch.Trust.LiveBudget.Output.mk
#check RegexRel.SourceMatch.Trust.LiveBudget.Output.paid
#check RegexRel.SourceMatch.Trust.LiveBudget.Output.result
#check RegexRel.SourceMatch.Trust.LiveBudget.Request.bytes
#check RegexRel.SourceMatch.Trust.LiveBudget.Request.mk
#check RegexRel.SourceMatch.Trust.LiveBudget.Request.pending
#check RegexRel.SourceMatch.Trust.LiveBudget.Request.site
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.atom
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.cursor
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.endAlt
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.endConcat
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.grow
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.popBranch
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.repeat
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.returnTree
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.seedMove
#check RegexRel.SourceMatch.Trust.LiveBudget.Site.unwindConcat
#check RegexRel.SourceMatch.Trust.LiveBudget.instBEqSite
#check RegexRel.SourceMatch.Trust.LiveBudget.instReprSite
#check RegexRel.SourceRelation.Checked.SidedFrames.Admits
#check RegexRel.SourceRelation.Checked.SidedFrames.common_image
#check RegexRel.SourceRelation.Checked.SidedFrames.parse
#check RegexRel.SourceRelation.Checked.SidedFrames.parse_exact
#check RegexRel.SourceRelation.Checked.SidedFrames.parseAt
#check RegexRel.SourceRelation.Checked.SidedFrames.parse_at_exact
#check RegexRel.SourceRelation.Checked.SidedFrames.read
#check RegexRel.SourceRelation.Checked.SidedFrames.read_exact
#check RegexRel.SourceRelation.Checked.SidedFrames.left_failure

-- Relation analysis and publication
#check RegexRel.SourceRelation.Checked.FrameCommand.Image
#check RegexRel.SourceRelation.Checked.FrameCommand.load
#check RegexRel.SourceRelation.Checked.FrameCommand.match_graph
#check RegexRel.SourceRelation.Checked.FrameCommand.prepare
#check RegexRel.SourceRelation.Checked.FrameCommand.prepare_exact
#check RegexRel.SourceRelation.Checked.FrameCommand.start
#check RegexRel.SourceRelation.Checked.FrameCommand.analysis
#check RegexRel.SourceRelation.Checked.FrameCommand.analysis_exact
#check RegexRel.SourceRelation.Checked.FrameCommand.continueAt
#check RegexRel.SourceRelation.Checked.FrameCommand.ordinary
#check RegexRel.SourceRelation.Checked.FrameCommand.run
#check RegexRel.SourceRelation.Checked.FrameCommand.read
#check RegexRel.SourceRelation.Checked.FrameCommand.run_exact
#check RegexRel.SourceRelation.Checked.FrameCommand.published
#check RegexRel.SourceRelation.Checked.FrameCommand.Image.blocks
#check RegexRel.SourceRelation.Checked.FrameCommand.Image.frames
#check RegexRel.SourceRelation.Checked.FrameCommand.Image.mk

-- Recursive parsing and character classes
#check RegexRel.SourceMatch.Trust.BarConcat.no_bar
#check RegexRel.SourceMatch.Trust.BarConcat.stop_iff
#check RegexRel.SourceMatch.Trust.BarConcat.decision
#check RegexRel.SourceMatch.Trust.BarConcat.available
#check RegexRel.SourceMatch.Trust.BarConcat.next_arm
#check RegexRel.SourceMatch.Trust.BranchTrace.absent
#check RegexRel.SourceMatch.Trust.BranchTrace.zero_error
#check RegexRel.SourceMatch.Trust.BranchTrace.combine
#check RegexRel.SourceMatch.Trust.BranchTrace.seeded
#check RegexRel.SourceMatch.Trust.ClassEntry.incomplete_exact
#check RegexRel.SourceMatch.Trust.ClassEntry.complete_exact
#check RegexRel.SourceMatch.Trust.ClassEntry.select_observe
#check RegexRel.SourceMatch.Trust.ClassEntry.select_read
#check RegexRel.SourceMatch.Trust.ClassEntry.select_progress
#check RegexRel.SourceMatch.Trust.ClassEntry.negation_progress
#check RegexRel.SourceMatch.Trust.ClassEntry.select_reached
#check RegexRel.SourceMatch.Trust.ClassEntry.select_typed
#check RegexRel.SourceMatch.Trust.ClassEntry.Read.legacy_view
#check RegexRel.SourceMatch.Trust.ClassEntry.select_legacy
#check RegexRel.SourceMatch.Trust.ClassEntrySpans.offset_exact
#check RegexRel.SourceMatch.Trust.ClassEntrySpans.span_exact
#check RegexRel.SourceMatch.Trust.ClassEntrySpans.eof_span
#check RegexRel.SourceMatch.Trust.ClassEntrySpans.combine_exact
#check RegexRel.SourceMatch.Trust.ClassEntrySpans.abort_at
#check RegexRel.SourceMatch.Trust.ClassFrames.scan_at
#check RegexRel.SourceMatch.Trust.ClassFrames.scan_projects
#check RegexRel.SourceMatch.Trust.ClassFrames.close_tree_return
#check RegexRel.SourceMatch.Trust.ClassFrames.finish_return
#check RegexRel.SourceMatch.Trust.ClassFrames.enter_bracket
#check RegexRel.SourceMatch.Trust.ClassFrames.decode_err
#check RegexRel.SourceMatch.Trust.ClassFrames.erase_canonical
#check RegexRel.SourceMatch.Trust.ClassFrames.erase_run
#check RegexRel.SourceMatch.Trust.ClassFramesInventory.failure
#check RegexRel.SourceMatch.Trust.ClassFramesInventory.failure_reached
#check RegexRel.SourceMatch.Trust.ClassFramesInventory.replace_unit
#check RegexRel.SourceMatch.Trust.ClassFramesInventory.replace_range
#check RegexRel.SourceMatch.Trust.ClassFramesInventory.replacement
#check RegexRel.SourceMatch.Trust.ClassFrames.scan_no_fallback
#check RegexRel.SourceMatch.Trust.ClassFrames.final_cursor_ge
#check RegexRel.SourceMatch.Trust.ClassFrames.returns_terminal
#check RegexRel.SourceMatch.Trust.ClassFrames.only_class
#check RegexRel.SourceMatch.Trust.ClassFramesRows.merge_rows
#check RegexRel.SourceMatch.Trust.ClassFramesRows.publish_rows
#check RegexRel.SourceMatch.Trust.ClassFramesRows.normalized_ext
#check RegexRel.SourceMatch.Trust.ClassFramesRows.lower_meaning
#check RegexRel.SourceMatch.Trust.ClassFramesRows.publish_congr
#check RegexRel.SourceMatch.Trust.ClassLiveWalk.merge_capacity
#check RegexRel.SourceMatch.Trust.ClassLiveWalk.replace_buffer
#check RegexRel.SourceMatch.Trust.ClassLiveWalk.limit_prefix
#check RegexRel.SourceMatch.Trust.ClassLiveWalk.prefix_view
#check RegexRel.SourceMatch.Trust.ClassLiveWalk.limit_walk
#check RegexRel.SourceMatch.Trust.ClassLoopFrames.walk_projects
#check RegexRel.SourceMatch.Trust.ClassLoopFrames.Rows.meaning
#check RegexRel.SourceMatch.Trust.ClassLoopFrames.Rows.published
#check RegexRel.SourceMatch.Trust.ClassLoopProgress.walk_follows
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.construct_exact
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.failure_exact
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.local_fallback_exact
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.walk_exact
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.scan_exact
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.run_exact
#check RegexRel.SourceMatch.Trust.LeafClassDiagnostics.erase_run
#check RegexRel.SourceMatch.Trust.LeafDotCall.pinned_exact
#check RegexRel.SourceMatch.Trust.LeafDotCall.run_exact
#check RegexRel.SourceMatch.Trust.LeafDotCall.parsed_exact
#check RegexRel.SourceMatch.Trust.LeafDotCall.decode_bound
#check RegexRel.SourceMatch.Trust.LeafErrorExec.run_exact
#check RegexRel.SourceMatch.Trust.LeafEscapeFrames.read_exact
#check RegexRel.SourceMatch.Trust.LeafFrames.selector_exact
#check RegexRel.SourceMatch.Trust.LeafFrames.start_edge
#check RegexRel.SourceMatch.Trust.LeafFrames.missing_edge
#check RegexRel.SourceMatch.Trust.LeafFrames.missing_exact
#check RegexRel.SourceMatch.Trust.LeafFrames.dispatch_result
#check RegexRel.SourceMatch.Trust.LeafFrames.dispatch_exact
#check RegexRel.SourceMatch.Trust.LeafRootDiagnostics.construct_exact
#check RegexRel.SourceMatch.Trust.LeafRootDiagnostics.trailing_exact
#check RegexRel.SourceMatch.Trust.LeafRootDiagnostics.anchors_exact
#check RegexRel.SourceMatch.Trust.LeafRootDiagnostics.finish_exact
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.close_erase
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.close_hasLast
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.read_agrees
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.enter_agrees
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.read_erase
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.read_tuples
#check RegexRel.SourceMatch.Trust.NativeQuantBounds.read_span
#check RegexRel.SourceMatch.Trust.NativeQuantFuel.reference_extent
#check RegexRel.SourceMatch.Trust.NativeQuantFuel.agree
#check RegexRel.SourceMatch.Trust.NativeQuantFuel.grammar_exact
#check RegexRel.SourceMatch.Trust.NativeQuantFuel.parse_exact
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.pinned_code
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.checked
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.Code.make_exact
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.Code.join_exact
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.transfer_exact
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.after_bounds_exact
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.run_exact
#check RegexRel.SourceMatch.Trust.NativeQuantSpan.lift_exact
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.concat_tree_exact
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.cat_finish_agrees
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.alt_finish_agrees
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.cat_agrees
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.branches_agree
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.alternate_agrees
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.from_raw_ok
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.cleanup_layer_output
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.layer_agrees
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.native_leaf_value
#check RegexRel.SourceMatch.Trust.NativeVectorFrames.grammar_agrees
#check RegexRel.SourceMatch.Trust.NestedFrames.branches_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.alternate_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.erase_class_call
#check RegexRel.SourceMatch.Trust.NestedFrames.atom_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.assemble_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.cat_finish_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.concat_decision
#check RegexRel.SourceMatch.Trust.NestedFrames.cat_exact
#check RegexRel.SourceMatch.Trust.NestedEntry.parseWith_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.erase_before
#check RegexRel.SourceMatch.Trust.NestedFrames.obtain_run
#check RegexRel.SourceMatch.Trust.NestedFuel.leaf_step
#check RegexRel.SourceMatch.Trust.NestedFuel.cat_step
#check RegexRel.SourceMatch.Trust.NestedFuel.branches_step
#check RegexRel.SourceMatch.Trust.NestedFuel.alt_step
#check RegexRel.SourceMatch.Trust.NestedFuel.agree
#check RegexRel.SourceMatch.Trust.NestedFuel.grammar_exact
#check RegexRel.SourceMatch.Trust.NestedFuel.bracket_exact
#check RegexRel.SourceMatch.Trust.NestedFuel.parse_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.group_exact
#check RegexRel.SourceMatch.Trust.NestedFrames.quantifier_agreement
#check RegexRel.SourceMatch.Trust.NestedFrames.layer_exact
#check RegexRel.SourceMatch.Trust.NestedProgress.repeat_le
#check RegexRel.SourceMatch.Trust.NestedProgress.lift_progress
#check RegexRel.SourceMatch.Trust.NestedProgress.moved
#check RegexRel.SourceMatch.Trust.OnlineCursorLeaf.escape_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorLeaf.literal_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorLeaf.leaf_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorLeaf.value_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.scan_rows
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.arithmetic_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.decimal_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.number_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.delim_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.close_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.braces_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.quant_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.suffix_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorRepeat.repeat_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.read_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.stop_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.concat_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.alt_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.group_end_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.group_prefix_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.complete_exact
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.indexed_characters
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.collected
#check RegexRel.SourceMatch.Trust.OnlineCursorSteps.collected_length
#check RegexRel.SourceMatch.Trust.OnlineCuts.issue_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.observe_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.charge_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.done_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.hold_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.inspect_after
#check RegexRel.SourceMatch.Trust.OnlineCuts.view_follow
#check RegexRel.SourceMatch.Trust.OnlineCuts.after_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.atom_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.concat_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.branches_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.alt_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.layer_exact
#check RegexRel.SourceMatch.Trust.OnlineCuts.cursor_atom_eq
#check RegexRel.SourceMatch.Trust.OnlineCuts.cursor_concat_eq
#check RegexRel.SourceMatch.Trust.OnlineCuts.cursor_branches_eq
#check RegexRel.SourceMatch.Trust.OnlineCuts.cursor_alt_eq
#check RegexRel.SourceMatch.Trust.OnlineCuts.cursor_layer_eq
#check RegexRel.SourceMatch.Trust.OnlineCuts.cursor_layer_exact
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.selected_set
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.escape_bytes
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.escape_exact
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.atom_leaf
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.group_zero
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.atom_group
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.demand_dot
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.demand_escape
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.demand_zero
#check RegexRel.SourceMatch.Trust.OnlineLeafDemand.exact_demand
#check RegexRel.SourceMatch.Trust.OnlinePublication.pushes_exact
#check RegexRel.SourceMatch.Trust.OnlinePublication.publish_exact
#check RegexRel.SourceMatch.Trust.OnlinePublication.ignores_suffix
#check RegexRel.SourceMatch.Trust.OnlinePublication.handoff_exact
#check RegexRel.SourceMatch.Trust.OnlinePublication.charge_exact
#check RegexRel.SourceMatch.Trust.OnlinePublication.finish_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.brace_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.digits_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.diagnosed_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.number_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.resume_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.delimiter_failure_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.lower_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.enforce_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.close_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.read_exact
#check RegexRel.SourceMatch.Trust.QuantBraceFrames.enter_exact
#check RegexRel.SourceMatch.Trust.QuantFrames.transferred_tree_exact
#check RegexRel.SourceMatch.Trust.QuantFrames.joined_span
#check RegexRel.SourceMatch.Trust.QuantFrames.quantifier_exact
#check RegexRel.SourceMatch.Trust.QuantFrames.lift_exact

-- Return sites, call identity and release order
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.record
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.local_bind
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.local_call
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.targets
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.dispatch
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.finish_group
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.group
#check RegexRel.SourceMatch.Trust.BranchAtomCalls.atom
#check RegexRel.SourceMatch.Trust.BranchCallIdentity.native_grammar_unique
#check RegexRel.SourceMatch.Trust.BranchCallIdentity.slot_once
#check RegexRel.SourceMatch.Trust.BranchClassCalls.terminal_rows
#check RegexRel.SourceMatch.Trust.BranchClassCalls.identity
#check RegexRel.SourceMatch.Trust.BranchClassCalls.forwarded
#check RegexRel.SourceMatch.Trust.BranchTrace.one
#check RegexRel.SourceMatch.Trust.BranchTrace.after
#check RegexRel.SourceMatch.Trust.BranchTrace.after_error
#check RegexRel.SourceMatch.Trust.BranchTrace.shows_bind
#check RegexRel.SourceMatch.Trust.BranchTrace.clean_other
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.native_leaf_value
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.native_repeat_fields
#check RegexRel.SourceMatch.Trust.BranchGroupSpans.group_fields
#check RegexRel.SourceMatch.Trust.BranchGroupSpans.concat_fields
#check RegexRel.SourceMatch.Trust.BranchGroupSpans.alternate_fields
#check RegexRel.SourceMatch.Trust.BranchTrace.Region.prior
#check RegexRel.SourceMatch.Trust.BranchTrace.Region.prepend_ok
#check RegexRel.SourceMatch.Trust.BranchTrace.Region.close
#check RegexRel.SourceMatch.Trust.BranchTrace.Region.seed
#check RegexRel.SourceMatch.Trust.BranchReachability.layers
#check RegexRel.SourceMatch.Trust.BranchReachability.native_region
#check RegexRel.SourceMatch.Trust.BranchReachability.native_grammar_clean
#check RegexRel.SourceMatch.Trust.BranchRepeatCalls.after_bound
#check RegexRel.SourceMatch.Trust.BranchRepeatCalls.progress
#check RegexRel.SourceMatch.Trust.BranchRepeatCalls.lift
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.join_admitted
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.new_admitted
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.constructors_bound
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.read_bound
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.bound_progress
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.quantifier_last
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.bound_bytes
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.base_positions
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.reached_join
#check RegexRel.SourceMatch.Trust.BranchSpanJoins.reached_join_fields
#check RegexRel.SourceMatch.Trust.BranchTrace.keys_join
#check RegexRel.SourceMatch.Trust.BranchTrace.clean_join
#check RegexRel.SourceMatch.Trust.BranchTrace.single
#check RegexRel.SourceMatch.Trust.BranchTrace.failed
#check RegexRel.SourceMatch.Trust.BranchVectorCalls.end_seq
#check RegexRel.SourceMatch.Trust.BranchVectorCalls.end_alt
#check RegexRel.SourceMatch.Trust.BranchVectorCalls.sequence
#check RegexRel.SourceMatch.Trust.BranchVectorCalls.tails
#check RegexRel.SourceMatch.Trust.BranchVectorCalls.alternate
#check RegexRel.SourceMatch.Trust.ChildExtents.layer_to_sites
#check RegexRel.SourceMatch.Trust.ChildExtents.span_eq
#check RegexRel.SourceMatch.Trust.ChildExtents.last_ends_empty
#check RegexRel.SourceMatch.Trust.ChildExtents.last_ends_push
#check RegexRel.SourceMatch.Trust.ChildExtents.concat_span
#check RegexRel.SourceMatch.Trust.ChildExtents.layer_extents
#check RegexRel.SourceMatch.Trust.ChildExtents.number_repeat_span
#check RegexRel.SourceMatch.Trust.LeafPairedRelease.step_exact
#check RegexRel.SourceMatch.Trust.LeafPairedRelease.admitted_residual
#check RegexRel.SourceMatch.Trust.LeafPairedRelease.runBlocks_exact
#check RegexRel.SourceMatch.Trust.LeafPairedRelease.execute_exact
#check RegexRel.SourceMatch.Trust.LeafPairedRelease.close_exact
#check RegexRel.SourceMatch.Trust.LeafReachedParser.footprint_covered
#check RegexRel.SourceMatch.Trust.LeafReachedParser.residual_at
#check RegexRel.SourceMatch.Trust.LeafReachedParser.reachedPC
#check RegexRel.SourceMatch.Trust.LeafReachedParser.chooseRoot_exact
#check RegexRel.SourceMatch.Trust.LeafReachedParser.chooseRoot_cases
#check RegexRel.SourceMatch.Trust.LeafReachedParser.root_covered
#check RegexRel.SourceMatch.Trust.LeafReachedParser.outer
#check RegexRel.SourceMatch.Trust.LeafReachedParser.reached
#check RegexRel.SourceMatch.Trust.LeafReachedParser.full_return
#check RegexRel.SourceMatch.Trust.LeafResidualCalls.Certificate.extracted_exact
#check RegexRel.SourceMatch.Trust.LeafResidualCalls.Certificate.body_exact
#check RegexRel.SourceMatch.Trust.LeafResidualCalls.call_count
#check RegexRel.SourceMatch.Trust.LeafResidualCalls.covers_releases
#check RegexRel.SourceMatch.Trust.LeafResidualInline.Code.checked_block
#check RegexRel.SourceMatch.Trust.LeafResidualInline.Certificate.blocks_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.Certificate.entry_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.Certificate.block_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.catalogue_agrees
#check RegexRel.SourceMatch.Trust.LeafResidualInline.inline_count
#check RegexRel.SourceMatch.Trust.LeafResidualInline.Code.err
#check RegexRel.SourceMatch.Trust.LeafResidualInline.Code.service_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.at_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.close_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.release_pairs
#check RegexRel.SourceMatch.Trust.LeafResidualInline.selected_service_exact
#check RegexRel.SourceMatch.Trust.LeafResidualInline.selected_close_exact
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Certificate.coverage
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Certificate.pair_at
#check RegexRel.SourceMatch.Trust.LeafTryMoves.site_count
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Certificate.count
#check RegexRel.SourceMatch.Trust.LeafTryMoves.ordinary_releases
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Certificate.release
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Pair.step_exact
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Pair.move_exact
#check RegexRel.SourceMatch.Trust.LeafTryMoves.Pair.break_exact
#check RegexRel.SourceMatch.Trust.NestedLedger.group_finish
#check RegexRel.SourceMatch.Trust.NestedLedger.group_return
#check RegexRel.SourceMatch.Trust.NestedLedger.dispatch_return
#check RegexRel.SourceMatch.Trust.NestedLedger.atom
#check RegexRel.SourceMatch.Trust.NestedLedger.class_walk
#check RegexRel.SourceMatch.Trust.NestedLedger.class_scan
#check RegexRel.SourceMatch.Trust.NestedLedger.class_run
#check RegexRel.SourceMatch.Trust.NestedLedger.end_concat
#check RegexRel.SourceMatch.Trust.NestedLedger.end_branch
#check RegexRel.SourceMatch.Trust.NestedLedger.concat
#check RegexRel.SourceMatch.Trust.NestedLedger.tails
#check RegexRel.SourceMatch.Trust.NestedLedger.alternate
#check RegexRel.SourceMatch.Trust.NestedLedger.all_layers
#check RegexRel.SourceMatch.Trust.NestedLedger.complete
#check RegexRel.SourceMatch.Trust.NestedLedger.aligned
#check RegexRel.SourceMatch.Trust.NestedLedger.cleanup
#check RegexRel.SourceMatch.Trust.NestedLedger.bound_return
#check RegexRel.SourceMatch.Trust.NestedLedger.repeat_return
#check RegexRel.SourceMatch.Trust.NestedLedger.lifted
#check RegexRel.SourceMatch.Trust.NestedLedger.Aligned.exact
#check RegexRel.SourceMatch.Trust.NestedLedger.vacant
#check RegexRel.SourceMatch.Trust.NestedLedger.recorded
#check RegexRel.SourceMatch.Trust.NestedLedger.valid_before
#check RegexRel.SourceMatch.Trust.NestedLedger.valid_bind
#check RegexRel.SourceMatch.Trust.NestedLedger.valid_if
#check RegexRel.SourceMatch.Trust.NestedOwnership.root_exit
#check RegexRel.SourceMatch.Trust.NestedOwnership.attach
#check RegexRel.SourceMatch.Trust.NestedOwnership.reached
#check RegexRel.SourceMatch.Trust.NestedOwnership.entry_projection
#check RegexRel.SourceMatch.Trust.NestedOwnership.cleanup
#check RegexRel.SourceMatch.Trust.NestedOwnership.entry
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.mark_origin
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.origins
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.mark_distinct
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.apart
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.nested_once
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.once
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.erase
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.root_filter
#check RegexRel.SourceMatch.Trust.ReleaseOrigins.complete_order
#check RegexRel.SourceMatch.Trust.ReleasePostState.slot_erased
#check RegexRel.SourceMatch.Trust.ReleasePostState.drop_consumes
#check RegexRel.SourceMatch.Trust.ReleasePostState.return_state
#check RegexRel.SourceMatch.Trust.ReleasePostState.run_post
#check RegexRel.SourceMatch.Trust.ReleasePostState.checked_return

-- Match, relation analysis and publication
#check RegexRel.SourceMatch.Trust.LeafAnalyzeInline.Certificate.block
#check RegexRel.SourceMatch.Trust.LeafAnalyzeInline.input_exact
#check RegexRel.SourceMatch.Trust.LeafAnalyzeInline.residual_exact
#check RegexRel.SourceMatch.Trust.NestedBuiltin.forward_return
#check RegexRel.SourceMatch.Trust.NestedBuiltin.startup_failure
#check RegexRel.SourceMatch.Trust.NestedMatch.strict
#check RegexRel.SourceMatch.Trust.NestedMatch.parser_exact
#check RegexRel.SourceMatch.Trust.NestedMatch.entered
#check RegexRel.SourceMatch.Trust.NestedMatch.prepare_exact
#check RegexRel.SourceMatch.Trust.NestedMatch.run_exact
#check RegexRel.SourceMatch.Trust.NestedMatch.full_return
#check RegexRel.SourceMatch.Trust.NestedMatch.returned_analysis
#check RegexRel.SourceMatch.Trust.NestedProcess.startup_failure
#check RegexRel.SourceMatch.Trust.NestedProcess.forward_analysis
#check RegexRel.SourceRelation.Checked.NestedAnalysis.measured
#check RegexRel.SourceRelation.Checked.NestedAnalysis.full_return
#check RegexRel.SourceRelation.Checked.NestedCommand.match_graph
#check RegexRel.SourceRelation.Checked.NestedCommand.prepare_exact
#check RegexRel.SourceRelation.Checked.NestedCommand.analysis_exact
#check RegexRel.SourceRelation.Checked.NestedCommand.consume_exact
#check RegexRel.SourceRelation.Checked.NestedCommand.ordinary_exact
#check RegexRel.SourceRelation.Checked.NestedCommand.run_exact
#check RegexRel.SourceRelation.Checked.NestedCommand.read_exact
#check RegexRel.SourceRelation.Checked.NestedCommand.published
#check RegexRel.SourceRelation.Checked.NestedOperands.parse_exact
#check RegexRel.SourceRelation.Checked.NestedOperands.parse_outside
#check RegexRel.SourceRelation.Checked.NestedOperands.reached_width
#check RegexRel.SourceRelation.Checked.NestedOperands.parse_at_exact
#check RegexRel.SourceRelation.Checked.NestedOperands.read_exact
#check RegexRel.SourceRelation.Checked.NestedOperands.planning
#check RegexRel.SourceRelation.Checked.NestedOperands.left_failure
#check RegexRel.SourceRelation.Checked.NestedOperands.right_failure
#check RegexRel.SourceRelation.Checked.NestedPlanning.automatic_exact
#check RegexRel.SourceRelation.Checked.NestedPlanning.plan_exact
#check RegexRel.SourceRelation.Checked.NestedPlanning.failed_query
#check RegexRel.SourceRelation.Checked.NestedPlanning.operands_exact
#check RegexRel.SourceRelation.Checked.NestedPlanning.failure_exact
#check RegexRel.SourceRelation.Checked.NestedPublication.plan_iff
#check RegexRel.SourceRelation.Checked.NestedPublication.ordinary_iff
#check RegexRel.SourceRelation.Checked.NestedPublication.linked
#check RegexRel.SourceRelation.Checked.NestedPublication.full_return

-- Resource checks and retained parser state
#check RegexRel.SourceMatch.Trust.ClassLive.reference_scan
#check RegexRel.SourceMatch.Trust.ClassLive.class_exact
#check RegexRel.SourceMatch.Trust.ClassLive.represents
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.limited_result
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.union_result
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.unusable_cut_absent
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.unusable_never_refused
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.lower_exact
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.normal_operand
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.removed_shorthand
#check RegexRel.SourceMatch.Trust.ClassLiveOperands.unusable_denied
#check RegexRel.SourceMatch.Trust.ClassLivePublication.domain_rows
#check RegexRel.SourceMatch.Trust.ClassLivePublication.domain_fits
#check RegexRel.SourceMatch.Trust.ClassLivePublication.rows_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublication.finish_reversed_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublication.finish_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublicationLoop.write_append
#check RegexRel.SourceMatch.Trust.ClassLivePublicationLoop.write_count
#check RegexRel.SourceMatch.Trust.ClassLivePublicationLoop.overlap_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublicationLoop.remove_scan_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublicationLoop.subtract_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.global_pushes
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.local_pushes
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.handoff_known
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.global_finish
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.local_finish
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.scan_ready
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.global_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.site_exact
#check RegexRel.SourceMatch.Trust.ClassLivePublicationRun.represents
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.follow_append
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.bind_prepend
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.issue_bind
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.follow_bind
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.follow_find
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.follow_refusal
#check RegexRel.SourceMatch.Trust.ClassLiveReceipt.follow_admission
#check RegexRel.SourceMatch.Trust.ClassLiveRows.select_typed
#check RegexRel.SourceMatch.Trust.ClassLiveRows.walk_meters
#check RegexRel.SourceMatch.Trust.ClassLiveSiteCuts.push_cuts
#check RegexRel.SourceMatch.Trust.ClassLiveSiteCuts.publish_cuts
#check RegexRel.SourceMatch.Trust.ClassLiveSiteCuts.prefix_cuts
#check RegexRel.SourceMatch.Trust.ClassLiveSiteCuts.step_at
#check RegexRel.SourceMatch.Trust.ClassLiveSiteCuts.meter_at
#check RegexRel.SourceMatch.Trust.ClassLiveSites.reference_cuts
#check RegexRel.SourceMatch.Trust.ClassLiveSites.run_exact
#check RegexRel.SourceMatch.Trust.ClassLiveSlots.operand_bound
#check RegexRel.SourceMatch.Trust.ClassLiveSlots.endpoint_bound
#check RegexRel.SourceMatch.Trust.ClassLiveSlots.frame_fits
#check RegexRel.SourceMatch.Trust.ClassLoopFuel.walk_extra
#check RegexRel.SourceMatch.Trust.ClassLoopFuel.scan_exact
#check RegexRel.SourceMatch.Trust.OnlineDepth.successful
#check RegexRel.SourceMatch.Trust.OnlineDepth.after_reached
#check RegexRel.SourceMatch.Trust.OnlineDepth.charge_result
#check RegexRel.SourceMatch.Trust.OnlineDepth.layer_depth
#check RegexRel.SourceMatch.Trust.OnlineDepth.no_cutoff
#check RegexRel.SourceMatch.Trust.OnlineMatch.admitted
#check RegexRel.SourceMatch.Trust.OnlineMatch.full_return
#check RegexRel.SourceMatch.Trust.OnlineMatch.first_stop
#check RegexRel.SourceMatch.Trust.OnlineMatch.requests
#check RegexRel.SourceMatch.Trust.OnlineOwners.weaken
#check RegexRel.SourceMatch.Trust.OnlineOwners.no_requests
#check RegexRel.SourceMatch.Trust.OnlineOwners.refused
#check RegexRel.SourceMatch.Trust.OnlineOwners.prepended
#check RegexRel.SourceMatch.Trust.OnlineOwners.issued
#check RegexRel.SourceMatch.Trust.OnlineOwners.chained
#check RegexRel.SourceMatch.Trust.OnlineOwners.after_requests
#check RegexRel.SourceMatch.Trust.OnlineOwners.cursor_enter
#check RegexRel.SourceMatch.Trust.OnlineOwners.Context.extend
#check RegexRel.SourceMatch.Trust.OnlineOwners.contextual
#check RegexRel.SourceMatch.Trust.OnlineOwners.context_charge
#check RegexRel.SourceMatch.Trust.OnlineOwners.context_done
#check RegexRel.SourceMatch.Trust.OnlineOwners.context_observe
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.publication_request
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.publication_pushes
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.publication_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.end_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.handoff_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.finish_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.classCharge_ordinary
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.classCharge_shape
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.export_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.receipts_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.finish_requests
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.class_requests
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.class_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersClass.class_sites
#check RegexRel.SourceMatch.Trust.OnlineOwnersParser.layer_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersParser.run_owners
#check RegexRel.SourceMatch.Trust.OnlineOwnersParser.run_totals
#check RegexRel.SourceMatch.Trust.OnlineParser.plan_exact
#check RegexRel.SourceMatch.Trust.OnlineParser.models
#check RegexRel.SourceMatch.Trust.OnlineParser.projection
#check RegexRel.SourceMatch.Trust.OnlineParser.admitted
#check RegexRel.SourceMatch.Trust.OnlineParser.first_stop
#check RegexRel.SourceMatch.Trust.OnlineParser.declined_iff
#check RegexRel.SourceMatch.Trust.ScopedFrames.initial
#check RegexRel.SourceMatch.Trust.ScopedFrames.arm_write
#check RegexRel.SourceMatch.Trust.ScopedFrames.seed_then_arm
#check RegexRel.SourceMatch.Trust.ScopedFrames.memberCall_exact
#check RegexRel.SourceMatch.Trust.ScopedFrames.memberCall_stop
#check RegexRel.SourceMatch.Trust.ScopedClass.scan_exact
#check RegexRel.SourceMatch.Trust.ScopedClass.run_exact
#check RegexRel.SourceMatch.Trust.ScopedClass.first_refusal
#check RegexRel.SourceMatch.Trust.ScopedClass.admitted_attempt
#check RegexRel.SourceMatch.Trust.ScopedClass.admitted_returns
#check RegexRel.SourceMatch.Trust.ScopedFrames.concatSlot_exact
#check RegexRel.SourceMatch.Trust.ScopedFrames.concat_write
#check RegexRel.SourceMatch.Trust.ScopedFrames.concat_preserves
#check RegexRel.SourceMatch.Trust.ScopedFrames.concat_stopped
#check RegexRel.SourceMatch.Trust.ScopedFrames.step_exact
#check RegexRel.SourceMatch.Trust.ScopedFrames.reserve_exact
#check RegexRel.SourceMatch.Trust.ScopedFrames.spec_bind
#check RegexRel.SourceMatch.Trust.ScopedFrames.grammar_exact
#check RegexRel.SourceMatch.Trust.ScopedMatch.enter_exact
#check RegexRel.SourceMatch.Trust.ScopedMatch.admitted
#check RegexRel.SourceMatch.Trust.ScopedMatch.run_exact
#check RegexRel.SourceMatch.Trust.ScopedMatch.full_return
#check RegexRel.SourceMatch.Trust.ScopedMatch.first_stop
#check RegexRel.SourceMatch.Trust.ScopedProjection.handler_projects
#check RegexRel.SourceMatch.Trust.ScopedProjection.outputs
#check RegexRel.SourceMatch.Trust.ScopedProjection.concat_progress
#check RegexRel.SourceMatch.Trust.ScopedProjection.repeat_progress
#check RegexRel.SourceMatch.Trust.ScopedFrames.repeatBox_exact
#check RegexRel.SourceMatch.Trust.ScopedFrames.repeatBox_failed
#check RegexRel.SourceMatch.Trust.ScopedFrames.repeatBox_paid
#check RegexRel.SourceMatch.Trust.SiteAtom.class_marker
#check RegexRel.SourceMatch.Trust.SiteAtom.reserve_exact
#check RegexRel.SourceMatch.Trust.SiteAtom.denied
#check RegexRel.SourceMatch.Trust.SiteAtom.atom_transfer
#check RegexRel.SourceMatch.Trust.SiteAtom.atom_failure
#check RegexRel.SourceMatch.Trust.SiteAtom.replacement
#check RegexRel.SourceMatch.Trust.SiteGrammar.chain
#check RegexRel.SourceMatch.Trust.SiteGrammar.nested_refusal
#check RegexRel.SourceMatch.Trust.SiteGrammar.paid_prefix
#check RegexRel.SourceMatch.Trust.SiteGrammar.source
#check RegexRel.SourceMatch.Trust.SiteMatch.refusal
#check RegexRel.SourceMatch.Trust.SiteSteps.Env.walk_exact
#check RegexRel.SourceMatch.Trust.SiteSteps.enter_exact
#check RegexRel.SourceMatch.Trust.SiteSteps.run_exact
#check RegexRel.SourceMatch.Trust.SiteVectors.marker_cost
#check RegexRel.SourceMatch.Trust.SiteVectors.push_exact
#check RegexRel.SourceMatch.Trust.SiteVectors.refused
#check RegexRel.SourceMatch.Trust.SiteVectors.admitted

-- Operand order and compiler rollback
#check RegexRel.SourceMatch.Trust.OnlinePair.call_exact
#check RegexRel.SourceMatch.Trust.OnlinePair.run_exact
#check RegexRel.SourceMatch.Trust.OnlinePair.both_graphs
#check RegexRel.SourceMatch.Trust.OnlinePair.left_first
#check RegexRel.SourceMatch.Trust.OnlinePair.right_refusal
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.rollback_exact
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.rollback_slots
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.unwind_complete
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.call_error_owners
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.unwind_compiler
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.build_result
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.result_exact
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.reference_exact
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.call_width
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.original_success
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.call_source_error
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.left_source_error
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_source_error
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.original_pair
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.left_builder_failure
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_builder_failure
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.builder_arguments
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.builder_caller_drops
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.left_return
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_return
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_builder_caller_drops
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.rollback_prefix
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.refused_cut
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.left_builder_refusal
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_builder_refusal

-- Allocation journal and first refusal
#check RegexRel.SourceMatch.Trust.Journal.Receipt.erase_pure
#check RegexRel.SourceMatch.Trust.Journal.Receipt.erase_prepend
#check RegexRel.SourceMatch.Trust.Journal.Receipt.erase_bind
#check RegexRel.SourceMatch.Trust.Journal.Receipt.accepted
#check RegexRel.SourceMatch.Trust.Journal.Receipt.declined
#check RegexRel.SourceMatch.Trust.Journal.erase_walk
#check RegexRel.SourceMatch.Trust.Journal.admitted
#check RegexRel.SourceMatch.Trust.Journal.stopped
#check RegexRel.SourceMatch.Trust.JournalAtom.charge_exact
#check RegexRel.SourceMatch.Trust.JournalAtom.local_error
#check RegexRel.SourceMatch.Trust.JournalAtom.ignores_ownership_transfers
#check RegexRel.SourceMatch.Trust.JournalClass.observe
#check RegexRel.SourceMatch.Trust.JournalClass.rejected_union
#check RegexRel.SourceMatch.Trust.JournalClass.rejected_publication
#check RegexRel.SourceMatch.Trust.JournalLayer.collect_exact
#check RegexRel.SourceMatch.Trust.JournalLayer.dispatched
#check RegexRel.SourceMatch.Trust.JournalLayer.cursor_stop
#check RegexRel.SourceMatch.Trust.JournalMatch.observed
#check RegexRel.SourceMatch.Trust.JournalMatch.enter_exact
#check RegexRel.SourceMatch.Trust.JournalMatch.run_exact
#check RegexRel.SourceMatch.Trust.JournalMatch.full_return
#check RegexRel.SourceMatch.Trust.JournalMatch.first_stop
#check RegexRel.SourceMatch.Trust.JournalMatch.outcome
#check RegexRel.SourceMatch.Trust.JournalPublication.finish_exact
#check RegexRel.SourceMatch.Trust.JournalPublication.old_output_iff_full
#check RegexRel.SourceMatch.Trust.JournalPublication.cut_owners
#check RegexRel.SourceMatch.Trust.JournalPublication.refusal
#check RegexRel.SourceMatch.Trust.JournalPublication.refusal_close
#check RegexRel.SourceMatch.Trust.JournalRepeat.stopped
#check RegexRel.SourceMatch.Trust.JournalRepeat.allowed
#check RegexRel.SourceMatch.Trust.JournalRepeat.transfer_exact
#check RegexRel.SourceMatch.Trust.Journal.suspend_erases
#check RegexRel.SourceMatch.Trust.Journal.suspend_stopped
#check RegexRel.SourceMatch.Trust.Journal.split_first
#check RegexRel.SourceMatch.Trust.Journal.no_later_call
#check RegexRel.SourceMatch.Trust.JournalVectors.erased
#check RegexRel.SourceMatch.Trust.JournalVectors.original_prefix
#check RegexRel.SourceMatch.Trust.JournalVectors.paid

/-! Check the executable call graph separately from the equivalence proofs.
The ordinary command must observe and finish the worker with the plans
produced by the nested parser and checked builder. -/

open Lean Elab Command
open RegexRel RegexRel.SourceMatch RegexRel.SourceMatch.Trust
open RegexRel.SourceRelation.Checked

private def executable (env : Environment) (entry : Name) : Option NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending := [entry]
  for _ in [:100000] do
    let head :: tail := pending | return some seen
    pending := tail
    if seen.contains head then continue
    seen := seen.insert head
    let some (.defnInfo info) := env.find? head | continue
    for n in info.value.getUsedConstants do
      if ((`RegexRel).isPrefixOf n || (`_private.RegexRel).isPrefixOf n) &&
          !seen.contains n then
        pending := n :: pending
  return none

private def check (env : Environment) (entry : Name)
    (required excluded : List Name) : CommandElabM Unit := do
  let some found := executable env entry | throwError "unfinished traversal under {entry}"
  for target in required do
    unless found.contains target do
      throwError "missing {target} under {entry}"
  for target in excluded do
    if found.contains target then
      throwError "unexpected {target} under {entry}"
  logInfo m!"PASS {entry}: {required.length} required, {excluded.length} excluded"

set_option maxHeartbeats 34000000 in
run_cmd do
  let env ← getEnv
  check env ``NestedCommand.read
    [``NestedOperands.read,``NestedMatch.entry,``NestedPlanning.automatic,``BlockCommand.build,
     ``NestedCommand.consume,``AnalysisSearch.observe,``AnalysisSearch.finish,``NestedPlanning.failure]
    [``NestedCommand.prepare,``JoinedCommand.run,``JoinedCommand.plan,``CanonicalProcess.run]
  check env ``OnlineParser.run
    [``OnlineCuts.cursorLayer,``OnlineCuts.cursorAtom,``OnlineLeafDemand.demand,
     ``OnlineCursorLeaf.value,``OnlineCursorRepeat.repeatAt,``ClassLivePublicationRun.classPlan,
     ``ClassLivePublicationRun.globalFinish,``OnlineCuts.issue]
    [``OnlineParser.sourcePlan,``NestedMatch.entry,``NestedParserStorage.measure,``ParserClassTimeline.run]
  check env ``OnlineMatch.run
    [``OnlineParser.run,``NestedMatch.run,``NestedMatch.entry] [``Public.analyze]

  check env ``JournalMatch.run
    [``JournalLayer.dispatch,``JournalLayer.collect,``JournalAtom.charge,``ParserClassTimeline.grammar,
     ``NestedMatch.entry,``NativeQuantFuel.parse,``NestedMatch.prepareUsing,``NestedMatch.finish]
    [``Public.analyze,``ScopedMatch.run,``ForwardMatch.run,``ParserClassTimeline.run]

#print axioms JournalMatch.outcome
#print axioms NestedOwnership.entry
#print axioms NestedMatch.full_return
#print axioms RegexRel.SourceMatch.Trust.LeafReachedParser.reached
#print axioms RegexRel.SourceMatch.Trust.LeafReachedParser.full_return
#print axioms NestedCommand.read_exact
#print axioms NestedAnalysis.full_return
#print axioms NestedPublication.full_return

-- Standalone model regressions. No Rust files or compiler captures are needed.
namespace RegexRel.Regression

private def unicodeCfg : MatchRelG3RawNfa.NativeConfig := { alphabet := .unicode }

#guard match SourceMatch.Parse.run unicodeCfg "^(a|🦀){1,3}[^x]*$" with
  | .ok tree => tree.next == "^(a|🦀){1,3}[^x]*$".toList.length
  | .error _ => false

-- Offsets are UTF-8 byte positions, even after a multibyte prefix.
#guard match SourceMatch.Parse.run unicodeCfg "é[z-a]" with
  | .error e => decide (e.kind = .syntax) && e.location.start == 3 && e.location.stop == 6
  | .ok _ => false

private def matchID (cfg : MatchRelG3RawNfa.NativeConfig) (tie : Nat) (pattern input : String) : Option String :=
  let t := SourceMatch.Public.Cases.time tie
  let room : RustNfaArena.Resources := ⟨128, 256, cfg.policy.wordMax⟩
  match MatchRelG3RawNfa.api room t.worker t.measured cfg pattern input with
  | some (.ok (.inl report), _) => some report.id
  | _ => none

#guard matchID unicodeCfg 99 "^(a|🦀){1,3}[^x]*$" "🦀aé" == some "match.yes"
#guard matchID unicodeCfg 99 "^(a|🦀){1,3}[^x]*$" "🦀ax" == some "match.no"
#guard matchID { unicodeCfg with cap := 1 } 99 "[a-b]" "a" == some "match.state_limit"
#guard matchID { unicodeCfg with deadline := 1 } 0 "[a-b][c-d]" "ac" == some "match.timeout"

private def agrees (request : RelationModel.Request) (answer : Bool)
    (word : Option String) : Bool :=
  let cfg : MatchRelG3RawNfa.NativeConfig := { alphabet := .ascii }
  let room : RustNfaArena.Resources := ⟨1000, 2000, cfg.policy.wordMax⟩
  match RelationModel.release cfg.policy room request 128 500 (fun _ => 0) with
  | .ok r => r.verdict == some answer && r.witness == word
  | .error _ => false

#guard agrees (.empty "^(ab|[0-9]){2,4}$") false (some "00")
#guard agrees (.pair .inclusion "(a|[bc]){2}" "(d|[ef]){2}") false (some "aa")
#guard agrees (.pair .overlap "(a|[b-d])c*" "d{1,3}c") true (some "dc")
#guard agrees (.pair .equivalence "(a|b+){2}" "(b+|a){2}") true none

-- Both budgets are tight. A denied class charge must suppress the later repeat.
open SourceMatch.Trust

private def requests : List ParserClassTimeline.Cut :=
  [.parser ⟨.cursorCollect, 4⟩, .union 2 1 2 16, .parser ⟨.repeatBox, 1⟩]

private def attempt (bytes : Nat) : Journal.Receipt Bool :=
  Journal.walk (ParserClassTimeline.denied (fun _ => 4) bytes) [] requests
    (fun _ => .pure true)

#guard match attempt 15 with
  | ⟨paid, .error stop⟩ => decide (paid = requests.take 1) &&
      decide (stop.cut = .union 2 1 2 16) && decide (stop.path = [.member 2])
  | _ => false

#guard match attempt 16 with
  | ⟨paid, .ok true⟩ => decide (paid = requests)
  | _ => false

end RegexRel.Regression


-- The guarded API and its concrete boundary cases.
#check RegexRel.MatchRelG3Admitted.match_release_complete_fix04
#check RegexRel.RelationModel.release_complete_fix04
#check RegexRel.SourceMatch.Trust.NestedOwnership.entry_fix04
#check RegexRel.SourceMatch.Trust.NestedMatch.full_return_fix04
#check RegexRel.SourceMatch.Trust.LeafReachedParser.full_return_fix04
#check RegexRel.SourceRelation.Checked.NestedAnalysis.full_return_fix04
#check RegexRel.SourceRelation.Checked.NestedPublication.full_return_fix04
#check RegexRel.SourceMatch.Trust.JournalMatch.outcome_fix04
#check RegexRel.SourceMatch.Trust.OnlinePair.right_refusal_fix04
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_builder_refusal_fix04

namespace RegexRel.Fix04Regression

open SourceMatch

#guard Nesting.deepest (String.ofList (List.replicate 128 '(')) == 128
#guard Nesting.deepest (String.ofList (List.replicate 129 '(')) == 129
#guard Nesting.deepest "(a[^(]b)\\(" == 1
#guard Nesting.deepest "[]((](a(b))" == 2
#guard Nesting.deepest "[^]((](a(b))" == 2
#guard Nesting.deepest "))(a|(b))" == 2
#guard Nesting.deepest "[(]\\(\\)(🦀)" == 1

example : Guarded.Budget 1 0 := Guarded.budget (by decide)
example : Guarded.Budget 17 16 := Guarded.budget (by decide)
example : ¬Guarded.Budget 1 1 := fun h => (by decide : ¬0 < 1 - 1) h.1


end RegexRel.Fix04Regression

namespace Fix04MarkerRegression

open RegexRel.SourceRelation.Checked.RenderSites

example (opts : RegexRel.SourceRelation.Publication.Options) (s : RegexRel.MatchJSON.Settings) (b : RegexRel.RegexAbsenceCertificate.Prepared)
    (compact : opts.stats = false) :
    textCall04 canonical04 opts RenderSites.literal s b sample (RegexRel.MatchJSON.sum opts.phases opts.rendering) =
      some (RegexRel.MatchCLI.utf (RegexRel.MatchJSON.lit "NO\nwitness in language: \"__REGEXREL_TIMING_LINE__\"\n")) := by
  rw [text_call04, compact]
  have verdict : sample.verdict.isSome = true := rfl
  simp only [verdict, Bool.not_false, Bool.and_self, ↓reduceIte, sample_heading]

end Fix04MarkerRegression

/-! Stage 03. Check the definitions reached by execution separately from
theorems about erasing the decoded programs. -/
set_option maxHeartbeats 34000000 in
run_cmd do
  let env ← getEnv
  check env ``GuardProgram.answer
    [``GuardProgram.execute,``NestingScan.Program.parse,``NestingScan.Program.parseData,``NestRun10.run,
     ``NestEntry10.run,``SizeCheck.Program.run,``SizeRun10.count,``BuildGuard.Program.remaining,``BudgetMir10.exec,
     ``BuildGuard.Program.report,``RegexAbsenceCertificate.prepare,``RelationModel.evaluate]
    [``Guarded.execute,``Guarded.prepare,``RelationModel.release,
     ``Nesting.scan,``RegexRel.SourceMatch.Size.required,``Guarded.remaining]
  check env ``Guarded.answer
    [``Guarded.parse,``Guarded.prepare,``Nesting.scan,``RegexRel.SourceMatch.Size.required,
     ``Guarded.remaining,``Guarded.reportOf,``RelationModel.evaluate]
    [``RelationModel.release]
  check env ``GuardRelease.analyze
    [``Guarded.prepare,``BlockCommand.build,``GuardRelease.resume,``AnalysisSearch.observe,``AnalysisSearch.finish]
    [``NestedCommand.analysis]
  check env ``GuardRelease.run
    [``Guarded.prepare,``NestedPlanning.choose,``GuardRelease.resume,``AnalysisSearch.observe,
     ``AnalysisSearch.finish,``CanonicalRender.frame,``Emit.play]
    [``NestedCommand.analysis]

#check RegexRel.SourceMatch.Nesting.grammar_depth_388_counterexample
#check RegexRel.SourceMatch.Nesting.grammar_call_depth
#check RegexRel.SourceMatch.Nesting.guarded_ast_depth
#check RegexRel.SourceMatch.Trust.GuardProgram.execute_eq
#check RegexRel.SourceMatch.Trust.GuardProgram.refusal_first
#check RegexRel.SourceMatch.Trust.GuardProgram.decision
#check RegexRel.MatchRelG3Admitted.match_release_complete_guarded
#check RegexRel.SourceMatch.Trust.NestedOwnership.entry_guarded
#check RegexRel.SourceMatch.Trust.NestedMatch.full_return_guarded
#check RegexRel.SourceMatch.Trust.LeafReachedParser.full_return_guarded
#check RegexRel.SourceRelation.Checked.NestedAnalysis.full_return_guarded
#check RegexRel.SourceRelation.Checked.NestedPublication.full_return_guarded
#check RegexRel.SourceMatch.Trust.JournalMatch.outcome_guarded
#check RegexRel.SourceMatch.Trust.OnlinePair.right_refusal_guarded
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_builder_refusal_guarded

/-! M18.1 reached-class checkpoint. Check the actual continuation, including
the rejection of dependencies on the reference scanner and the preflight. -/
set_option maxHeartbeats 34000000 in
run_cmd do
  let env ← getEnv
  check env ``LiveClassRepeat.classAndRepeat
    [``ScopedClass.run,``LiveClassRepeat.journalClass,``NestedFrames.classCall,
     ``LiveClassRepeat.repeatValue,``NativeQuantBounds.read,``QuantFrames.readSuffix,
     ``JournalRepeat.box,``NativeQuantSpan.transfer]
    [``NestedMatch.entry,``JournalMatch.enter,``JournalLayer.dispatch,``ParserClassTimeline.grammar,
     ``LeafClassDiagnostics.run,``LiveClassRepeat.referenceAtom,``LiveClassRepeat.requests,
     ``NativeQuantSpan.run,``NativeQuantSpan.lift]

#check LiveClassRepeat.atom_exact
#check LiveClassRepeat.class_once
#check LiveClassRepeat.erase_classAndRepeat
#check LiveClassRepeat.journal_exact
#check LiveClassRepeat.class_refusal
#check LiveClassRepeat.repeat_refusal
#check LiveClassRepeat.first_denial

/-! Stage 04. The two roots share the same reached parser. Keep the old
two-pass route and the proof-only full schedule out of execution. -/
set_option maxHeartbeats 48000000 in
run_cmd do
  let env ← getEnv
  let required := [``Live.enter,``Live.layer,``Live.alternate,``Live.branches,``Live.cat,``Live.repeatAt,
    ``Live.atom,``Live.group,``LiveClassRepeat.atom,``ScopedClass.run,``LiveClassRepeat.repeatValue,
    ``Live.Step.issue,``ScopedMatch.finish]
  let excluded := [``JournalMatch.run,``JournalMatch.enter,``JournalLayer.dispatch,``NestedMatch.entry,
    ``ScopedMatch.enter,``ScopedFrames.grammar,``NativeQuantFuel.parse,``NestedFuel.grammar,
    ``ParserClassTimeline.grammar,``Live.native,``Live.timeline,``Live.spec,
    ``LiveClassRepeat.referenceAtom,``LiveClassRepeat.requests,``LeafClassDiagnostics.run]
  check env ``Live.run (required ++ [``NestedMatch.prepareUsing,``NestedMatch.finish]) excluded
  check env ``Live.prepare (required ++ [``Live.forward,``NestingScan.Program.run,``SizeCheck.Program.run,
      ``LiveBuild.consumeSized,``LiveBuild.continueSized,``LiveBuild.sizePlan,``LiveBuild.plan,
      ``LiveBuild.Plan.run,``LiveBuild.BuildCut.denied,``CompilerPrefix.forTree])
    (excluded ++ [``Live.run,``GuardProgram.parse,``Guarded.prepare,``Live.referencePlan,
      ``Live.afterParser,``LiveBuild.Plan.reference,``LiveBuild.sizedReference,``NestedMatch.prepareUsing])

#check Live.layer_exact
#check Live.layer_flow
#check Live.enter_exact
#check Live.class_order
#check Live.class_once
#check Live.run_reads
#check Live.live_exact
#check Live.outcome
#check LiveBuild.plan_output
#check LiveBuild.built_reference
#check LiveBuild.refused_attempt
#check LiveBuild.sized_first_denial
#check LiveBuild.size_live_owners
#check LiveBuild.sized_live_owners
#check Live.forward_exact
#check Live.first_denial
#check Live.paid_all
#check Live.live_owners
#check Live.constructed
#check Live.prepare_outcome
#print axioms Live.live_exact
#print axioms Live.class_once
#print axioms Live.prepare_outcome

/-! Stage 05. The invocation needs the reached worker and validator. It
cannot rerun an inherited command, compute the full schedule, or inspect
the final result of a suspended plan before authorizing the next cut. -/
set_option maxHeartbeats 48000000 in
run_cmd do
  let env ← getEnv
  check env ``Match42.run
    [``Live.prepare,``Match42.front,``Match42.after,``Match42.analyze,
     ``LiveClassRepeat.atom,``ScopedClass.run,``LiveBuild.consumeSized,``LiveBuild.Plan.run,
     ``BuildGuard.Program.remaining,``BuildGuard.Program.report,``RunWorker.plan,``RunWorker.start,
     ``RunWorker.drive,``RunWorker.reserveTable,``RunReport.plan,``RunReport.replayLoop,
     ``RunReport.track,``RunReport.validateWith,``RunReport.resolvedRuntime,``MatchCleanup.finish]
    [``Live.run,``NestedMatch.entry,``JournalMatch.run,``JournalMatch.enter,
     ``ForwardMatch.worker,``ForwardMatch.analyze,``Live.referencePlan,``LiveBuild.Plan.reference,
     ``LiveBuild.Plan.result,``Match42.schedule,``Match42.reference,``Match42.frontSpec,
     ``Guarded.prepare,``Public.analyze,``LiveClassRepeat.referenceAtom,``ReportText.runtime]

#check RunWorker.plan_exact
#check RunWorker.live_owners
#check RunWorker.handoff
#check RunReport.result_exact
#check RunReport.live_owners
#check RunReport.mismatch_retains
#check RunReport.timing_refresh
#check Reach.reach_closed
#check Reach.Certificate.call_covered
#check Match42.front_handoff
#check Match42.first_denial
#check Match42.live_owners
#check Match42.analysis_decision
#check Match42.inventory_exact
#check Match42.coverage
#check Match42.complete
#print axioms Reach.reach_closed
#print axioms Match42.complete

/-! Stage 06. Keep the executable tied to the selected caller, reached
parser, guarded construction, observed queue and byte-level validation.
Replay the specification only in proofs. -/
set_option maxHeartbeats 48000000 in
run_cmd do
  let env ← getEnv
  check env ``Relation42.certify
    [``NestedCommand.load,``CommandTrace.load,``Relation42.extendFrame,``Relation42.extendCommand,
     ``TextPreparation.load,``ByteWitness.decode,``NestingScan.decode,``SizeCheck.decode,``BuildGuard.decode] []
  check env ``Relation42.run
    [``TextEntry.select,``Relation42.read,``Relation42.parseOperand,``Live.enter,
     ``GuardProgram.sizes,``BlockCommand.build,``BuildGuard.Program.remaining,
     ``BuildGuard.Program.report,``TextEntry.resume,``Relation42.Time.schedule,
     ``Relation42.recordRun,``RelationEvidence.next,``TextEntry.report,``AnalysisSearch.finish,
     ``ByteWitness.fetch,``ByteWitness.run,``ByteWitness.validate]
    [``Guarded.prepare,``Guarded.read,``Guarded.execute,``NestedMatch.entry,``SiteMatch.reference,
     ``SourceRelation.Resource.preflight,``SourceRelation.Resource.prepareCheck,
     ``RelationModel.evaluate,``RelationModel.release,``AnalysisSearch.observe,``RelationEvidence.emit]

#check Relation42.certify_complete
#check Relation42.legacy_loaders
#check Relation42.parser_returned
#check Relation42.operand_class_once
#check Relation42.read_exact
#check Relation42.right_retains_left
#check Relation42.intervals_le_plan
#check Relation42.counter_product_lt
#check Relation42.preflight_of_scope
#check Relation42.prepare_exact
#check Relation42.Time.schedule_complete
#check Relation42.handoff_exact
#check Relation42.canonical_of_certified
#check Relation42.common
#check Relation42.complete
#check Relation42.identical
#print axioms Relation42.common
#print axioms Relation42.complete

/-! Stage 07. The executable must use the live workers, checked configuration
route, decoded renderers and receipt interpreter. Exclude the previous CLI
rewrite, pin substitution, free planning services and reference decisions. -/
set_option maxHeartbeats 52000000 in
run_cmd do
  let env ← getEnv
  check env ``Command42.certify
    [``Relation42.certify,``Command42.extend,``StartupRoute.decode,``RenderContinuation.decode,
     ``ClockSites.fixed,``Command42.cliBoundary,``Command42.libraryBoundary]
    [``PinDelta.load,``PinTransport.upgrade,``GuardedProcess.load]
  check env ``Command42.run
    [``Command42.runAt,``Command42.readArgs,``Entry.native,``Command42.Expansion.probe,
     ``Command42.Argv.pathToProbe,``Command42.Argv.rewrite,``Command42.recognize,
     ``Command42.executableStartup,``StartupRoute.startup,``Command42.interrupted,
     ``Command42.analyze,``Command42.timedRelation,``Relation42.prepare,``Relation42.handoff,
     ``Relation42.Time.schedule,``Command42.timedMatch,``Command42.measureMatch,
     ``Match42.front,``Command42.matchAfter,``Command42.runFrame,``Command42.renderBody,
     ``Command42.runText,``Command42.reportJSON,``RenderContinuation.execute,
     ``JsonOut.edit,``Delivery.select,``Delivery.exit,``Command42.deliver,``Delivery.commit]
    [``Entry.original,``SourceMatch.Argv.rewrite,``SourceMatch.Argv.pathToProbe,``PinDelta.edit,
     ``PinTransport.replay,``GuardedProcess.run,``CanonicalProcess.run,``RelationModel.evaluate,
     ``RelationModel.release,``Match42.reference,``Guarded.execute,``Guarded.prepare,
     ``Command42.render,``Command42.frame,``Command42.jsonDraft,``Command42.textOutput]

#check Command42.capture
#check Command42.spell_recognized
#check Command42.rewrite_stops
#check Command42.spell_no_probe
#check Command42.startup_ok_iff
#check Command42.launch_config
#check Command42.render_empty_timing_marker
#check Command42.text_call_witness
#check Command42.json_number_edits
#check Command42.json_draft_schema
#check Command42.measuredMatch_worker
#check Command42.timedRelation_complete
#check Command42.header_stops
#check Command42.deliver_process
#check Command42.relation_at
#check Command42.match_at
#check Command42.complete
#check Command42.match_cases
#check Command42.match_complete
#print axioms Command42.complete
#print axioms Command42.match_cases
#print axioms Command42.match_complete
#check Command42.effective_command
#check Command42.file_rejected
#check Command42.invalid_config
#print axioms Command42.effective_command

/-! Stage 08. Check the data path of the cost function and the journal.
The observer must not replace its measured search by the semantic model. -/
set_option maxHeartbeats 52000000 in
run_cmd do
  let env ← getEnv
  check env ``Peak.bound
    [``Peak.relationBound,``Peak.serviceWorker,``Peak.publicationReserve,
     ``Peak.searchBound,``Peak.frontReserve,``Peak.frontendBound,``Peak.builderBytes,
     ``Peak.moveBytes,``Peak.matchReserve,``Peak.matchWorkerBytes,``Peak.matchReportBytes]
    [``Peak.Live.moments,``Relation42.run,``Match42.run,``Guarded.read,``Guarded.execute]
  check env ``Peak.Live.moments
    [``Peak.Live.observe,``Relation42.read,``BlockCommand.build,``Relation42.Time.schedule,
     ``Relation42.handoff,``Peak.relationParserMoments,``Peak.buildMoments,``Peak.compilerEvents,
     ``Peak.walkMoments,``Peak.rowMoments,``Peak.stopMoments,``Peak.outputCharge]
    [``Peak.bound,``Peak.relationBound,``Peak.matchReserve,``Guarded.execute,``Guarded.prepare,
     ``Guarded.read,``Guarded.parse,``RelationModel.evaluate,``RelationModel.release]

#check Peak.counter_widths
#check Peak.liveParserCutBytes_le
#check Peak.buildMoments_le
#check Peak.checked_scan_covers
#check Peak.walkMoments_le
#check Peak.front_covered
#check Peak.decision_storage
#check Peak.command_peak_checked
#check Peak.execution
#check Peak.complete
#check Peak.match_complete
#check Peak.match_success
#print axioms Peak.complete
#print axioms Peak.match_success
#print axioms Peak.command_peak_checked

/-! Stage 09. The independent checker reconstructs the invocation and replays
the live workers before comparing the observed writes and exit status. -/
set_option maxHeartbeats 52000000 in
run_cmd do
  let env ← getEnv
  check env ``Record.load
    [``Fix04.Emission.load, ``Fix04.ProcessPin.load, ``Command42.certify,
     ``GuardAdmission10.enter, ``GuardAdmission10.checks, ``SizeMir10.decodeBodies,
     ``NestingScan.decodeBodies, ``BudgetMir10.readGraph, ``RepeatGuard10.readGraph,
     ``BuildGuard.decode, ``SizeCheck.decode, ``NestingScan.decode, ``RepeatGuard10.decode]
    [``PinDelta.load, ``PinTransport.upgrade]
  check env ``Record.check
    [``Record.manifest, ``Record.decode, ``Command42.readArgs, ``Command42.startup,
     ``Command42.analyze, ``Command42.timedRelation, ``Command42.timedMatch,
     ``Record.agrees, ``Record.possible, ``Command42.frame, ``Command42.writeBody]
    [``RelationModel.evaluate, ``RelationModel.release, ``Match42.reference]
  check env ``Record.checkAt
    [``Record.check, ``Record.predict, ``Record.agrees]
    [``RelationModel.evaluate, ``Match42.reference]

#check Record.files_bound
#check Record.decode_sound
#check Record.decode_complete
#check Record.check_iff
#check Record.sound
#check Record.unique
#check Record.unique_inputs
#check Record.reject_output
#check Record.reject_digest
#check Record.reject_clock
#check Record.checkAt_iff
#check Record.reject_altered
#print axioms Record.sound
#print axioms Record.unique
#print axioms Record.reject_altered
#check Release42.empty
#check Release42.«match»
#check Release42.overlap
#check Release42.includes
#check Release42.equivalent
#print axioms Release42.empty
#print axioms Release42.«match»
#print axioms Release42.overlap
#print axioms Release42.includes
#print axioms Release42.equivalent

-- Stage 10. The public result exposes all four guard refinements.
#check RegexRel.Release42.RelationRun.guards
#check RegexRel.Release42.MatchRun.guards
#check RegexRel.Release42.MatchDenied.guards
#print axioms RegexRel.SourceMatch.Trust.GuardRefinement10.verified
#print axioms RegexRel.SourceRelation.Checked.Record.reject_bad_guards
#print axioms RegexRel.Release42.guard_image
#print axioms RegexRel.Release42.reject_bad_guards
#print axioms RegexRel.SourceMatch.Trust.GuardRefinement10.Verified.parser_bounds
#print axioms RegexRel.Release42.repeat_close

-- Stage 11. Every outcome retains the decoded caller and the handoff.
#check RegexRel.Release42.RelationRun.callers
#check RegexRel.Release42.RelationRun.transfer
#check RegexRel.Release42.MatchRun.callers
#check RegexRel.Release42.MatchDenied.callers
#check RegexRel.Release42.MatchRun.transfer
#check RegexRel.Release42.MatchDenied.transfer
#print axioms RegexRel.SourceRelation.Checked.CallerEvidence11.verified
#print axioms RegexRel.SourceRelation.Checked.CallerEvidence11.relation
#print axioms RegexRel.SourceRelation.Checked.CallerEvidence11.match_handoff
#print axioms RegexRel.SourceRelation.Checked.CallerEvidence11.reject_bad_callers
#print axioms RegexRel.SourceRelation.Checked.Record.reject_bad_callers
#print axioms RegexRel.SourceRelation.Checked.Reach11.route_exact
#print axioms RegexRel.SourceRelation.Checked.Reach11.library_exact
#print axioms RegexRel.SourceRelation.Checked.Reach11.Image.call_covered
#print axioms RegexRel.SourceMatch.Trust.Constructor11.handoff
#print axioms RegexRel.SourceMatch.Trust.BudgetGate11.Image.correct
#print axioms RegexRel.SourceMatch.Trust.RepeatCaller11.Program.repeat_exact
#print axioms RegexRel.SourceMatch.Trust.Refusal11.Image.correct
#print axioms RegexRel.SourceMatch.Trust.RepeatCaller11.Program.native_repeat_exact
#print axioms RegexRel.SourceMatch.Trust.Handoff11.execute_exact
#print axioms RegexRel.SourceMatch.Trust.RepeatCaller11.Program.native_reached_exact
#print axioms RegexRel.SourceMatch.Trust.RepeatCaller11.Program.run_exact
#print axioms RegexRel.SourceMatch.Trust.ParserHandoff11.exact_run
#print axioms RegexRel.SourceRelation.Checked.CallerEvidence11.relation_return
#print axioms RegexRel.SourceRelation.Checked.MatchTransfer11.completed
#print axioms RegexRel.SourceRelation.Checked.MatchTransfer11.denied

-- Stage 12 conditional checkpoint: semantic admission and local refinements.
#check RegexRel.SourceMatch.Trust.CharsetAdmission12.Program.subtract_exact
#check RegexRel.SourceMatch.Trust.CharsetAdmission12.Program.union_exact
#check RegexRel.SourceMatch.Trust.CharsetAdmission12.Program.intersect_exact
#check RegexRel.SourceMatch.Trust.CharsetAdmission12.Program.complement_exact
#check RegexRel.SourceMatch.Trust.ClassAdmission12.Image.walk_exact
#check RegexRel.SourceMatch.Trust.ClassAdmission12.Image.class_node_exact
#check RegexRel.SourceMatch.Trust.ParserBranch12.alt_node_exact
#check RegexRel.SourceMatch.Trust.ParserBranch12.digit_exact
#check RegexRel.SourceMatch.Trust.ParserBranch12.part_exact
#check RegexRel.SourceMatch.Trust.ParserBranch12.enum_exact
#check RegexRel.SourceMatch.Trust.ParserBranch12.witness_exact
#check RegexRel.Release42.semantic_image
#check RegexRel.Release42.reject_bad_semantics
#check RegexRel.SourceRelation.Checked.Record.reject_bad_semantics
#check RegexRel.SourceMatch.Trust.ParserBridge12.dispatch_exact
#check RegexRel.SourceMatch.Trust.EnumBridge12.orientation_exact
#check RegexRel.SourceMatch.Trust.EnumBridge12.alphabet_exact
#check RegexRel.SourceMatch.Trust.EnumBridge12.error_exact
#check RegexRel.SourceMatch.Trust.EnumBridge12.verdict_exact
#check RegexRel.SourceMatch.Trust.ClassAdmission12.Image.class_arm_exact
#check RegexRel.SourceMatch.Trust.AnchorBridge12.validate_exact
#check RegexRel.SourceMatch.Trust.AnchorBridge12.admitted_exact
