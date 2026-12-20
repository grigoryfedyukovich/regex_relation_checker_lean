import RegexRel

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
