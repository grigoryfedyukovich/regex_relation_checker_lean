module

public import RegexRel.MatchRelG3RawApi

@[expose] public section
namespace RegexRel.MatchRelG3RawNfa

open MatchSource (Samples clock)
open MatchJSON (Measured)
open MatchReport (Parameters RawResult fromOutcome afterCheck)
open MatchRelA4ValidateDecode (Matches)
open MatchRelA4ValidateRefine (checkRecordWithDebug)
open MatchRelG3Diagnostic (debugString)
open MatchRelA4Linked (bit)
open RustParserRecursive (Parsed)
open RustNfaArena (Nfa NfaWF Resources interpret)
open RustNfaMatch (Report)
open RustPublicParsedMatch (sourceWord)

def observedRaw (samples : Samples) (subject : String) (worker : Report) :=
  MatchOrient.nfaRaw subject (clock samples worker.polls) worker

def resultRecord (cfg : NativeConfig) (timing : Measured) (graph : Nfa)
    (samples : Samples) (subject : String) (worker : Report) :=
  afterCheck (parameters cfg timing graph) subject (observedRaw samples subject worker) timing.validationMs

theorem base_le_checked (p : Parameters) (s : String) (r : RawResult) (ms : Nat) :
    (fromOutcome p s r).total ≤ (afterCheck p s r ms).total := by
  simp only [afterCheck]
  split
  · simp only [MatchReport.assemble, MatchReport.commitCheck, MatchReport.baseReport,
      MatchReport.basePhases, MatchJSON.sum]
    omega
  · exact Nat.le_refl _

theorem replay_agrees {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (samples : Samples)
    (cap timeout : Nat) (subject : String) {worker : Report}
    (ran : MatchPolledLoop.backend g rs.stateSlots cap timeout (clock samples) subject = some worker) :
    ∃ actual, bit rs.stateSlots g subject = some actual ∧
      MatchReport.agrees (observedRaw samples subject worker).code actual := by
  obtain ⟨replay, evidence, _⟩ := MatchRelA4Linked.validator_refines wf wf.stateSlots subject
  refine ⟨replay.exit.bit, evidence.2.1, ?_⟩
  intro answer claim
  have stopped := (MatchOrient.nfa_claim worker.stop answer).mp claim
  rw [MatchPolledLoop.backend_eq] at ran
  have checked := ((RustNfaMatch.match_input_contract wf wf.stateSlots ran).2.2.2.2.2 answer stopped).1
  have same : replay.exit.bit = true ↔ answer = true := evidence.2.2.1.trans checked.symm
  cases h : replay.exit.bit <;> cases answer <;> simp [h] at same ⊢

theorem validation_exact (replay : Matches) (v : Nat) (p : Parameters) (s : String) (r : RawResult)
    (g : Nfa) (actual : Bool) (observed : replay g s = some actual)
    (agreed : MatchReport.agrees r.code actual) (base : (fromOutcome p s r).total < 2^128) :
    checkRecordWithDebug debugString replay v (fromOutcome p s r) g s =
      if (afterCheck p s r v).total < 2^128 then some (afterCheck p s r v, .ok ()) else none := by
  have width := MatchRelG3CheckedTime.validation_width replay v p s r g actual observed agreed base
  rcases MatchRelG3Diagnostics.validation_stability debugString replay v (fromOutcome p s r) g s with
    same | ⟨before, after, original, _⟩
  · exact same.trans width
  · rw [original] at width
    split at width
    · cases (Prod.mk.inj (Option.some.inj width)).2
    · cases width

theorem api_on_compiled_route {rs : Resources} (samples : Samples) (timing : Measured)
    (cfg : NativeConfig) (pattern subject : String) {tree : Parsed} {g : Nfa} {worker : Report}
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (compiled : RustNfaCompile.fromExpr rs (RustParserAnchors.eraseAnchors tree.expr) = some g)
    (wf : NfaWF rs g) (width : (sourceWord subject).length < 2^64)
    (ran : MatchPolledLoop.backend g rs.stateSlots cfg.cap.toNat cfg.deadline.toNat
      (clock samples) subject = some worker) :
    api rs samples timing cfg pattern subject =
      if (resultRecord cfg timing g samples subject worker).total < 2^128 then
        some (.ok (.inl (resultRecord cfg timing g samples subject worker)), [.graph, .expression])
      else none := by
  let r := observedRaw samples subject worker
  let p := parameters cfg timing g
  have parse : MatchRelG3Lift.parser MatchRelB2MirClassRefine.classAlt pattern
      (cfg.request pattern subject) = some (.ok tree) := by
    rw [MatchRelG3Integrated.parsed]
    exact congrArg (fun result => match result with
      | .ok x => some (Except.ok x)
      | .error fault => some (.error (MatchRelA4Unsupported.rejectionError fault.report))) parsed
  have build : MatchRelG3Execution.compile rs tree = some g := by
    unfold MatchRelG3Execution.compile
    rw [MatchRelC2Compile.linked_compile_exact]
    exact compiled
  have dispatch : MatchRelC3Timed.defaultRaw
      ⟨g, rs.stateSlots, cfg.cap.toNat, cfg.deadline.toNat, subject, samples⟩ = some r := by
    rw [MatchRelC3Timed.default_raw_exact _ wf wf.stateSlots width]
    rw [MatchPolledLoop.backend_eq] at ran
    change (RustNfaMatch.run g rs.stateSlots cfg.cap.toNat cfg.deadline.toNat (clock samples)
      (sourceWord subject)).map (fun report => observedRaw samples subject report) = some r
    rw [ran]
    rfl
  obtain ⟨actual, replayed, agrees⟩ := replay_agrees wf samples cfg.cap.toNat cfg.deadline.toNat subject ran
  have configDefault : RustPublicRoutes.Backend.native .automata = MatchRelG3ApiEntry.defaultBackend := rfl
  have baseTime : (fromOutcome p subject r).total =
      timing.parsingMs + timing.buildMs + r.analysis + r.extraction := by
    rw [MatchReport.assemble]
    rfl
  rw [api, MatchRelG3ApiEntry.default_api_contract]
  simp only [MatchRelG3Analyze.contract, apiService, parse, build, dispatch, configDefault, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, MatchRelA4BaseReport.captured_report_with_base_refines]
  change ((if timing.parsingMs + timing.buildMs + r.analysis + r.extraction < 2^128 then
        some (fromOutcome p subject r) else none).map Sum.inl).bind _ = _
  rw [← baseTime]
  by_cases fits : (fromOutcome p subject r).total < 2^128
  · simp only [ite_eq_left fits, Option.map_some, Option.bind_some]
    rw [validation_exact _ _ _ _ _ _ _ replayed agrees fits]
    change _ = (if (afterCheck p subject r timing.validationMs).total < 2^128 then
      some ((Except.ok (Sum.inl (afterCheck p subject r timing.validationMs)) :
        Except MatchRelG3CliControl.AnalysisError MatchRelG3Lift.Out),
        [MatchRelG3Analyze.Cleanup.graph, MatchRelG3Analyze.Cleanup.expression]) else none)
    by_cases total : (afterCheck p subject r timing.validationMs).total < 2^128
    · rw [ite_eq_left total, ite_eq_left total]
      rfl
    · rw [ite_eq_right total, ite_eq_right total]
      rfl
  · have over : ¬ (resultRecord cfg timing g samples subject worker).total < 2^128 :=
      fun limit => fits ((base_le_checked p subject r timing.validationMs).trans_lt limit)
    rw [ite_eq_right fits, ite_eq_right over]
    rfl

end RegexRel.MatchRelG3RawNfa
