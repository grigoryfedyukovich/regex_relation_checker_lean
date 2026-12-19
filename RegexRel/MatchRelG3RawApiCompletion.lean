module

public import RegexRel.MatchRelG3RawApiRefine
public import RegexRel.MatchRelG3CliEndpointInput

@[expose] public section
namespace RegexRel.MatchRelG3RawNfa

open MatchSource (Samples clock)
open MatchJSON (Measured)
open RustNfaArena (Nfa Resources interpret)
open RustNfaMatch (Report)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors erasure_denotes)
open RustPublicParsedMatch (sourceWord)
open MatchRelE3 (Profile)

theorem NativeConfig.repeat_fits (cfg : NativeConfig) : cfg.policy.maxRepeat ≤ cfg.policy.wordMax :=
  MatchRelG3CliEndpoint.unsigned_bound cfg.repeatLimit

theorem native_parse_sound (cfg : NativeConfig) (pattern : String) (tree : Parsed)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) :
    RustNfaCompile.SourceAdmissible cfg.policy.wordMax tree.expr ∧
      tree.expr.denote = RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList := by
  have positive : 1 ≤ cfg.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  exact (ParserSites.sound _ _ _ positive cfg.repeat_fits parsed).2.2

theorem report_status (cfg : NativeConfig) (timing : Measured) (graph : Nfa)
    (samples : Samples) (subject : String) (worker : Report) :
    let status := (resultRecord cfg timing graph samples subject worker).verdict
    (status = .yes ↔ worker.stop = .decided true) ∧
      (status = .no ↔ worker.stop = .decided false) ∧
      (status = .unknown ↔ worker.stop = .timeout ∨ ∃ key, worker.stop = .stateLimit key) := by
  dsimp only [resultRecord]
  rw [(MatchReport.kept ..).2.2]
  change (MatchReport.verdictOf (MatchOrient.nfaCode worker.stop) = .yes ↔ _) ∧
    (MatchReport.verdictOf (MatchOrient.nfaCode worker.stop) = .no ↔ _) ∧
    (MatchReport.verdictOf (MatchOrient.nfaCode worker.stop) = .unknown ↔ _)
  cases stopped : worker.stop with
  | decided answer => cases answer <;> simp [MatchOrient.nfaCode, MatchOrient.decision, MatchReport.verdictOf]
  | timeout | stateLimit => simp [MatchOrient.nfaCode, MatchReport.verdictOf]

/-- For a parsed pattern with logical compiler room, the raw Automata
convenience call follows the same ideal profile as validated forward Match.
The worker threshold accounts for the already-inserted seed. A typed report
is available exactly when the finished timing total fits the modeled width. -/
theorem api_exact_completion (rs : Resources) (samples : Samples) (timing : Measured)
    (cfg : NativeConfig) (pattern subject : String) {tree : Parsed}
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (room : MatchArena.FitsPlan rs tree.expr) (width : subject.utf8ByteSize < 2^64) :
    ∃ (graph : Nfa) (profile : Profile) (worker : Report),
      RustNfaCompile.fromExpr rs (eraseAnchors tree.expr) = some graph ∧
      MatchRelG1.idealProfile .nfa rs graph (eraseAnchors tree.expr) .forward subject = some profile ∧
      MatchExactAdmission.Charges subject.length worker ∧
      let record := resultRecord cfg timing graph samples subject worker
      let fits := Fits profile samples cfg.cap.toNat cfg.deadline.toNat
      let member := sourceWord subject ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList
      api rs samples timing cfg pattern subject =
        (if record.total < 2^128 then some (.ok (.inl record), [.graph, .expression]) else none) ∧
      (record.verdict = .yes ↔ fits ∧ member) ∧
      (record.verdict = .no ↔ fits ∧ ¬ member) ∧
      (record.verdict = .unknown ↔ ¬ fits) := by
  obtain ⟨graph, compiled⟩ := (MatchArena.erased_compiles rs tree.expr).mpr room
  have wf := (MatchArena.built compiled).1
  have meaning : (interpret graph wf).toMathlib.accepts =
      RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList :=
    (MatchArena.coherent compiled).sameLanguage.trans
      ((erasure_denotes tree.expr).trans (native_parse_sound cfg pattern tree parsed).2)
  have scalarWidth : (sourceWord subject).length < 2^64 := by
    rw [MatchSubjectIdentity.source_length]
    simpa only [show (RustSearchWitness.decode subject).length = subject.length from
      MatchOrient.send_length .forward subject] using
        (MatchRelA3Counters.scalar_count_le_utf8_bytes subject).trans_lt width
  obtain ⟨profile, worker, ideal, ran, completion, semantic, counters⟩ :=
    profile_exact wf samples cfg.cap.toNat cfg.deadline.toNat subject (eraseAnchors tree.expr)
  have accepted (answer : Bool) (decided : worker.stop = .decided answer) :
      answer = true ↔ sourceWord subject ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList := by
    rw [← meaning]
    exact semantic answer decided
  refine ⟨graph, profile, worker, compiled, ideal, counters, ?_⟩
  have apiResult := api_on_compiled_route samples timing cfg pattern subject parsed compiled wf scalarWidth ran
  have status := report_status cfg timing graph samples subject worker
  dsimp only
  refine ⟨apiResult, status.1.trans ?_, status.2.1.trans ?_, status.2.2.trans ?_⟩
  · constructor
    · intro stopped
      exact ⟨completion.mp ⟨true, stopped⟩, (accepted true stopped).mp rfl⟩
    · rintro ⟨fits, member⟩
      obtain ⟨answer, stopped⟩ := completion.mpr fits
      rw [(accepted answer stopped).mpr member] at stopped
      exact stopped
  · constructor
    · intro stopped
      exact ⟨completion.mp ⟨false, stopped⟩, fun member => Bool.noConfusion ((accepted false stopped).mpr member)⟩
    · rintro ⟨fits, absent⟩
      obtain ⟨answer, stopped⟩ := completion.mpr fits
      cases answer
      · exact stopped
      · exact False.elim (absent ((accepted true stopped).mp rfl))
  · rw [← completion]
    cases worker.stop <;> simp

/-- When the logical graph width is the pinned native width, any well-typed
raw config (including a zero explicit repeat bound) supplies admissibility of
the successfully parsed expression. Only graph storage room remains. -/
theorem native_room (rs : Resources) (cfg : NativeConfig) (pattern : String) {tree : Parsed}
    (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) (room : MatchArena.Room rs tree.expr) :
    MatchArena.FitsPlan rs tree.expr := by
  refine ⟨?_, room⟩
  rw [machine]
  exact (native_parse_sound cfg pattern tree parsed).1

end RegexRel.MatchRelG3RawNfa
