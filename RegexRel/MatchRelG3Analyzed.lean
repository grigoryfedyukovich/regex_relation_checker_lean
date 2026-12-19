module

public import RegexRel.MatchRelG3Pipeline
public import RegexRel.MatchRelG3AnalyzeRefine

@[expose] public section
namespace RegexRel.MatchRelG3Analyzed

open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchConfig (Job Checked request)
open MatchOrient (Run limits worker mode)
open MatchSource (Samples)
open MatchCLI (Request)
open MatchReport (Record RawResult fromOutcome)
open MatchRelG3Domain (Receipt Certified Admissible)
open MatchRelG3Analyze (Calls Input run captured captured_original_validation)
open MatchRelG3Pipeline (TimeFits params validation_return report_return)
open MatchRelG2 (timedMeasurements)
open MatchRelA4ValidateRefine (checkRecord)
open MatchRelA4Linked (bit)
open MatchRelA4MatchReport (executeWithLeaves capturedReport)

/-- Only the admitted frontend is linked here. The parser and graph builder
    are executable Lean callees. A parse error exits this projection before
    dispatch. The separate typed classifier covers those requests. -/
def calls (rs : Resources) (u : Run) :
    Calls Request RegexConfig.Selection Unit Nat Empty Parsed Nfa RawResult Record
      MatchRelA4ValidateDecode.Error where
  now := fun _ => ()
  elapsed := fun phase _ => match phase with
    | .parse => u.t.parsingMs
    | .build => u.t.buildMs
  parse := fun text cfg => match ParserSites.parse cfg.policy text with
    | .ok tree => some (.ok tree)
    | .error _ => none
  isUnsupported := Empty.elim
  convertError := Empty.elim
  unsupported := fun _ _ e => Empty.elim e
  compile := fun tree => RustNfaCompile.fromExpr rs (eraseAnchors tree.expr)
  dispatch := fun selection tree graph subject cfg =>
    MatchArena.invoke rs graph (eraseAnchors tree.expr) (worker selection.backend)
      (mode selection.orientation) (limits cfg u.clock) subject u.ms
  report := fun graph subject raw cfg parseTime buildTime selection =>
    executeWithLeaves capturedReport graph subject raw
      (MatchJSON.settings cfg.policy cfg.cap cfg.deadline) parseTime buildTime selection
  validate := checkRecord (bit rs.stateSlots) u.t.validationMs

def invocation (j : Job) (c : Checked) (sel : RegexConfig.Selection) : Input Request RegexConfig.Selection :=
  ⟨j.pattern, j.subject, request j c, sel⟩

def analyze (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) :=
  run captured (calls j.rs u) (invocation j c sel)

variable {j : Job} {ext : RegexConfig.Error → String} {sel : RegexConfig.Selection}
  {u : Run} {s : Samples} {r : Receipt}

/-- The projected artifact receives no witness, outcome or completed graph.
    Parse, build, dispatch and all timing inputs are fixed by the invocation
    and the same supplied samples as the release theorem. -/
theorem analyze_exact (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u s r) (fit : TimeFits j u r) :
    analyze j r.config sel (timedMeasurements u s r.analysis.terminal) =
      some (.ok r.analysis.observation.data, [.graph,.expression]) := by
  let m := calls j.rs (timedMeasurements u s r.analysis.terminal)
  let input := invocation j r.config sel
  have parsed : m.parse input.pattern input.config = some (.ok r.analysis.tree) := by
    simp only [m,calls,input,invocation,cert.2.1.parsed]
  obtain ⟨ready,_⟩ := cert.2.1.compiled
  have built : m.compile r.analysis.tree = some r.analysis.graph := ready.1
  have dispatched : m.dispatch input.backend r.analysis.tree r.analysis.graph input.subject input.config =
      some r.analysis.raw := cert.2.1.route.rawRun
  let doc := fromOutcome (params j u r) j.subject r.analysis.raw
  have reported : m.report r.analysis.graph input.subject r.analysis.raw input.config
      (m.elapsed .parse (m.now .parse)) (m.elapsed .build (m.now .build)) input.backend =
      some doc := report_return sel fit
  have checked : m.validate doc r.analysis.graph input.subject =
      some (r.analysis.observation.data, .ok ()) := validation_return (u := u) platform typed cert fit
  change run captured m input = _
  rw [captured_original_validation m input _ _ _ _ parsed built dispatched reported,checked]
  rfl

/-- Release endpoint for the executable model and its linked MIR projections.
    Parser, compiler, dynamic worker and library call contracts remain
    separate from Rust source qualification. -/
theorem match_release_with_analysis (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (ext : RegexConfig.Error → String) (sel : RegexConfig.Selection) (u : Run) (s : Samples) :
    Admissible ext j ↔ ∃! r, Certified ext j sel u s r ∧ MatchRelG3Linked.Linked j r ∧
      (TimeFits j u r → analyze j r.config sel (timedMeasurements u s r.analysis.terminal) =
        some (.ok r.analysis.observation.data, [.graph,.expression])) := by
  constructor
  · intro admitted
    obtain ⟨record,⟨cert,linked⟩,unique⟩ :=
      (MatchRelG3Linked.match_release_linked platform typed ext sel u s).mp admitted
    exact ⟨record,⟨cert,linked,analyze_exact platform typed cert⟩,fun x h => unique x ⟨h.1,h.2.1⟩⟩
  · rintro ⟨record,⟨cert,_,_⟩,_⟩
    exact ⟨record.config,record.header,cert.1,
      MatchRelG3Domain.receipt_implies_admission platform typed cert.1 cert.2.1⟩

end RegexRel.MatchRelG3Analyzed
