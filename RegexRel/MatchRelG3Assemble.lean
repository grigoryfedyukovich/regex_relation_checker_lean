module

public import RegexRel.MatchRelG3Wrapped
public import RegexRel.MatchRelG3CheckedTime
public import RegexRel.MatchRelA4BaseReport

@[expose] public section
namespace RegexRel.MatchRelG3Assemble

open MatchConfig (Job Checked startup request)
open MatchOrient (Run)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchReport (RawResult Record afterCheck fromOutcome)
open MatchRelG3Wrapped (Dispatch wrapped Exact Width)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3Pipeline (params record_identified validator_agrees)
open MatchRelA4BaseReport (Runtime executeWithBase captured_report_with_base_refines)
open MatchRelG3Analyze (run captured Calls contract captured_analyzer_refines)
open MatchRelA4Linked (bit)
open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

abbrev Metadata := RegexConfig.Selection → Request → Runtime

def services (dispatch : Dispatch) (dataFor : Metadata) (rs : Resources) (u : Run) :
    Calls Request RegexConfig.Selection Unit Nat Empty Parsed Nfa RawResult Record
      MatchRelA4ValidateDecode.Error :=
  { MatchRelG3Analyzed.calls rs u with
    dispatch := fun sel tree g s q => wrapped dispatch sel (eraseAnchors tree.expr) g s q
    report := fun graph subject raw cfg parseTime buildTime selection =>
      executeWithBase MatchRelA4MatchReport.capturedReport (dataFor selection cfg) graph subject raw
        (MatchJSON.settings cfg.policy cfg.cap cfg.deadline) parseTime buildTime selection }

/-- Startup obtains its own checked configuration. The measured worker
duration and poll count are absent from the parameters of the dispatch. -/
def analyze (dispatch : Dispatch) (dataFor : Metadata) (ext : RegexConfig.Error → String)
    (j : Job) (sel : RegexConfig.Selection) (u : Run) :
    Option (Except MatchRelA4ValidateDecode.Error Record × List MatchRelG3Analyze.Cleanup) := do
  let (config,_) ← (startup ext j).toOption
  run captured (services dispatch dataFor j.rs u) (MatchRelG3Analyzed.invocation j config sel)

variable {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
  {u : Run} {samples : Samples} {r : Receipt} {dispatch : Dispatch}

theorem request_width (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64) (subject : j.subject.length < 2^64)
    (cert : Certified ext j sel u samples r) : Width j r.config := by
  have size := MatchArena.startup_size platform typed cert.1
  exact ⟨subject, Nat.lt_of_le_of_lt size.1 machine, size.2.2.1⟩

theorem check_width (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u samples r)
    (base : u.t.parsingMs + u.t.buildMs + r.analysis.raw.analysis +
      r.analysis.raw.extraction < 2^128) :
    MatchRelA4ValidateRefine.checkRecord (bit j.rs.stateSlots) u.t.validationMs
      (fromOutcome (params j u r) j.subject r.analysis.raw) r.analysis.graph j.subject =
    if r.analysis.observation.data.total < 2^128 then
      some (r.analysis.observation.data, .ok ()) else none := by
  rw [record_identified platform typed cert]
  apply MatchRelG3CheckedTime.validation_width _ _ _ _ _ _ _
    (MatchRelG3Linked.certified_linked cert).2 (validator_agrees cert)
  rw [MatchReport.assemble]
  exact base

theorem base_bound (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u samples r) :
    u.t.parsingMs + u.t.buildMs + r.analysis.raw.analysis + r.analysis.raw.extraction ≤
      r.analysis.observation.data.total := by
  rw [record_identified platform typed cert, (MatchReport.validated_clock ..).2,
    MatchReport.assemble]
  exact Nat.le_add_right _ _

private theorem sequence_exact
    (m : Calls Request RegexConfig.Selection Unit Nat Empty Parsed Nfa RawResult Record
      MatchRelA4ValidateDecode.Error)
    (x : MatchRelG3Analyze.Input Request RegexConfig.Selection)
    (tree : Parsed) (graph : Nfa) (raw : RawResult) (report validated : Record)
    (base : Nat) (le : base ≤ validated.total)
    (parse : m.parse x.pattern x.config = some (.ok tree))
    (build : m.compile tree = some graph)
    (fired : m.dispatch x.backend tree graph x.subject x.config = some raw)
    (made : m.report graph x.subject raw x.config
      (m.elapsed .parse (m.now .parse)) (m.elapsed .build (m.now .build)) x.backend =
      if base < 2^128 then some report else none)
    (checked : base < 2^128 → m.validate report graph x.subject =
      if validated.total < 2^128 then some (validated,.ok ()) else none) :
    run captured m x = if validated.total < 2^128 then
        some (.ok validated, [.graph,.expression]) else none := by
  rewrite [captured_analyzer_refines]
  simp only [contract, parse, build, fired, made, Option.bind_eq_bind, Option.bind_some]
  by_cases fits : base < 2^128
  · rewrite [ite_eq_left fits, Option.bind_some, checked fits]
    by_cases ok : validated.total < 2^128
    · rewrite [ite_eq_left ok, ite_eq_left ok]; rfl
    · rewrite [ite_eq_right ok, ite_eq_right ok]; rfl
  · have large : ¬ validated.total < 2^128 := fun h => fits (Nat.lt_of_le_of_lt le h)
    rewrite [ite_eq_right fits, ite_eq_right large]
    rfl

private theorem feed {α : Type} (next : Checked → Option α)
    (c : Checked) (header : ByteArray) (start : startup ext j = .ok (c,header)) :
    (do let (config,_) ← (startup ext j).toOption; next config) = next c := by
  rw [start]
  rfl

/-- Only the analysis total is tested here. Rendering can overflow later.
All verdicts, including timeout and refusal, use the same equation. -/
theorem analyzed (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u samples r) (width : Width j r.config)
    (exactDispatch : Exact j.rs samples dispatch) (dataFor : Metadata) :
    analyze dispatch dataFor ext j sel u =
      if r.analysis.observation.data.total < 2^128 then
        some (.ok r.analysis.observation.data, [.graph,.expression]) else none := by
  let m := services dispatch dataFor j.rs u
  let x := MatchRelG3Analyzed.invocation j r.config sel
  have parse : m.parse x.pattern x.config = some (.ok r.analysis.tree) := by
    simp only [m,services,MatchRelG3Analyzed.calls,x,MatchRelG3Analyzed.invocation,cert.2.1.parsed]
  obtain ⟨ready,_⟩ := cert.2.1.compiled
  have build : m.compile r.analysis.tree = some r.analysis.graph := ready.1
  have fired : m.dispatch x.backend r.analysis.tree r.analysis.graph x.subject x.config =
      some r.analysis.raw := MatchRelG3Wrapped.certified_dispatch cert width exactDispatch
  let base := u.t.parsingMs + u.t.buildMs + r.analysis.raw.analysis + r.analysis.raw.extraction
  let report := fromOutcome (params j u r) j.subject r.analysis.raw
  have made : m.report r.analysis.graph x.subject r.analysis.raw x.config
      (m.elapsed .parse (m.now .parse)) (m.elapsed .build (m.now .build)) x.backend =
      if base < 2^128 then some report else none := by
    exact captured_report_with_base_refines (dataFor sel x.config) r.analysis.graph j.subject
      r.analysis.raw (params j u r).cfg u.t.parsingMs u.t.buildMs sel
  have check : base < 2^128 → m.validate report r.analysis.graph x.subject =
      if r.analysis.observation.data.total < 2^128 then
        some (r.analysis.observation.data, .ok ()) else none := check_width platform typed cert
  exact (feed (fun c => run captured m (MatchRelG3Analyzed.invocation j c sel))
    r.config r.header cert.1).trans (sequence_exact m x _ _ _ report _ base
      (base_bound platform typed cert) parse build fired made check)

end RegexRel.MatchRelG3Assemble
