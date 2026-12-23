module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.PublicMatchExecution
public import RegexRel.SourceMatch.Trust.GraphServices
public import RegexRel.SourceMatch.Trust.ReportText
public import RegexRel.SourceMatch.Trust.DefaultMatchCall
public import RegexRel.SourceMatch.Trust.HintOwnership

/-! Forward library Match from the original strings. Preparation retains the
owned parser and builder releases. The worker and the independent validator
share the published graph and the interval service. The returned report is
computed from the observed worker record, with an equality check available to
bind a supplied backend record to that observation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ForwardMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelC3Timed (BackendResult)
open RustNfaArena (Nfa Resources)
open PublicMatchExecution (Analysis Result ImageText)
open MatchRelG3Analyze (captured)

abbrev Worker := Timed.Output Seen.Table

structure Certificate (files : PublicPin.Files) where
  base : PublicMatchExecution.Certificate files
  hint : HintOwnership.Certificate (ImageText base.charset)
  interval : PackedLabel.Certificate (ImageText base.charset)
  text : ReportText.Certificate (ImageText base.charset)
  dispatch : DefaultMatchCall.Certificate (ImageText base.charset)
  entry : MatchRoute.decode (Artifact.rows (ImageText base.charset)) = some MatchRoute.reference

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← PublicMatchExecution.certify files
  let mir := ImageText base.charset
  let hint ← HintOwnership.certify mir
  let interval ← PackedLabel.certify mir
  let text ← ReportText.certify mir
  let dispatch ← DefaultMatchCall.certify mir
  if entry : MatchRoute.decode (Artifact.rows mir) = some MatchRoute.reference then
    return ⟨base, hint, interval, text, dispatch, entry⟩
  else none

variable {files : PublicPin.Files}

def route (c : Certificate files) := c.base.charset.base.decoded.base.prior

theorem library_image (c : Certificate files) :
    PublicPin.Image (ImageText c.base.charset).toUTF8 Fix04.PublicPin.pinBodies := by
  let cert := (route c).base.shared.outer.core.exec.base.report
  have pin := Fix04.PublicPin.library_bound cert.pinned
  obtain ⟨text, bytes, proof⟩ := pin
  have decoded := cert.captured
  rw [bytes] at decoded
  rw [String.fromUTF8?, dite_eq_left (show text.toUTF8.IsValidUTF8 from text.isValidUTF8)] at decoded
  have same := Option.some.inj decoded
  change PublicPin.Image cert.text.toUTF8 Fix04.PublicPin.pinBodies
  rw [← same]
  exact ⟨text, rfl, proof⟩

def methods (c : Certificate files) :=
  GraphServices.methods (CombinedMatch.stepper (route c).base) c.interval

theorem methods_exact (c : Certificate files) :
    methods c = EdgeRoute.methods (CombinedMatch.stepper (route c).base) :=
  GraphServices.methods_exact _ _

def worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) :=
  DefaultMatchCall.run c.dispatch.program (fun nfa subject config =>
    DecodedMatch.worker (route c).base.shared.outer.core.exec.program (Seen.calls Public.collisions)
      (methods c) (Public.invocation rs time.worker config nfa subject)) graph input cfg

def draft (c : Certificate files) (cfg : NativeConfig) (time : Public.Time)
    (graph : Nfa) (input : String) (actual : Worker) (backend : BackendResult) :
    Option (MatchReport.Record × List (Option String)) :=
  if backend = actual.live.report then
    ReportText.draft c.text c.base.diagnostic cfg time.measured graph input backend
  else none

theorem draft_exact (c : Certificate files) (cfg : NativeConfig) (time : Public.Time)
    (graph : Nfa) (input : String) (actual : Worker) :
    draft c cfg time graph input actual actual.live.report =
      PublicMatchOwnership.draft c.base.diagnostic cfg time.measured graph input actual.live.report := by
  rw [draft, ite_eq_left rfl, ReportText.draft_exact c.text (library_image c)]

theorem draft_rejects (c : Certificate files) (cfg : NativeConfig) (time : Public.Time)
    (graph : Nfa) (input : String) (actual : Worker) (backend : BackendResult)
    (different : backend ≠ actual.live.report) :
    draft c cfg time graph input actual backend = none := by
  simp [draft, different]

def validate (c : Certificate files) (rs : Resources) (time : Public.Time)
    (graph : Nfa) (input : String) (record : MatchReport.Record) :=
  let report := (route c).base.shared.outer.core.exec.base.report
  let it := (route c).iter.program
  let replay : MatchRelA4ValidateDecode.Matches := fun receiver subject =>
    ((ScalarRoute.executeBytes it (methods c) receiver rs.stateSlots subject.toUTF8).result.bind
      MatchRelA4Matches.Result.observe).map (·.exit.bit)
  MatchCleanup.validateWitness c.base.witness report.report replay
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord record) graph input

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) : Option Analysis := do
  let actual ← (worker c rs time cfg graph input).toOption
  let (record, released) ← draft c cfg time graph input actual actual.live.report
  let updated ← validate c rs time graph input record
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status, released, updated.released⟩

theorem analyzed (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) {a : Analysis}
    (observed : analyze c rs time cfg graph input = some a) :
    (worker c rs time cfg graph input).toOption = some a.worker ∧
    ∃ record, draft c cfg time graph input a.worker a.worker.live.report = some (record, a.replacedInput) ∧
      ∃ updated, validate c rs time graph input record = some updated ∧
        a.report = MatchRelA4ValidateRefine.toRecord updated.report ∧ a.validation = updated.status ∧
        a.replacedRelation = updated.released := by
  unfold analyze at observed
  obtain ⟨actual, ran, finished⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨⟨record, released⟩, built, finished⟩ := Option.bind_eq_some_iff.mp finished
  obtain ⟨updated, validated, same⟩ := Option.bind_eq_some_iff.mp finished
  cases same
  exact ⟨ran, record, built, updated, validated, rfl, rfl, rfl⟩

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) :
    analyze c rs time cfg graph input = PublicMatchExecution.analyze c.base rs time cfg graph input := by
  simp only [analyze, worker, DefaultMatchCall.run_exact c.dispatch, validate, methods_exact, PublicMatchExecution.analyze, draft_exact, route]
  rfl

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option Result := do
  let (prepared, drops, events) ← HintOwnership.prepare c.base c.hint rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output, drops, events, none⟩
  | .ok (tree, graph) =>
    let a ← analyze c rs time cfg graph input
    let output ← MatchCleanup.finish c.base.analyzerExit tree graph a.report a.validation
    return ⟨output, drops, events, some a⟩

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    run c rs time cfg pattern input = PublicMatchExecution.run c.base rs time cfg pattern input := by
  simp only [run, PublicMatchExecution.run, HintOwnership.prepare_exact, analyze_exact]
  rfl

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map Result.output

theorem early_result (c : Certificate files) {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {pattern input : String} (width : pattern.utf8ByteSize < 2^64)
    {error : MatchRelA4Unsupported.FrontendError} (failed : Parse.run cfg pattern = .error error) :
    ∃ drops events, run c rs time cfg pattern input =
      (MatchRoute.finish time cfg pattern input (.error error)).map
        (fun output => ⟨output, drops, events, none⟩) := by
  rw [run_exact]
  exact PublicMatchExecution.early_observation c.base rs time cfg pattern input width error failed

/-- Recover the actual parser tree, graph, worker record, draft and edited
report from the same execution that produced the observable return. -/
theorem returned_analysis (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64)
    {result : Result} {a : Analysis} (returned : run c rs time cfg pattern input = some result)
    (observed : result.analysis = some a) :
    ∃ tree graph, Parse.run cfg pattern = .ok tree ∧ Build.run rs tree = some graph ∧
      RustNfaArena.NfaWF rs graph ∧
      (worker c rs time cfg graph input).toOption = some a.worker ∧
      MatchCleanup.finish c.base.analyzerExit tree graph a.report a.validation = some result.output ∧
      ∃ record, draft c cfg time graph input a.worker a.worker.live.report = some (record, a.replacedInput) ∧
        ∃ updated, validate c rs time graph input record = some updated ∧
          a.report = MatchRelA4ValidateRefine.toRecord updated.report ∧ a.validation = updated.status := by
  unfold run at returned
  obtain ⟨⟨prepared, drops, events⟩, ready, finish⟩ := Option.bind_eq_some_iff.mp returned
  cases prepared with
  | error error =>
    obtain ⟨output, _, same⟩ := Option.bind_eq_some_iff.mp finish
    cases same
    cases observed
  | ok pair =>
    obtain ⟨tree, graph⟩ := pair
    obtain ⟨actual, ran, finish⟩ := Option.bind_eq_some_iff.mp finish
    obtain ⟨output, done, same⟩ := Option.bind_eq_some_iff.mp finish
    cases same
    cases observed
    rw [HintOwnership.prepare_exact] at ready
    obtain ⟨parsed, built, wf⟩ := PublicMatchExecution.prepared_graph c.base rs cfg pattern width ready
    obtain ⟨worker, record, draft, update, validated, report, status, _⟩ := analyzed c rs time cfg graph input ran
    exact ⟨tree, graph, parsed, built, wf, worker, done, record, draft, update, validated, report, status⟩

/-- Equality covers the library's full returned report or frontend error and
the cleanup trace on the public domain, including an executed UNKNOWN. -/
theorem full_return (c : Certificate files) {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {pattern input : String} (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input ∧
      Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  unfold execute
  rw [run_exact]
  exact ⟨PublicMatchExecution.public_eq c.base domain, PublicMatchExecution.complete c.base domain⟩

end RegexRel.SourceMatch.Trust.ForwardMatch
