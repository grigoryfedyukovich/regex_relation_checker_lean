module

public import RegexRel.SourceMatch.Trust.Methods
public import RegexRel.SourceMatch.Trust.Parser
public import RegexRel.SourceMatch.Trust.Compiler
public import RegexRel.SourceMatch.Trust.NfaServices

/-! Same-image composition for the canonical forward Match analysis. A
certificate links the decoded parser slices, compiler, NFA services and
existing timed worker and report to one library capture. The runner consumes
original pattern and subject text and derives the worker result internally.

The grammar rules outside the parser slices, allocation and pointer services,
Rust lowering, and the selected configuration retain their respective
contracts. Publication and configuration dispatch are separate boundaries.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MatchPipeline

open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchRelA4Unsupported (FrontendError)
open MatchRelA4ValidateDecode (Error)
open MatchRelA4Matches (Methods resultOf)
open MatchRelG3RawNfa (NativeConfig resultRecord)
open MatchRelC3Timed (CallsAgree Invocation)
open RustPublicParsedMatch (sourceWord)

structure Certificate (files : PublicPin.Files) where
  report : CanonicalReportCertificate files
  parser : Parser.Program
  parserDecoded : Parser.decode report.text = some parser
  compiler : Compiler.Program
  compilerDecoded : Compiler.decode report.text = some compiler
  methods : NfaServices.Certificate report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let report ← certifyCanonicalReport files
  match parsed : Parser.decode report.text with
  | none => none
  | some parser =>
    match compiled : Compiler.decode report.text with
    | none => none
    | some compiler => do
      let methods ← NfaServices.decode report.text
      pure ⟨report, parser, parsed, compiler, compiled, methods⟩

def Certificate.link {files : PublicPin.Files} (cert : Certificate files) : Methods :=
  ⟨NfaServices.start cert.methods, NfaServices.step cert.methods, NfaServices.accept cert.methods⟩

theorem Certificate.agreement {files : PublicPin.Files} (cert : Certificate files)
    (graph : Nfa) (slots : Nat) : CallsAgree cert.link graph slots :=
  ⟨NfaServices.start_exact cert.methods graph slots,
    fun ids ch _ => NfaServices.step_exact cert.methods graph slots ids ch,
    fun ids canonical => NfaServices.accept_exact cert.methods graph ids canonical⟩

abbrev Prepared := Except FrontendError (Parsed × Nfa)
abbrev Analyzed := Except FrontendError (MatchReport.Record × Except Error Unit)

def prepare {files : PublicPin.Files} (cert : Certificate files) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) : Option Prepared := do
  let parsed ← Parser.runText cert.report.text MatchRelB2MirEndpoint.defaultAddress cfg.policy pattern
  match parsed with
  | .error diagnostic => pure (.error diagnostic)
  | .ok tree =>
    let graph ← Compiler.fromExpr cert.compiler rs (eraseAnchors tree.expr)
    pure (.ok (tree, graph))

def timed {files : PublicPin.Files} (cert : Certificate files) (x : Invocation) :
    Except MatchRelC3Timed.Fault MatchRelC3Timed.Execution :=
  MatchRelC3Timed.execute MatchRelC3Timed.pinnedWorker cert.link x

def analyze {files : PublicPin.Files} (cert : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern subject : String) : Option Analyzed := do
  let prepared ← prepare cert rs cfg pattern
  match prepared with
  | .error diagnostic => pure (.error diagnostic)
  | .ok (_, graph) =>
    let invocation := Public.invocation rs time.worker cfg graph subject
    let worker ← (timed cert invocation).toOption
    let result ← canonicalReport cert.report cert.link cfg time.measured invocation worker.worker
    pure (.ok result)

def run (files : PublicPin.Files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) : Option Analyzed := do
  let cert ← certify files
  analyze cert rs time cfg pattern subject

theorem prepare_exact {files : PublicPin.Files} (cert : Certificate files) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) (size : pattern.utf8ByteSize < 2 ^ 64) :
    prepare cert rs cfg pattern =
      match Parse.run cfg pattern with
      | .error diagnostic => some (.error diagnostic)
      | .ok tree => (Build.run rs tree).map (fun graph => .ok (tree, graph)) := by
  have parse :
      Parser.runText cert.report.text MatchRelB2MirEndpoint.defaultAddress cfg.policy pattern =
        some (Parse.run cfg pattern) := by
    rw [Parser.run_public_exact cert.parserDecoded _ _ _ size, Parse.run_exact]
    cases ParserSites.parse cfg.policy pattern <;> rfl
  unfold prepare
  rw [parse]
  simp only [Bind.bind, Option.bind]
  cases Parse.run cfg pattern with
  | error => rfl
  | ok tree =>
    simp only
    rw [Compiler.from_expr_exact cert.compilerDecoded, ← Build.run_eq]
    cases Build.run rs tree <;> rfl

theorem preserves_frontend_error {files : PublicPin.Files} (cert : Certificate files)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern subject : String)
    (size : pattern.utf8ByteSize < 2 ^ 64) {diagnostic : FrontendError}
    (failed : Parse.run cfg pattern = .error diagnostic) :
    analyze cert rs time cfg pattern subject = some (.error diagnostic) := by
  simp [analyze, prepare_exact cert rs cfg pattern size, failed]

/-- Successful original-text composition on the existing canonical Match
domain. No worker result, validator response, or report agreement is an input.
The timed worker and replay call the same admitted NFA methods. -/
theorem checked_match_pipeline_refines {files : PublicPin.Files} {rs : Resources}
    {time : Public.Time} {cfg : NativeConfig} {pattern subject : String}
    (cert : Certificate files) (domain : Public.Domain rs time cfg pattern subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ tree graph model observed outcome,
      Public.Detail files.nfa rs time cfg pattern subject tree graph model observed outcome ∧
      let x := Public.invocation rs time.worker cfg graph subject
      let record := resultRecord cfg time.measured graph time.worker subject model
      prepare cert rs cfg pattern = some (.ok (tree, graph)) ∧
      timed cert x = .ok (MatchRelC3Timed.expected x model (MatchSource.clock x.samples model.polls)) ∧
      MatchRelA4Matches.execute cert.report.validator.program cert.link graph rs.stateSlots
        (sourceWord subject) = some (resultOf 0 outcome) ∧
      analyze cert rs time cfg pattern subject = some (.ok (record, .ok ())) ∧
      Public.analyze files rs time cfg pattern subject = some (.ok (.inl record), [.graph, .expression]) ∧
      Public.Answer (Public.Fit rs time cfg pattern subject)
        (Public.Member cfg pattern subject) record := by
  obtain ⟨tree, graph, model, observed, outcome, detail, _, validation, finished, publicResult, answer⟩ :=
    checked_public_match_report_refines cert.report domain admitted
  let x := Public.invocation rs time.worker cfg graph subject
  have agree := cert.agreement graph rs.stateSlots
  have prepared : prepare cert rs cfg pattern = some (.ok (tree, graph)) := by
    have bytes := domain.parser.bytes.trans_lt (by decide : MatchRelB2MirSafety.sliceLimit < 2 ^ 64)
    simp [prepare_exact cert rs cfg pattern bytes, detail.parsed, detail.built]
  have executed :
      timed cert x = .ok (MatchRelC3Timed.expected x model (MatchSource.clock x.samples model.polls)) := by
    unfold timed
    rw [MatchRelC3Timed.execute_timed_exact cert.link x detail.layout.wf detail.layout.slots agree domain.scalarWidth]
    exact congrArg (MatchRelC3Timed.withTiming x) detail.worker.model
  have checked := (replace_validator cert.report detail.layout.wf detail.layout.slots
    cert.link agree subject).trans validation
  have reported := (replace_report_validator cert.report (x := x) detail.layout.wf detail.layout.slots
    cert.link agree cfg time.measured model).trans finished
  refine ⟨tree, graph, model, observed, outcome, detail, prepared, executed, checked, ?_, publicResult, answer⟩
  simp only [analyze, prepared, Bind.bind, Option.bind]
  change ((timed cert x).toOption >>= fun worker =>
    (canonicalReport cert.report cert.link cfg time.measured x worker.worker).bind (fun result => some (.ok result : Analyzed))) = _
  rw [executed]
  change (canonicalReport cert.report cert.link cfg time.measured x model).bind (fun result => some (.ok result : Analyzed)) = _
  rw [reported]
  rfl

end RegexRel.SourceMatch.Trust.MatchPipeline
