module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.WorkerResult
public import RegexRel.SourceMatch.Trust.Timings
public import RegexRel.SourceMatch.Public

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaArena (Nfa Resources)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods execute resultOf)
open MatchRelA4ValidateDecode (Error)
open MatchRelC3Timed (Invocation BackendResult Status)
open MatchRelG3RawNfa (NativeConfig resultRecord)
open MatchJSON (Measured)

/-- All component certificates must come from the library MIR in the same
admitted capture that provides the canonical public program. -/
structure CanonicalReportCertificate (files : PublicPin.Files) where
  lookup : MatchRelA1MirDecode.Lookup
  pinned : Fix04.PublicPin.load files = some lookup
  text : String
  captured : String.fromUTF8? files.nfa.mir = some text
  worker : WorkerResultCertificate (Artifact.rows text)
  validator : MatchesCertificate (Artifact.rows text)
  report : ReportBranchCertificate (Artifact.rows text)
  timings : TimingCertificate (Artifact.rows text)

def certifyCanonicalReport (files : PublicPin.Files) : Option (CanonicalReportCertificate files) :=
  match pinned : Fix04.PublicPin.load files with
  | none => none
  | some lookup =>
    match captured : String.fromUTF8? files.nfa.mir with
    | none => none
    | some text => do
      let rows := Artifact.rows text
      let worker ← certifyWorkerResults rows
      let validator ← certifyMatches rows
      let report ← certifyReportBranches rows
      let timings ← certifyTimings rows
      return ⟨lookup, pinned, text, captured, worker, validator, report, timings⟩

theorem certify_canonical_report_rejects_pin (files : PublicPin.Files)
    (rejected : Fix04.PublicPin.load files = none) : certifyCanonicalReport files = none := by
  unfold certifyCanonicalReport
  split <;> simp_all

/-- Exact validator decoding can reject a capture even after public pin
admission. The same rows feed the pin, worker and validator checks. -/
theorem certify_canonical_report_rejects_validator {files : PublicPin.Files} {text : String}
    (captured : String.fromUTF8? files.nfa.mir = some text)
    (rejected : certifyMatches (Artifact.rows text) = none) : certifyCanonicalReport files = none := by
  unfold certifyCanonicalReport
  split
  · rfl
  · split
    · rfl
    · rename_i decodedText decoded
      have same := Option.some.inj (decoded.symm.trans captured)
      subst decodedText
      cases worker : certifyWorkerResults (Artifact.rows text) <;> simp [worker, rejected]

def workerStatus : RustNfaMatch.Stop → Status
  | .decided true => .found
  | .decided false => .exhausted
  | .timeout => .timeout
  | .stateLimit _ => .stateLimit

/-- Decode the constructor reached by the timed execution. Its arguments are
the visited count, generated count and terminal time from that execution. -/
def decodedBackend {rows} (cert : WorkerResultCertificate rows) (x : Invocation)
    (r : RustNfaMatch.Report) : BackendResult :=
  (cert.results.layout (workerStatus r.stop)).pack "in_language" x.subject r.position.seen.card
    r.transitions (MatchSource.nanos x.samples r.polls)

theorem decoded_backend_project {rows} (cert : WorkerResultCertificate rows) (x : Invocation)
    (r : RustNfaMatch.Report) :
    decodedBackend cert x r = MatchRelC3Timed.projectReport x.subject (MatchSource.clock x.samples r.polls) r := by
  rw [decodedBackend, certified_worker_report]
  cases stop : r.stop with
  | decided answer => cases answer <;> simp [stop, workerStatus, MatchRelC3Timed.projectReport, MatchSource.clock]
  | timeout | stateLimit => simp [stop, workerStatus, MatchRelC3Timed.projectReport, MatchSource.clock]

/-- Execute the decoded dispatch and comparison branches, using the captured
report edits and the supplied replay and timing services. -/
def decodedValidation {rows} {Payload : Type} (cert : ReportBranchCertificate rows)
    (replay : MatchRelA4ValidateDecode.Matches) (svc : MatchRelA4ValidateDecode.Services)
    (r : MatchRelA4ValidateDecode.Report Payload) (g : Nfa) (subject : String) :
    Option (MatchRelA4ValidateDecode.Report Payload × Except Error Unit) :=
  if cert.edges.route r.verdict = 4 then some (r, .ok ()) else do
    let claimed ← MatchReportValidation.claim r.verdict
    let started ← svc.now
    let actual ← replay g subject
    if cert.edges.mismatch.select (actual != claimed) = 16 then
      MatchRelA4ValidateCaptured.captured.finish svc r started
    else some (r, .error (MatchRelA4ValidateRefine.mismatch svc subject claimed actual))

theorem decoded_validation_eq_captured {rows} {Payload : Type} (cert : ReportBranchCertificate rows)
    (replay : MatchRelA4ValidateDecode.Matches) (svc : MatchRelA4ValidateDecode.Services)
    (r : MatchRelA4ValidateDecode.Report Payload) (g : Nfa) (subject : String) :
    decodedValidation cert replay svc r g subject =
      MatchRelA4ValidateCaptured.captured.run replay svc r g subject := by
  have agrees (actual claimed : Bool) :
      cert.edges.mismatch.select (actual != claimed) = 16 ↔ actual = claimed := by
    rw [certified_report_compare cert]
    by_cases same : actual = claimed <;> simp [same]
  rw [decodedValidation, certified_report_dispatch, MatchRelA4ValidateRefine.captured_refines]
  cases MatchReportValidation.claim r.verdict <;> simp [agrees]

/-- Build the draft from the decoded worker constructor and validate it with
the decoded report branches, validator body and timing refresher. -/
def canonicalReport {files} (cert : CanonicalReportCertificate files) (m : Methods)
    (cfg : NativeConfig) (timing : Measured) (x : Invocation) (r : RustNfaMatch.Report) :
    Option (MatchReport.Record × Except Error Unit) := do
  let draft ← Report.draft cfg timing x.graph x.subject (decodedBackend cert.worker x r)
  (decodedValidation cert.report (replayFromMatches cert.validator m x.slots)
    (reportServicesFromTimings cert.timings MatchRelG3Diagnostic.debugString timing.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) x.graph x.subject).map
      (fun (updated, status) => (MatchRelA4ValidateRefine.toRecord updated, status))

theorem canonical_report_of_worker {files : PublicPin.Files} {f : Service}
    {mem : Edges.Memory} {hash : Seen.Hash} {x : Invocation} {stride : Nat}
    {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}
    (cert : CanonicalReportCertificate files) (cfg : NativeConfig) (timing : Measured)
    (width : Report.PhasesFit timing) (worker : NfaEvidence files.nfa f mem hash x stride r out o) :
    canonicalReport cert (Edges.methods f mem) cfg timing x r =
      some (resultRecord cfg timing x.graph x.samples x.subject r, .ok ()) := by
  have backend : decodedBackend cert.worker x r = out.live.report := by
    rw [decoded_backend_project, worker.timed.observations.1]
  rw [canonicalReport, backend]
  simp only [decoded_validation_eq_captured,
    certified_report_with_refresh cert.validator cert.timings (Edges.methods f mem) x.slots timing]
  exact source_report_validation (Fix04.PublicPin.nfa_bound cert.pinned) cfg timing width worker

/-- The checked final worker constructor and validator/report fragments
compose on the same worker result and subject as the completed public run. -/
theorem checked_public_match_report_refines {files : PublicPin.Files} {rs : Resources}
    {t : Public.Time} {cfg : NativeConfig} {pattern subject : String}
    (cert : CanonicalReportCertificate files) (domain : Public.Domain rs t cfg pattern subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ tree g r out o,
      Public.Detail files.nfa rs t cfg pattern subject tree g r out o ∧
      let x := Public.invocation rs t.worker cfg g subject
      let record := resultRecord cfg t.measured g t.worker subject r
      decodedBackend cert.worker x r = out.live.report ∧
      execute cert.validator.program Public.methods g rs.stateSlots (sourceWord subject) = some (resultOf 0 o) ∧
      canonicalReport cert Public.methods cfg t.measured x r = some (record, .ok ()) ∧
      Public.analyze files rs t cfg pattern subject = some (.ok (.inl record), [.graph, .expression]) ∧
      Public.Answer (Public.Fit rs t cfg pattern subject) (Public.Member cfg pattern subject) record := by
  obtain ⟨tree, g, r, out, o, detail, reported, answer⟩ :=
    ((analyze_match_source_complete cert.pinned domain).admitted).mp admitted
  have pin := Fix04.PublicPin.nfa_bound cert.pinned
  obtain ⟨other, ⟨replayed, returned, _, _, _⟩, _⟩ :=
    matches_source_trace pin binary_valid (Edges.packed_valid detail.layout.wf false)
      detail.layout.wf detail.layout.slots subject
  have same := congrArg Validator.Trace.result (Option.some.inj (replayed.symm.trans detail.worker.validation))
  change other = o at same
  subst other
  refine ⟨tree, g, r, out, o, detail, ?_, ?_, ?_, reported, answer⟩
  · rw [decoded_backend_project, detail.worker.timed.observations.1]
  · rw [certified_program cert.validator]
    exact returned
  · exact canonical_report_of_worker cert cfg t.measured (Public.Time.width domain.time) detail.worker

end RegexRel.SourceMatch.Trust
