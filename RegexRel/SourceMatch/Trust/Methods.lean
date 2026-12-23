module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.Canonical
public import RegexRel.SourceMatch.Trust.Start
public import RegexRel.SourceMatch.Trust.Advance
public import RegexRel.SourceMatch.Trust.Accepting

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaArena (Nfa NfaWF Resources)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods execute resultOf execute_matches_canonical)
open MatchRelC3Timed (Invocation CallsAgree)
open MatchRelG3RawNfa (NativeConfig resultRecord)
open MatchJSON (Measured)

/-- Agreement is required on canonical subset arguments of this graph only. -/
theorem replace_validator {files : PublicPin.Files} (report : CanonicalReportCertificate files)
    {rs : Resources} {g : Nfa} {slots : Nat} (wf : NfaWF rs g)
    (room : g.states.length ≤ slots) (m : Methods) (agree : CallsAgree m g slots)
    (subject : String) :
    execute report.validator.program m g slots (sourceWord subject) =
      execute report.validator.program Public.methods g slots (sourceWord subject) := by
  have p : CallsAgree Public.methods g slots :=
    (NfaPin.methods_linked (Fix04.PublicPin.nfa_bound report.pinned) binary_valid
      (Edges.packed_valid wf false) slots).2
  rw [certified_program report.validator,
    execute_matches_canonical wf room m agree.start agree.advance agree.accept,
    execute_matches_canonical wf room Public.methods p.start p.advance p.accept]

/-- The decoded report includes the validation control flow, timing update and
all error branches. The argument only compares replay at the actual invocation. -/
theorem replace_report_validator {files : PublicPin.Files} (report : CanonicalReportCertificate files)
    {rs : Resources} {x : Invocation} (wf : NfaWF rs x.graph)
    (room : x.graph.states.length ≤ x.slots) (m : Methods) (agree : CallsAgree m x.graph x.slots)
    (cfg : NativeConfig) (timing : Measured) (r : RustNfaMatch.Report) :
    canonicalReport report m cfg timing x r =
      canonicalReport report Public.methods cfg timing x r := by
  have same := replace_validator report wf room m agree x.subject
  simp only [canonicalReport, decodedValidation, replayFromMatches, same]


/-- The decoder shares one set of rows across the validator and all three
first-party methods. It cannot combine certificates from different images. -/
structure CheckedMethods (rows : List String) where
  start : StartCertificate rows
  advance : AdvanceCertificate rows
  acceptance : Accepting.Certificate rows

def readMethods (rows : List String) : Option (CheckedMethods rows) := do
  let start ← certifyStart rows
  let advance ← certifyAdvance rows
  let acceptance ← Accepting.certify rows
  return ⟨start, advance, acceptance⟩

def readReportMethods (files : PublicPin.Files) :
    Option ((report : CanonicalReportCertificate files) × CheckedMethods (Artifact.rows report.text)) := do
  let report ← certifyCanonicalReport files
  let methods ← readMethods (Artifact.rows report.text)
  return ⟨report, methods⟩

def CheckedMethods.link {rows} (decoded : CheckedMethods rows) : Methods :=
  ⟨startMethod decoded.start, checkedAdvance decoded.advance modelAdvanceCalls,
    Accepting.method decoded.acceptance⟩

theorem CheckedMethods.agrees {rows} (decoded : CheckedMethods rows) (g : Nfa) (slots : Nat) :
    CallsAgree decoded.link g slots :=
  ⟨certified_start_eq decoded.start g slots,
    fun ids ch _ => checked_advance_eq decoded.advance modelAdvanceCalls
      model_advance_calls_agree g slots ids ch,
    fun ids canonical => Accepting.method_agrees decoded.acceptance g ids canonical⟩

/-- The admitted report now uses the checked first-party method decoders
for the three calls from the validator. The theorem does not ask the caller
for a Methods implementation or its agreement. Services inside each decoded
method and the uncovered parser, builder, and worker steps keep their contracts. -/
theorem checked_method_report_refines {files : PublicPin.Files} {rs : Resources}
    {t : Public.Time} {cfg : NativeConfig} {pattern subject : String}
    (cert : CanonicalReportCertificate files)
    (decoded : CheckedMethods (Artifact.rows cert.text))
    (domain : Public.Domain rs t cfg pattern subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ tree g r out o,
      Public.Detail files.nfa rs t cfg pattern subject tree g r out o ∧
      let x := Public.invocation rs t.worker cfg g subject
      let record := resultRecord cfg t.measured g t.worker subject r
      decodedBackend cert.worker x r = out.live.report ∧
      execute cert.validator.program decoded.link g rs.stateSlots (sourceWord subject) = some (resultOf 0 o) ∧
      canonicalReport cert decoded.link cfg t.measured x r = some (record, .ok ()) ∧
      Public.analyze files rs t cfg pattern subject = some (.ok (.inl record), [.graph, .expression]) ∧
      Public.Answer (Public.Fit rs t cfg pattern subject) (Public.Member cfg pattern subject) record := by
  obtain ⟨tree, g, r, out, o, detail, backend, ran, published, observed, answer⟩ :=
    checked_public_match_report_refines cert domain admitted
  have same := decoded.agrees g rs.stateSlots
  refine ⟨tree, g, r, out, o, detail, backend, ?_, ?_, observed, answer⟩
  · exact (replace_validator cert detail.layout.wf detail.layout.slots decoded.link
      same subject).trans ran
  · exact (replace_report_validator cert (x := Public.invocation rs t.worker cfg g subject)
      detail.layout.wf detail.layout.slots decoded.link same cfg t.measured r).trans published

end RegexRel.SourceMatch.Trust
