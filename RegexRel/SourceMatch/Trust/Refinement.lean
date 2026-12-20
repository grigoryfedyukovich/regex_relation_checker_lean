module

public import RegexRel.SourceMatch.Trust.Pin
public import RegexRel.SourceMatch.Trust.Trace
public import RegexRel.SourceMatch.ReportBody
public import RegexRel.SourceMatch.PublicPin

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaArena (Nfa NfaWF Resources interpret)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods Result execute resultOf initialFrame)
open MatchRelA4 (Observation)
open MatchRelC3Timed (CallsAgree)

def readMatches (text : String) : Option (MatchesCertificate (Artifact.rows text)) :=
  certifyMatches (Artifact.rows text)

theorem readMatches_of_load {files : PublicPin.Files} {p} {text : String}
    (pin : PublicPin.load files = some p) (utf8 : files.nfa.mir = text.toUTF8)
    (locals : PublicPin.pin51832.localDecls (Artifact.rows text) = matchesPreamble) :
    (readMatches text).isSome = true := by
  have exactImage := PublicPin.library_bound pin
  rw [utf8] at exactImage
  have listed := List.mem_of_getElem? (rfl :
    PublicPin.pinBodies[109]? = some PublicPin.pin51832)
  exact certify_matches_iff.mpr ⟨exactImage.read listed, locals⟩

def matchesFirstPartyBody : MatchRelA4Matches.Callee → Option PublicPin.Body
  | .start => some PublicPin.pin51490
  | .advance => some PublicPin.pin51507
  | .accept => some PublicPin.pin51675
  | _ => none

/-- Resolution of a first-party call boundary in the same admitted MIR
image. Its executable model remains supplied through Methods. -/
theorem certified_first_party_body {text : String} {contract : Contract} {line : Nat}
    (image : PublicPin.Image text.toUTF8 PublicPin.pinBodies)
    (listed : contract ∈ matchesContracts) (origin : contract.boundary = .firstParty line) :
    ∃ body, matchesFirstPartyBody contract.target = some body ∧ body.first = line ∧
      PublicPin.Bound body (Artifact.rows text) := by
  simp only [matchesContracts, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases origin
  · exact ⟨PublicPin.pin51490, rfl, rfl,
      image.read (List.mem_of_getElem? (rfl : PublicPin.pinBodies[105]? = some PublicPin.pin51490))⟩
  · exact ⟨PublicPin.pin51507, rfl, rfl,
      image.read (List.mem_of_getElem? (rfl : PublicPin.pinBodies[106]? = some PublicPin.pin51507))⟩
  · exact ⟨PublicPin.pin51675, rfl, rfl,
      image.read (List.mem_of_getElem? (rfl : PublicPin.pinBodies[107]? = some PublicPin.pin51675))⟩

theorem certified_matches_control {rows} (cert : MatchesCertificate rows)
    (m : Methods) (g : Nfa) (slots : Nat) (subject : String) :
    (execute cert.program m g slots (sourceWord subject)).bind Result.observe =
      Validator.run m g slots subject := by
  rw [certified_program cert, Validator.run_from_mir]

/-- The certified Nfa::matches body and the UTF-8 validator agree for
arbitrary implementations of the three NFA operations. The trace records
the actual validator polls including the possible final EOF. -/
theorem certified_matches_trace {rows} (cert : MatchesCertificate rows)
    (m : Methods) (g : Nfa) (slots : Nat) (subject : String) :
    (execute cert.program m g slots (sourceWord subject)).bind (fun result =>
      (result.observe).map (Validator.record subject 0 (sourceWord subject))) =
      Validator.traced m g slots subject := by
  rw [(Validator.execution_record m g slots subject).1, ← certified_matches_control cert]
  cases execute cert.program m g slots (sourceWord subject) <;> rfl

/-- Execute the admitted 17-block validator with the canonical NFA
contracts. Both the typed MIR result and the independently checked byte
trace determine membership on the original UTF-8 input. -/
theorem checked_canonical_validator_refines_mir {rows rs g slots}
    (cert : MatchesCertificate rows) (wf : NfaWF rs g)
    (room : g.states.length ≤ slots) (m : Methods) (agree : CallsAgree m g slots)
    (subject : String) :
    ∃! o : Observation,
      Validator.run m g slots subject = some o ∧
      execute cert.program m g slots (sourceWord subject) = some (resultOf 0 o) ∧
      (o.exit.bit = true ↔ sourceWord subject ∈ (interpret g wf).toMathlib.accepts) ∧
      Validator.Observed subject o := by
  obtain ⟨o, ⟨ran, returned, meaning, _, observed⟩, _⟩ :=
    Validator.exact_trace wf room m agree subject
  refine ⟨o, ⟨ran, ?_, meaning, observed⟩, fun _ h => Option.some.inj (h.1.symm.trans ran)⟩
  rwa [certified_program cert]

theorem certified_execution_trace {rows} (cert : MatchesCertificate rows)
    {m : Methods} {g : Nfa} {slots : Nat} {subject : String} {result : Result}
    (returned : execute cert.program m g slots (sourceWord subject) = some result) :
    ∃ trace, Execution cert.program m g slots 0 (initialFrame (sourceWord subject)) trace result ∧
      ∀ target, Event.direct target ∈ trace →
        ∃ contract ∈ matchesContracts, contract.target = target := by
  unfold execute at returned
  obtain ⟨trace, _, execution⟩ := execution_of_run returned
  exact ⟨trace, execution, execution.call_closed cert.typed⟩

def replayFromMatches {rows} (cert : MatchesCertificate rows) (m : Methods) (slots : Nat) :
    MatchRelA4ValidateDecode.Matches := fun g subject =>
  ((execute cert.program m g slots (sourceWord subject)).bind Result.observe).map (·.exit.bit)

theorem certified_report_replay {rows} (cert : MatchesCertificate rows) (m : Methods) (slots : Nat) :
    replayFromMatches cert m slots = Report.replay m slots := by
  funext g subject
  rw [replayFromMatches, certified_matches_control cert m g slots subject]
  cases ran : Validator.traced m g slots subject <;> simp [Report.replay, Validator.run, ran]

/-- Certificate execution may directly replace the membership callback in
the existing report validator. All report updates and errors are preserved. -/
theorem certified_report_validation {rows} (cert : MatchesCertificate rows)
    (m : Methods) (slots : Nat) (timing : MatchJSON.Measured) (record : MatchReport.Record)
    (graph : Nfa) (subject : String) :
    MatchRelA4ValidateRefine.checkRecordWithDebug MatchRelG3Diagnostic.debugString
      (replayFromMatches cert m slots) timing.validationMs record graph subject =
      Report.validate m timing graph slots subject record := by
  rw [certified_report_replay, Report.validate]

/-- The same substitution extends through draft construction, including
failure before the report validator runs. -/
theorem certified_report_pipeline {rows} (cert : MatchesCertificate rows)
    (m : Methods) (cfg : MatchRelG3RawNfa.NativeConfig) (timing : MatchJSON.Measured)
    (graph : Nfa) (slots : Nat) (subject : String) (backend : MatchRelC3Timed.BackendResult) :
    (Report.draft cfg timing graph subject backend).bind (fun record =>
      MatchRelA4ValidateRefine.checkRecordWithDebug MatchRelG3Diagnostic.debugString
        (replayFromMatches cert m slots) timing.validationMs record graph subject) =
      Report.run m cfg timing graph slots subject backend := by
  simp only [Report.run, certified_report_validation cert m slots timing]

end RegexRel.SourceMatch.Trust
