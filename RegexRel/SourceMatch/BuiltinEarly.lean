module

public import RegexRel.SourceMatch.BuiltinReference

/-! Distinguish a syntax error from a declined Match. Neither branch builds
a graph. The latter retains the selected backend and orientation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

open MatchRelA4Unsupported (DeclinedResult ofIssue ofSyntax expectedUnsupported)
open MatchRelG3Lift (convert)
open Public (Event)

def declined (cfg : NativeConfig) (t : Time) (sel : Selection) (pattern subject : String)
    (e : MatchCLI.Issue) : DeclinedResult :=
  let runtime := MatchRelA4BaseReport.invocationRuntime cfg.settings sel.backend
    (MatchOrient.mode sel.orientation)
  ⟨pattern, subject, expectedUnsupported runtime "regex" (ofIssue e)
    cfg.settings t.measured.parsingMs t.measured.parsingMs,
    MatchCLI.earlyDoc (cfg.request pattern subject) t.measured e⟩

theorem invalid {e : MatchCLI.SyntaxError} (ready : Parse.Ready pattern)
    (h : Parse.run cfg pattern = .error (ofSyntax e)) :
    run rs t cfg sel pattern subject = some (.error (convert (ofSyntax e)), []) := by
  rw [run,captured_analyzer_refines]
  simp only [contract,services,Parse.entry_exact _ _ _ ready,h,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem unsupported {e : MatchCLI.Issue} (ready : Parse.Ready pattern)
    (h : Parse.run cfg pattern = .error (ofIssue e)) (time : t.Valid subject.length) :
    run rs t cfg sel pattern subject =
      some (.ok (.inr (declined cfg t sel pattern subject e)), []) := by
  have bound := (Public.Time.width time).1.trans (by decide : 2^64 * 1000 < 2^128)
  have row := MatchRelA4Unsupported.captured_match_unsupported (cfg.request pattern subject)
    t.measured e sel.backend (MatchOrient.mode sel.orientation)
  simp only [ite_eq_left bound] at row
  rw [run,captured_analyzer_refines]
  simp only [contract,services,Parse.entry_exact _ _ _ ready,h,Option.bind_eq_bind,Option.bind_some]
  change ((MatchRelA4Unsupported.rejectResult MatchRelA4Unsupported.pinnedGate
    (cfg.request pattern subject) t.measured (ofIssue e) sel.backend
    (MatchOrient.mode sel.orientation)).toOption.map Sum.inr).bind
      (fun decl : Out => some (Except.ok (ε := MatchRelG3CliControl.AnalysisError) decl,
        ([] : List MatchRelG3Analyze.Cleanup))) = _
  rw [row]
  rfl

inductive Early (cfg : NativeConfig) (t : Time) (sel : Selection) (pattern subject : String) :
    Wire → List Event → Prop
  | syntax (e : MatchCLI.SyntaxError) (h : Parse.run cfg pattern = .error (ofSyntax e))
      (fields : Parse.Rejected cfg pattern (ofSyntax e)) :
      Early cfg t sel pattern subject (some (.error (convert (ofSyntax e)), [])) [.parseNow]
  | rejected (e : MatchCLI.Issue) (h : Parse.run cfg pattern = .error (ofIssue e))
      (fields : Parse.Rejected cfg pattern (ofIssue e)) :
      Early cfg t sel pattern subject (some (.ok (.inr (declined cfg t sel pattern subject e)), []))
        [.parseNow,.parseRead]

theorem early (pin : BuiltinPin.load files = some p)
    (domain : Domain rs t cfg pattern subject) {e} (h : Parse.run cfg pattern = .error e) :
    ∃ reads, Early cfg t sel pattern subject (analyze files rs t cfg sel pattern subject) reads := by
  rw [program pin]
  obtain ⟨f,_,rfl⟩ := (Parse.run_error ..).mp h
  cases k : f.report with
  | invalid issue =>
    rw [k] at h
    rw [invalid domain.parser h]
    exact ⟨_, .syntax issue h (Parse.on_failure _ _ _ h)⟩
  | declined issue =>
    rw [k] at h
    rw [unsupported domain.parser h domain.time]
    exact ⟨_, .rejected issue h (Parse.on_failure _ _ _ h)⟩

end RegexRel.SourceMatch.Builtin
