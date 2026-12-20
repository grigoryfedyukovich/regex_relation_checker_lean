module

public import RegexRel.SourceMatch.PublicRun

/-! Exact pre-compilation outcomes. Only a declined pattern reads a duration. -/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (DeclinedResult ofIssue ofSyntax expectedUnsupported)
open RustNfaArena (Resources)
open MatchRelG3Lift (Wire convert)

variable {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

theorem Time.width {n : Nat} (h : t.Valid n) : Report.PhasesFit t.measured := by
  obtain ⟨_, a,b,c,_⟩ := h
  unfold Report.PhasesFit Time.measured MatchSource.millis
  dsimp
  omega

def declined (cfg : NativeConfig) (t : Time) (pattern subject : String)
    (e : MatchCLI.Issue) : DeclinedResult :=
  let runtime := MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward
  ⟨pattern, subject, expectedUnsupported runtime "regex" (ofIssue e)
    cfg.settings t.measured.parsingMs t.measured.parsingMs,
    MatchCLI.earlyDoc (cfg.request pattern subject) t.measured e⟩

theorem run_invalid {e : MatchCLI.SyntaxError}
    (h : Parse.run cfg pattern = .error (ofSyntax e)) :
    run rs t.worker t.measured cfg pattern subject = some (.error (convert (ofSyntax e)), []) := by
  rw [run, MatchRelG3ApiEntry.default_api_contract]
  simp only [MatchRelG3Analyze.contract, calls, h, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem run_declined {e : MatchCLI.Issue} {n : Nat}
    (h : Parse.run cfg pattern = .error (ofIssue e)) (time : t.Valid n) :
    run rs t.worker t.measured cfg pattern subject =
      some (.ok (.inr (declined cfg t pattern subject e)), []) := by
  have bound := (Time.width time).1.trans (by decide : 2^64 * 1000 < 2^128)
  have row := MatchRelA4Unsupported.captured_match_unsupported (cfg.request pattern subject)
    t.measured e .automata .forward
  simp only [ite_eq_left bound] at row
  rw [run, MatchRelG3ApiEntry.default_api_contract]
  simp only [MatchRelG3Analyze.contract, calls, h, Option.bind_eq_bind, Option.bind_some]
  change ((MatchRelA4Unsupported.rejectResult MatchRelA4Unsupported.pinnedGate
    (cfg.request pattern subject) t.measured (ofIssue e) .automata .forward).toOption.map Sum.inr).bind
      (fun decl : MatchRelG3Lift.Out => some (Except.ok (ε := MatchRelG3CliControl.AnalysisError) decl, ([] : List MatchRelG3Analyze.Cleanup))) = _
  rw [row]
  rfl

inductive Early (cfg : NativeConfig) (t : Time) (pattern subject : String) : Wire → List Event → Prop
  | invalid (e : MatchCLI.SyntaxError) (h : Parse.run cfg pattern = .error (ofSyntax e))
      (fields : Parse.Rejected cfg pattern (ofSyntax e)) :
      Early cfg t pattern subject (some (.error (convert (ofSyntax e)), [])) [.parseNow]
  | unsupported (e : MatchCLI.Issue) (h : Parse.run cfg pattern = .error (ofIssue e))
      (fields : Parse.Rejected cfg pattern (ofIssue e)) :
      Early cfg t pattern subject (some (.ok (.inr (declined cfg t pattern subject e)), []))
        [.parseNow,.parseRead]

theorem early_cases {e : MatchRelA4Unsupported.FrontendError}
    (h : Parse.run cfg pattern = .error e) (time : t.Valid subject.length) :
    ∃ reads, Early cfg t pattern subject (run rs t.worker t.measured cfg pattern subject) reads := by
  obtain ⟨f, _, rfl⟩ := (Parse.run_error ..).mp h
  cases k : f.report with
  | invalid issue =>
    rw [k] at h
    rw [run_invalid h]
    exact ⟨_, .invalid issue h (Parse.on_failure _ _ _ h)⟩
  | declined issue =>
    rw [k] at h
    rw [run_declined h time]
    exact ⟨_, .unsupported issue h (Parse.on_failure _ _ _ h)⟩

end RegexRel.SourceMatch.Public
