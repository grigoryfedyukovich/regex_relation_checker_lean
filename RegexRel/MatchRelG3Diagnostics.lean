module
public import RegexRel.MatchRelG3Total
public import RegexRel.MatchRelG3DiagnosticRefine
@[expose] public section
namespace RegexRel.MatchRelG3Diagnostics
open MatchReport (Record)
open MatchRelA4ValidateDecode (Matches Error)
open MatchRelA4ValidateRefine (checkRecordWithDebug checkRecord recordServices ofRecord captured_refines)
open MatchRelG3Analyze (Input run captured captured_analyzer_refines contract)
open MatchRelG3Measured (Analyzer)
open RustNfaArena (Nfa)
open MatchCLI (Request)
open RegexConfig (Selection)

/-- Changing the formatter has exactly one possible effect. Even then the
two runs return the same unmodified record, and both take the error path. -/
theorem validation_stability (debug : String → String) (replay : Matches) (ms : Nat)
    (x : Record) (g : Nfa) (s : String) :
    checkRecordWithDebug debug replay ms x g s = checkRecord replay ms x g s ∨
    ∃ before after,
      checkRecord replay ms x g s = some (x,.error before) ∧
      checkRecordWithDebug debug replay ms x g s = some (x,.error after) := by
  unfold checkRecord checkRecordWithDebug
  rw [captured_refines,captured_refines]
  cases MatchReportValidation.claim (ofRecord x).verdict with
  | none => exact .inl rfl
  | some claimed =>
    have stamp (d : String → String) : (recordServices d ms).now = some 0 := rfl
    simp only [stamp,Option.bind_some]
    cases replay g s with
    | none => exact .inl rfl
    | some actual =>
      simp only [Option.bind_some]
      by_cases same : actual = claimed
      · simp only [ite_eq_left same]
        exact .inl rfl
      · simp only [ite_eq_right same,Option.map_some, MatchRelA4ValidateRefine.record_round_trip]
        exact .inr ⟨_,_,rfl,rfl⟩

def withDiagnostics (m : Analyzer) (debug : String → String) (replay : Matches) (ms : Nat) : Analyzer :=
  {m with validate := checkRecordWithDebug debug replay ms}

/-- Missing service results and arithmetic overflows are stable too.
On mismatches the draft is released first, followed by graph and AST. -/
theorem analysis_stability (m : Analyzer) (input : Input Request Selection)
    (debug : String → String) (replay : Matches) (ms : Nat)
    (original : m.validate = checkRecord replay ms) :
    run captured (withDiagnostics m debug replay ms) input = run captured m input ∨
    ∃ before after,
      run captured m input = some (.error before,[.report,.graph,.expression]) ∧
      run captured (withDiagnostics m debug replay ms) input =
        some (.error after,[.report,.graph,.expression]) := by
  rw [captured_analyzer_refines,captured_analyzer_refines]
  simp only [contract,withDiagnostics,original,Option.bind_eq_bind]
  cases m.parse input.pattern input.config with
  | none => exact .inl rfl
  | some parse =>
    cases parse with
    | error e => cases e
    | ok tree =>
      simp only [Option.bind_some]
      cases m.compile tree with
      | none => exact .inl rfl
      | some g =>
        simp only [Option.bind_some]
        cases m.dispatch input.backend tree g input.subject input.config with
        | none => exact .inl rfl
        | some raw =>
          simp only [Option.bind_some]
          cases m.report g input.subject raw input.config (m.elapsed .parse (m.now .parse))
              (m.elapsed .build (m.now .build)) input.backend with
          | none => exact .inl rfl
          | some draft =>
            simp only [Option.bind_some]
            rcases validation_stability debug replay ms draft g input.subject with eq|⟨b,a,hb,ha⟩
            · rw [eq]; exact .inl rfl
            · rw [hb,ha]
              exact .inr ⟨_,_,rfl,rfl⟩

end RegexRel.MatchRelG3Diagnostics
