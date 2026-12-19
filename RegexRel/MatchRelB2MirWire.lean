module

public import RegexRel.MatchRelB2MirAtomRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirWire

open MatchRelB2MirParse
open MatchRelB2MirAtomRefine (atomGrammarAlt)
open ParserSites (Fault)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)

/-- The native `FrontendError` stores the diagnostic's reported location.
    ParserSites also retains a separate semantic span for its proof relation. -/
def nativeError (f : Fault) : Error :=
  let location := MatchCLI.locationOf f.report
  { Error.ofFault f with span := ⟨location.start, location.stop⟩ }

def parse (policy : Policy) (input : String) : Except Error Expr :=
  match MatchRelB2MirCaptured.captured.inner atomGrammarAlt policy input with
  | .ok x => .ok x.expr
  | .error f => .error (MatchRelB2MirCaptured.captured.withDefaultHint (nativeError f))

theorem native_hint (f : Fault) :
    (MatchRelB2MirCaptured.captured.withDefaultHint (nativeError f)).hint = some (MatchCLI.guidance f.report) := by
  have known := congrArg Error.hint (MatchRelB2MirParseRefine.error_exact f)
  cases first : initialHint f <;>
    simpa [Plan.withDefaultHint, nativeError, Error.ofFault, MatchRelB2MirParseRefine.detailedError, first] using known

theorem public_parse_exact (policy : Policy) (input : String) :
    parse policy input =
      match ParserSites.parse policy input with
      | .ok x => .ok x.expr
      | .error f =>
        let location := MatchCLI.locationOf f.report
        .error ⟨MatchCLI.severity f.report, MatchCLI.messageOf f.report,
          ⟨location.start, location.stop⟩, some (MatchCLI.guidance f.report)⟩ := by
  unfold parse
  rw [MatchRelB2MirAtomRefine.atom_grammar_alt_exact, MatchRelB2MirParseRefine.captured_inner]
  cases ParserSites.parse policy input with
  | ok _ => rfl
  | error f =>
    have hint := native_hint f
    change Except.error (MatchRelB2MirCaptured.captured.withDefaultHint (nativeError f)) = _
    cases first : (nativeError f).hint <;>
      simp_all [Plan.withDefaultHint, nativeError, Error.ofFault]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem end_of_input_uses_reported_span :
    MatchRelB2MirParseRefine.errorSpan (parse MatchRelB2MirParseRefine.ascii "a{2") = some ⟨1, 3⟩ ∧
    MatchRelB2MirParseRefine.errorSpan (MatchRelB2MirCaptured.captured.run atomGrammarAlt
      MatchRelB2MirParseRefine.ascii "a{2") = some ⟨3, 3⟩ := by
  cbv


end RegexRel.MatchRelB2MirWire
