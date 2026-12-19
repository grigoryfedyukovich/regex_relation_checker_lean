module

public import RegexRel.MatchRelF3ConfiguredJson
public import RegexRel.MatchRelF1Controls
public import RegexRel.MatchText
public import RegexRel.MatchSource

@[expose] public section
namespace RegexRel.MatchRelF3

open MatchCLI MatchJSON
open MatchOrient (Limits worker nextSelection reportedSelection)

theorem automatic_match_reset {text : List String} (qualified : MatchSource.decodeOrientation text = some ())
    (resources : RustNfaArena.Resources) (g : RustNfaArena.Nfa) (e : RustAstAdapter.Expr)
    (backend : RegexConfig.Backend) (limits : Limits) (subject : String) (analysisMs : Nat)
    (previous : Option α) :
    nextSelection .auto true previous = none ∧ reportedSelection .auto true previous = none ∧
    MatchArena.invoke resources g e (worker backend) .auto limits subject analysisMs =
      MatchArena.invoke resources g e (worker backend) .forward limits subject analysisMs ∧
    text[776]? = some "            self.clear_selection();" :=
  ⟨rfl, rfl, MatchArena.auto_eq .., (MatchSource.routing_lines qualified).1⟩

def validationMessage (subjectDebug : String) (claimed actual : Bool) : String :=
  "match(" ++ subjectDebug ++ ") reported " ++ toString claimed ++
    " but independent NFA replay says " ++ toString actual

/-- Debug strings are supplied by the process boundary. A replay conflict
bypasses normal publication and uses the internal-error stream and exit code. -/
def validationFailureBytes (configBytes : ByteArray) (subjectDebug : String) (debugArgs : List String)
    (result : Option (Except (Bool × Bool) MatchReport.Record)) : Option Process :=
  match result with
  | some (.error (claimed, actual)) =>
    some (MatchConfig.attach configBytes (MatchText.internal
      (validationMessage subjectDebug claimed actual) debugArgs))
  | _ => none

theorem validation_failure_process {outcome : Option (Except (Bool × Bool) MatchReport.Record)}
    {claimed actual : Bool} (failed : outcome = some (.error (claimed, actual))) (configBytes : ByteArray)
    (subjectDebug : String) (args : List String) :
    ∃ process, validationFailureBytes configBytes subjectDebug args outcome = some process ∧
      process.code = 3 ∧ process.out = configBytes ∧ process.err ≠ ByteArray.empty ∧
      readText process.err = some
        (MatchText.internalText (validationMessage subjectDebug claimed actual) args) := by
  let msg := validationMessage subjectDebug claimed actual
  have channels := MatchText.internal_channels msg args
  refine ⟨MatchConfig.attach configBytes (MatchText.internal msg args), ?_, channels.1,
    ?_, channels.2.2.2, channels.2.2.1⟩
  · rw [failed]
    rfl
  · simp only [MatchConfig.attach, channels.2.1, ByteArray.append_empty]

theorem validation_rejection_control (p : MatchReport.Parameters) (v : Nat) (bytes : ByteArray) :
    ∃ positive negative,
      validationFailureBytes bytes "\"雪a\"" []
        (MatchRelF1.publishOn RustNfaStep.Controls.graph 3 p "雪a"
          (MatchReport.injected (some "雪a")) v) = some positive ∧
      validationFailureBytes bytes "\"雪雪\"" []
        (MatchRelF1.publishOn RustNfaStep.Controls.graph 3 p "雪雪"
          ⟨.exhausted, none, none, 1, 0, 0, 0⟩ v) = some negative ∧
      positive.code = 3 ∧ negative.code = 3 ∧ positive.out = bytes ∧ negative.out = bytes ∧
      positive.err ≠ ByteArray.empty ∧ negative.err ≠ ByteArray.empty := by
  have cases := MatchRelF1.injected_mismatches p v
  obtain ⟨positive, writtenPositive, codePositive, outPositive, errPositive, _⟩ :=
    validation_failure_process cases.1 bytes "\"雪a\"" []
  obtain ⟨negative, writtenNegative, codeNegative, outNegative, errNegative, _⟩ :=
    validation_failure_process cases.2 bytes "\"雪雪\"" []
  exact ⟨positive, negative, writtenPositive, writtenNegative, codePositive, codeNegative,
    outPositive, outNegative, errPositive, errNegative⟩

end RegexRel.MatchRelF3
