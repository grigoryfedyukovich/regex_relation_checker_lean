import RegexRel.OneReader.RelationOutcomeCallerLink
import RegexRel.OneReader.RelationOutcomeCallerDrop
import RegexRel.OneReader.RelationValidatorCallerLinked

/-! Glue the checked report constructor to the actual validator suffix.
The report and validator call names are disjoint, so installing the validator
does not change the earlier report edge. -/
namespace RegexRel.OneReader.RelationOutcomeCaller
open RelationOutcome
open MatchRelA4BaseReport (Runtime Value)
open MatchSizeBuilderCalls
open ReportDropJournal (Journal)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def combined (base : World) (img : Array String) (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) : World :=
  RelationValidatorCaller.install (install base img r enc) img elapsed bf ef

theorem binary_advance_combined (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (elapsed bf ef : Nat) (s : Store) :
    advance (combined base img r enc elapsed bf ef) RelationValidatorCaller.binaryCode[47] s =
      advance (install base img r enc) RelationValidatorCaller.binaryCode[47] s := by
  simp [advance,RelationValidatorCaller.binaryCode,combined,RelationValidatorCaller.install,assignAll,Rhs.eval,Arg.eval,
    load,store,locate,walk,sub,put,End.next]

theorem empty_advance_combined (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (elapsed bf ef : Nat) (s : Store) :
    advance (combined base img r enc elapsed bf ef) RelationValidatorCaller.emptyCode[24] s =
      advance (install base img r enc) RelationValidatorCaller.emptyCode[24] s := by
  simp [advance,RelationValidatorCaller.emptyCode,combined,RelationValidatorCaller.install,assignAll,Rhs.eval,Arg.eval,
    load,store,locate,walk,sub,put,End.next]

theorem binary_extend {base img r enc elapsed bf ef s out t fuel}
    (gate : RelationValidatorCaller.binaryTailCheck img = true)
    (edge : advance (install base img r enc) RelationValidatorCaller.binaryCode[47] s =
      some (48,binaryAfter s out))
    (suffix : ∀ k, RelationValidatorCaller.runBinary img (install base img r enc) elapsed bf ef
      (fuel+k) (binaryAfter s out) = some t) :
    ∀ k, run (combined base img r enc elapsed bf ef) RelationValidatorCaller.binaryCode (fuel+1+k) 47 s = some t := by
  intro k
  have code : compile RelationValidatorCaller.binaryCapture.text = some RelationValidatorCaller.binaryCode := RelationValidatorCaller.binaryBody.compiled (Bool.and_eq_true_iff.mp gate).1
  have adv : advance (combined base img r enc elapsed bf ef) RelationValidatorCaller.binaryCode[47] s =
      some (48,binaryAfter s out) := by rw [binary_advance_combined,edge]
  rw [show fuel+1+k = (fuel+k)+1 by omega,run_advance (by rfl) adv]
  have done := suffix k
  simpa [RelationValidatorCaller.runBinary,gate,guard,code,combined] using done

theorem empty_extend {base img r enc elapsed bf ef s out t fuel}
    (gate : RelationValidatorCaller.emptyTailCheck img = true)
    (edge : advance (install base img r enc) RelationValidatorCaller.emptyCode[24] s =
      some (25,emptyAfter s out))
    (suffix : ∀ k, RelationValidatorCaller.runEmpty img (install base img r enc) elapsed bf ef
      (fuel+k) (emptyAfter s out) = some t) :
    ∀ k, run (combined base img r enc elapsed bf ef) RelationValidatorCaller.emptyCode (fuel+1+k) 24 s = some t := by
  intro k
  have code : compile RelationValidatorCaller.emptyCapture.text = some RelationValidatorCaller.emptyCode := RelationValidatorCaller.emptyBody.compiled (Bool.and_eq_true_iff.mp gate).1
  have adv : advance (combined base img r enc elapsed bf ef) RelationValidatorCaller.emptyCode[24] s =
      some (25,emptyAfter s out) := by rw [empty_advance_combined,edge]
  rw [show fuel+1+k = (fuel+k)+1 by omega,run_advance (by rfl) adv]
  have done := suffix k
  simpa [RelationValidatorCaller.runEmpty,gate,guard,code,combined] using done

end RegexRel.OneReader.RelationOutcomeCaller
