import RegexRel.OneReader.MatchValidatorPathBase
import RegexRel.OneReader.MatchValidatorRecordBase

namespace RegexRel.OneReader.MatchValidatorService
open BaseReport (OpaqueValue)
open MatchRelA4BaseReport (Runtime)

theorem refreshRecord_exact {image : Array String}
    (gate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true)
    (runtime : Runtime) (enc : OpaqueValue) (x : MatchReport.Record) (elapsed : Nat)
    (room : (MatchReport.commitCheck x elapsed).total < 2^128) :
    BaseReport.refreshValue image (refreshInput (packRecord runtime enc x) elapsed) =
      some (refreshedRecordTiming x elapsed) :=
  refreshRecord_body_exact gate typed x elapsed room

theorem agreement_expected (runtime : Runtime) (enc : OpaqueValue) (x : MatchReport.Record)
    (raw : Val) (subject : String) (elapsed : Nat) (actual : Bool)
    (agreed : agrees (packRecord runtime enc x).verdict actual) :
    expected elapsed (packRecord runtime enc x) raw subject actual (refreshedRecordTiming x elapsed) =
      (.node "Ok" [.node "()" []],
        BaseReport.encodeRecord runtime enc .«match» none (MatchReport.commitCheck x elapsed),retireRecord x) := by
  rcases x with ⟨status,w,id,detail,input,cfg,counters,phases,total⟩
  cases status <;> cases actual <;> simp [packRecord,verdictOf,agrees] at agreed
  all_goals cases w <;> rfl

theorem nondefinite_expected (runtime : Runtime) (enc : OpaqueValue) (x : MatchReport.Record)
    (raw : Val) (subject : String) (elapsed : Nat) (actual : Bool) (updated : Val)
    (skip : ¬ definite (packRecord runtime enc x).verdict) :
    expected elapsed (packRecord runtime enc x) raw subject actual updated =
      (.node "Ok" [.node "()" []],BaseReport.encodeRecord runtime enc .«match» none x,.released) := by
  rcases x with ⟨status,w,id,detail,input,cfg,counters,phases,total⟩
  cases status <;> simp [packRecord,verdictOf,definite] at skip
  all_goals cases actual <;> cases w <;> rfl

end RegexRel.OneReader.MatchValidatorService
