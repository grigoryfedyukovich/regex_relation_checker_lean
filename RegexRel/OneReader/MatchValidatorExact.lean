import RegexRel.OneReader.MatchValidatorPaths
import RegexRel.OneReader.MatchValidatorInvokeCore

namespace RegexRel.OneReader.MatchValidatorService

open Validate (Report report times)

theorem invoke_nondefinite {image : Array String} (gate : check image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (nondefinite : ¬ definite r.verdict) (actual : Bool) (updated : Val) :
    ∃ fuel, ∀ k, invoke image elapsed (report r (times r.timings)) raw subject (fuel+k) =
      some (expected elapsed r raw subject actual updated) :=
  invoke_of_returns gate _ _ _ _ _ (nondefinite_returns image elapsed r raw subject nondefinite actual updated)

theorem invoke_mismatch {image : Array String} (gate : check image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (actual : Bool) (updated : Val) (isDefinite : definite r.verdict)
    (mismatch : ¬ agrees r.verdict actual)
    (replayed : replay image raw subject = some (.bool actual)) :
    ∃ fuel, ∀ k, invoke image elapsed (report r (times r.timings)) raw subject (fuel+k) =
      some (expected elapsed r raw subject actual updated) :=
  invoke_of_returns gate _ _ _ _ _ (mismatch_returns image elapsed r raw subject actual updated isDefinite mismatch replayed)

theorem invoke_agreement {image : Array String} (gate : check image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (actual : Bool) (updated : Val) (agreed : agrees r.verdict actual)
    (replayed : replay image raw subject = some (.bool actual))
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    ∃ fuel, ∀ k, invoke image elapsed (report r (times r.timings)) raw subject (fuel+k) =
      some (expected elapsed r raw subject actual updated) :=
  invoke_of_returns gate _ _ _ _ _ (agreement_returns image elapsed r raw subject actual updated agreed replayed refreshed)

end RegexRel.OneReader.MatchValidatorService
