import RegexRel.OneReader.MatchValidatorLeafPaths
namespace RegexRel.OneReader.MatchValidatorService

open Validate (Report report times)

theorem invokeStrict_of_returns {image : Array String} (gate : strictCheck image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String) (value : Val × Val × Val)
    (ran : Returns (strictWorld image elapsed) Validate.validateCode 0
      (start (report r (times r.timings)) raw subject) (fun t => (t 0,t 800,t 901) = value)) :
    ∃ fuel, ∀ k, invokeStrict image elapsed (report r (times r.timings)) raw subject (fuel+k) = some value := by
  obtain ⟨fuel,t,post,runs⟩ := ran
  have lowered := (checked (strictCheck_parts gate).1).2
  have initial := strictStart_exact (strictCheck_parts gate).2.2 (report r (times r.timings)) raw subject
  refine ⟨fuel,fun k => ?_⟩
  unfold invokeStrict
  simp [guard,gate,lowered,initial,runs k,post]

theorem invokeStrict_denied {image elapsed report raw subject fuel} (gate : strictCheck image = false) :
    invokeStrict image elapsed report raw subject fuel = none := by simp [invokeStrict,guard,gate]

theorem invokeStrict_nondefinite {image : Array String} (gate : strictCheck image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (nondefinite : ¬ definite r.verdict) (actual : Bool) (updated : Val) :
    ∃ fuel, ∀ k, invokeStrict image elapsed (report r (times r.timings)) raw subject (fuel+k) =
      some (expected elapsed r raw subject actual updated) :=
  invokeStrict_of_returns gate _ _ _ _ _ (strict_nondefinite_returns image elapsed r raw subject nondefinite actual updated)

theorem invokeStrict_mismatch {image : Array String} (gate : strictCheck image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (actual : Bool) (updated : Val) (isDefinite : definite r.verdict)
    (mismatch : ¬ agrees r.verdict actual)
    (replayed : replay image raw subject = some (.bool actual)) :
    ∃ fuel, ∀ k, invokeStrict image elapsed (report r (times r.timings)) raw subject (fuel+k) =
      some (expected elapsed r raw subject actual updated) :=
  invokeStrict_of_returns gate _ _ _ _ _ (strict_mismatch_returns image elapsed r raw subject actual updated (strictCheck_parts gate).2.1 isDefinite mismatch replayed)

theorem invokeStrict_agreement {image : Array String} (gate : strictCheck image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String)
    (actual : Bool) (updated : Val) (agreed : agrees r.verdict actual)
    (replayed : replay image raw subject = some (.bool actual))
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    ∃ fuel, ∀ k, invokeStrict image elapsed (report r (times r.timings)) raw subject (fuel+k) =
      some (expected elapsed r raw subject actual updated) :=
  invokeStrict_of_returns gate _ _ _ _ _ (strict_agreement_returns image elapsed r raw subject actual updated (strictCheck_parts gate).2.1 agreed replayed refreshed)

end RegexRel.OneReader.MatchValidatorService
