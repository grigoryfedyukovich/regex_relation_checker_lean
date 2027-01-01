import RegexRel.OneReader.MatchValidatorPathBase
import RegexRel.OneReader.MatchValidatorService

namespace RegexRel.OneReader.MatchValidatorService

open Validate (Report report times)

theorem invoke_of_returns {image : Array String} (gate : check image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (subject : String) (value : Val × Val × Val)
    (ran : Returns (world image elapsed) Validate.validateCode 0
      (start (report r (times r.timings)) raw subject) (fun t => (t 0,t 800,t 901) = value)) :
    ∃ fuel, ∀ k, invoke image elapsed (report r (times r.timings)) raw subject (fuel+k) = some value := by
  obtain ⟨fuel,t,post,runs⟩ := ran
  have lowered := (checked gate).2
  refine ⟨fuel,fun k => ?_⟩
  unfold invoke
  simp [guard,gate,lowered,runs k,post]

end RegexRel.OneReader.MatchValidatorService
