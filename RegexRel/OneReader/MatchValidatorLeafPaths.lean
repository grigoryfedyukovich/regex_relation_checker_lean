import RegexRel.OneReader.MatchValidatorLeafPathPrefix
import RegexRel.OneReader.MatchValidatorLeafPathSuffix
namespace RegexRel.OneReader.MatchValidatorService
open Validate (Report Verdict report times witness message validateCode validated)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

theorem strict_mismatch_returns (image : Array String) (elapsed : Nat) (r : Report)
    (raw : Val) (subject : String) (actual : Bool) (updated : Val)
    (verdictGate : ReportVerdictLeaf.gate image = true)
    (isDefinite : definite r.verdict) (mismatch : ¬ agrees r.verdict actual)
    (replayed : replay image raw subject = some (.bool actual)) :
    Returns (strictWorld image elapsed) validateCode 0
      (start (report r (times r.timings)) raw subject)
      (fun t => (t 0,t 800,t 901) = expected elapsed r raw subject actual updated) := by
  have value : r.verdict = if !actual then .yes else .no := by
    cases actual
    case false =>
      rcases isDefinite with h | h
      · exact h
      · exact False.elim (mismatch (Or.inr ⟨h,rfl⟩))
    case true =>
      rcases isDefinite with h | h
      · exact False.elim (mismatch (Or.inl ⟨h,rfl⟩))
      · exact h
  apply strict_definite_prefix image elapsed r _ raw subject actual (!actual) .released verdictGate value rfl rfl rfl rfl rfl rfl replayed
  intro t one three six seven eight held history
  have pc : (if actual = !actual then 16 else 9) = 9 := by cases actual <;> rfl
  rw [pc]
  apply post (strict_mismatch_suffix image elapsed t subject actual (!actual) _ _ three seven eight held history)
  intro final exactOutput
  rw [exactOutput]
  unfold expected validated
  rw [value]
  cases actual <;> rfl

theorem strict_agreement_returns (image : Array String) (elapsed : Nat) (r : Report)
    (raw : Val) (subject : String) (actual : Bool) (updated : Val)
    (verdictGate : ReportVerdictLeaf.gate image = true)
    (agreed : agrees r.verdict actual)
    (replayed : replay image raw subject = some (.bool actual))
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (strictWorld image elapsed) validateCode 0
      (start (report r (times r.timings)) raw subject)
      (fun t => (t 0,t 800,t 901) = expected elapsed r raw subject actual updated) := by
  have value : r.verdict = if actual then .yes else .no := by
    rcases agreed with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> exact h
  apply strict_definite_prefix image elapsed r _ raw subject actual actual .released verdictGate value rfl rfl rfl rfl rfl rfl replayed
  intro t one three six seven eight held history
  simp only [ite_eq_left rfl]
  apply post (strict_agreement_suffix image elapsed r t updated .released one six held history refreshed)
  intro final exactOutput
  rw [exactOutput]
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  cases actual <;> simp at value <;> subst v <;> rcases w with _ | ⟨w0,w1,w2⟩ <;> rfl


end RegexRel.OneReader.MatchValidatorService
