import RegexRel.OneReader.MatchValidatorPathBase

namespace RegexRel.OneReader.MatchValidatorService
open Validate (Report Verdict report times witness message validateCode validated)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

theorem mismatch_suffix (image : Array String) (elapsed : Nat)
    (s : Store) (subject : String) (actual claimed : Bool) (before log : Val)
    (three : s 3 = .str subject) (seven : s 7 = .bool actual) (eight : s 8 = .bool claimed)
    (held : s 800 = before) (history : s 901 = log) :
    Returns (world image elapsed) validateCode 9 s (fun t =>
      (t 0,t 800,t 901) = (.node "Err" [.node "Internal" [message (.str subject) claimed actual]],before,log)) := by
  validatorBlock [three,seven,eight]
  validatorBlock [eight]
  validatorBlock [seven]
  validatorBlock []
  validatorBlock []
  validatorBlock []
  validatorBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [message,held,history]

theorem refresh_suffix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (updated log : Val)
    (one : s 1 = .ref 800 []) (six : s 6 = .nat 0)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log)
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (world image elapsed) validateCode 21 s (fun t =>
      (t 0,t 800,t 901) = (.node "Ok" [.node "()" []],report r updated,log)) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only [report,times] at held
  simp only [refreshInput,times] at refreshed
  validatorBlock [six]
  validatorBlock []
  validatorBlock [one,held,refreshed]
  validatorBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [report,history]

theorem agreement_suffix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (updated log : Val)
    (one : s 1 = .ref 800 []) (six : s 6 = .nat 0)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log)
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (world image elapsed) validateCode 16 s (fun t =>
      (t 0,t 800,t 901) = (.node "Ok" [.node "()" []],report (relabelReport r) updated,retireWitness r log)) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  rcases w with _ | ⟨w0,w1,w2⟩
  · simp only [report,witness,times] at held
    validatorBlock [one,held]
    validatorBlock []
    apply refresh_suffix image elapsed _ _ updated log
    · simp [one]
    · simp [six]
    · simpa [report,witness,times,relabelReport] using held
    · exact history
    · exact refreshed
  · simp only [report,witness,times] at held
    validatorBlock [one,held]
    validatorBlock []
    validatorBlock []
    validatorBlock [held]
    validatorBlock [held]
    apply refresh_suffix image elapsed _ _ updated (.node "retired" [w1])
    · simp [one]
    · simp [six]
    · simp [report,witness,times,relabelReport]
    · rfl
    · exact refreshed


end RegexRel.OneReader.MatchValidatorService
