import RegexRel.OneReader.MatchValidatorLeaf
namespace RegexRel.OneReader.MatchValidatorService
open Validate (Report Verdict report times witness message validateCode validated)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

theorem strict_mismatch_suffix (image : Array String) (elapsed : Nat)
    (s : Store) (subject : String) (actual claimed : Bool) (before log : Val)
    (three : s 3 = .str subject) (seven : s 7 = .bool actual) (eight : s 8 = .bool claimed)
    (held : s 800 = before) (history : s 901 = log) :
    Returns (strictWorld image elapsed) validateCode 9 s (fun t =>
      (t 0,t 800,t 901) = (.node "Err" [.node "Internal" [message (.str subject) claimed actual]],before,log)) := by
  strictBlock [three,seven,eight]
  strictBlock [eight]
  strictBlock [seven]
  strictBlock []
  strictBlock []
  strictBlock []
  strictBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [message,held,history]

theorem strict_refresh_suffix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (updated log : Val)
    (one : s 1 = .ref 800 []) (six : s 6 = .nat 0)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log)
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (strictWorld image elapsed) validateCode 21 s (fun t =>
      (t 0,t 800,t 901) = (.node "Ok" [.node "()" []],report r updated,log)) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only [report,times] at held
  simp only [refreshInput,times] at refreshed
  strictBlock [six]
  strictBlock []
  strictBlock [one,held,refreshed]
  strictBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [report,history]

theorem strict_agreement_suffix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (updated log : Val)
    (one : s 1 = .ref 800 []) (six : s 6 = .nat 0)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log)
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (strictWorld image elapsed) validateCode 16 s (fun t =>
      (t 0,t 800,t 901) = (.node "Ok" [.node "()" []],report (relabelReport r) updated,retireWitness r log)) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  rcases w with _ | ⟨w0,w1,w2⟩
  · simp only [report,witness,times] at held
    strictBlock [one,held]
    strictBlock []
    apply strict_refresh_suffix image elapsed _ _ updated log
    · simp [one]
    · simp [six]
    · simpa [report,witness,times,relabelReport] using held
    · exact history
    · exact refreshed
  · simp only [report,witness,times] at held
    strictBlock [one,held]
    strictBlock []
    strictBlock []
    strictBlock [held]
    strictBlock [held]
    apply strict_refresh_suffix image elapsed _ _ updated (.node "retired" [w1])
    · simp [one]
    · simp [six]
    · simp [report,witness,times,relabelReport]
    · rfl
    · exact refreshed


end RegexRel.OneReader.MatchValidatorService
