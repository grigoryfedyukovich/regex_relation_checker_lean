import RegexRel.OneReader.MatchValidatorPathBase

namespace RegexRel.OneReader.MatchValidatorService
open Validate (Report Verdict report times witness message validateCode validated)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

/-- The entire prefix on a definite verdict, up through the comparison at
bb8, without committing to either successor. The continuation uses only
the live report, input, exact replay, and unchanged retirement log. -/
theorem definite_prefix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (raw : Val) (subject : String) (actual claimed : Bool) (log : Val)
    (value : r.verdict = if claimed then .yes else .no)
    (one : s 1 = .ref 800 []) (two : s 2 = raw) (three : s 3 = .str subject)
    (yes : s 900 = .node "Yes" []) (held : s 800 = report r (times r.timings))
    (history : s 901 = log) (replayed : replay image raw subject = some (.bool actual))
    (P : Store → Prop)
    (resume : ∀ t, t 1 = .ref 800 [] → t 3 = .str subject → t 6 = .nat 0 →
      t 7 = .bool actual → t 8 = .bool claimed → t 800 = report r (times r.timings) →
      t 901 = log → Returns (world image elapsed) validateCode (if actual = claimed then 16 else 9) t P) :
    Returns (world image elapsed) validateCode 0 s P := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  cases claimed <;> simp at value <;> subst v <;>
    simp only [report,witness,times,Verdict.tag] at held <;>
    (validatorBlock [one,held]
     validatorBlock []
     validatorBlock []
     validatorBlock []
     validatorBlock [two,three,replayed]
     validatorBlock [one,yes,held]
     cases actual <;>
       (validatorBlock []
        apply resume
        all_goals simp [one,three,held,history,report,witness,times,Verdict.tag]))

/-- Unknown/unsupported is a genuine bypass, not an assumption that replay
or refresh happens to succeed on such routes. -/
theorem nondefinite_returns (image : Array String) (elapsed : Nat) (r : Report)
    (raw : Val) (subject : String) (notDefinite : ¬ definite r.verdict)
    (actual : Bool) (updated : Val) :
    Returns (world image elapsed) validateCode 0
      (start (report r (times r.timings)) raw subject)
      (fun t => (t 0,t 800,t 901) = expected elapsed r raw subject actual updated) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  cases v
  · exact False.elim (notDefinite (Or.inl rfl))
  · exact False.elim (notDefinite (Or.inr rfl))
  · validatorBlock [report,witness,times,Verdict.tag]
    validatorBlock []
    validatorBlock []
    validatorBlock []
    refine Returns.done rfl rfl rfl ?_
    cases actual <;> simp [expected,validated,report,witness,times,Verdict.tag,verdictEnv,e3,start]
  · validatorBlock [report,witness,times,Verdict.tag]
    validatorBlock []
    validatorBlock []
    validatorBlock []
    refine Returns.done rfl rfl rfl ?_
    cases actual <;> simp [expected,validated,report,witness,times,Verdict.tag,verdictEnv,e3,start]


end RegexRel.OneReader.MatchValidatorService
