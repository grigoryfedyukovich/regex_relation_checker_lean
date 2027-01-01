import RegexRel.OneReader.RelationValidatorWorld

namespace RegexRel.OneReader.RelationValidator
open Validate (Report report times witness)
open RustSearchMachine (ProductQuery)
open MatchValidatorService (replay setSame setOther)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

theorem binary_bypass_returns (image : Array String) (elapsed : Nat)
    (r : Report) (rawLeft rawRight : Val) (q : ProductQuery) (missing : r.witness = none) :
    Returns (world image elapsed) binaryCode 0
      (binaryStart (report r (times r.timings)) rawLeft rawRight q)
      (fun t => returnTriple t = (okValue,report r (times r.timings),.released)) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q0,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at missing
  subst w
  relBlock [report,witness,times]
  relBlock []
  relBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [returnTriple,okValue,binaryStart,report,witness,times]

theorem empty_bypass_returns (image : Array String) (elapsed : Nat)
    (r : Report) (raw : Val) (missing : r.witness = none) :
    Returns (world image elapsed) emptyCode 0
      (emptyStart (report r (times r.timings)) raw)
      (fun t => returnTriple t = (okValue,report r (times r.timings),.released)) := by
  obtain ⟨v,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at missing
  subst w
  relBlock [report,witness,times]
  relBlock []
  relBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [returnTriple,okValue,emptyStart,report,witness,times]

/-- The binary validator reads the original witness from report slot 800,
replays the first actual graph and then the second actual graph, and uses
the pinned classifier. No side may substitute its own witness text. -/
theorem binary_present_prefix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (rawLeft rawRight : Val) (q : ProductQuery) (text : String)
    (old length log : Val) (a b : Bool) (tag : Option String)
    (present : r.witness = some (.str text,old,length))
    (one : s 1 = .ref 800 []) (two : s 2 = queryValue q)
    (three : s 3 = rawLeft) (four : s 4 = rawRight)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log)
    (leftReplay : replay image rawLeft text = some (.bool a))
    (rightReplay : replay image rawRight text = some (.bool b))
    (classified : RelationClassifier.invoke image q a b = some (RelationClassifier.optValue tag))
    (P : Store → Prop)
    (resume : ∀ t, t 1 = .ref 800 [] → t 5 = .ref 800 [5,0] →
      t 9 = .nat 0 → t 10 = .bool a → t 13 = .bool b →
      t 16 = RelationClassifier.optValue tag → t 800 = report r (times r.timings) →
      t 901 = log → Returns (world image elapsed) binaryCode (if tag.isSome then 17 else 10) t P) :
    Returns (world image elapsed) binaryCode 0 s P := by
  obtain ⟨v,w,⟨a0,b0,c,d⟩,di,⟨p,q0,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at present
  subst w
  simp only [report,witness,times] at held
  relBlock [one,held]
  relBlock []
  relBlock []
  relBlock [held]
  relBlock [three,leftReplay]
  relBlock [held]
  relBlock [four,rightReplay]
  relBlock [two,classified]
  cases tag <;>
    (relBlock [RelationClassifier.optValue]
     apply resume
     all_goals simp [one,held,history,report,witness,times,RelationClassifier.optValue])

/-- The unary validator replays the actual old report's witness, not a
newly supplied string, and branches on that interpreter result. -/
theorem empty_present_prefix (image : Array String) (elapsed : Nat) (r : Report)
    (s : Store) (raw : Val) (text : String) (old length log : Val) (a : Bool)
    (present : r.witness = some (.str text,old,length))
    (one : s 1 = .ref 800 []) (two : s 2 = raw)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log)
    (replayed : replay image raw text = some (.bool a))
    (P : Store → Prop)
    (resume : ∀ t, t 1 = .ref 800 [] → t 3 = .ref 800 [5,0] →
      t 7 = .nat 0 → t 8 = .bool a → t 800 = report r (times r.timings) →
      t 901 = log → Returns (world image elapsed) emptyCode (if a then 7 else 8) t P) :
    Returns (world image elapsed) emptyCode 0 s P := by
  obtain ⟨v,w,⟨a0,b0,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at present
  subst w
  simp only [report,witness,times] at held
  relBlock [one,held]
  relBlock []
  relBlock []
  relBlock [held]
  relBlock [two,replayed]
  cases a <;>
    (relBlock []
     apply resume
     all_goals simp [one,held,history,report,witness,times])

end RegexRel.OneReader.RelationValidator
