import RegexRel.OneReader.RelationValidatorWorld

namespace RegexRel.OneReader.RelationValidator
open Validate (Report report times witness)
open MatchValidatorService (refreshInput setSame setOther)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

/-- The binary mismatch branch formats exactly the pinned operand-order
error; it has not touched the live report or its retirement journal. -/
theorem binary_mismatch_suffix (image : Array String) (elapsed : Nat)
    (s : Store) (r : Report) (text : String) (old length log : Val) (a b : Bool)
    (witnessHeld : r.witness = some (.str text,old,length))
    (five : s 5 = .ref 800 [5,0]) (ten : s 10 = .bool a) (thirteen : s 13 = .bool b)
    (held : s 800 = report r (times r.timings)) (history : s 901 = log) :
    Returns (world image elapsed) binaryCode 10 s (fun t =>
      returnTriple t = (binaryError text a b,report r (times r.timings),log)) := by
  obtain ⟨ver,w,⟨a0,b0,c0,d0⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at witnessHeld
  subst w
  simp only [report,witness,times] at held
  relBlock [five,held,ten,thirteen]
  relBlock [ten]
  relBlock [thirteen]
  relBlock []
  relBlock []
  relBlock []
  relBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [returnTriple,binaryError,report,witness,times,held,history]

/-- Successful classification writes precisely its new label, retires the
old relation, records verification time, refreshes total, and returns Ok. -/
theorem binary_accept_suffix (image : Array String) (elapsed : Nat)
    (s : Store) (r : Report) (text tag : String) (old length updated : Val)
    (witnessHeld : r.witness = some (.str text,old,length))
    (one : s 1 = .ref 800 []) (five : s 5 = .ref 800 [5,0])
    (nine : s 9 = .nat 0) (sixteen : s 16 = .node "Some" [.str tag])
    (held : s 800 = report r (times r.timings))
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (world image elapsed) binaryCode 17 s (fun t =>
      returnTriple t = (okValue,report (relabel r tag) updated,.node "retired" [old])) := by
  obtain ⟨ver,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at witnessHeld
  subst w
  simp only [report,witness,times] at held
  simp only [refreshInput,times] at refreshed
  relBlock [sixteen]
  relBlock [five,held]
  relBlock [five,held,nine]
  relBlock []
  relBlock [one,held,refreshed]
  relBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [returnTriple,okValue,report,witness,times,relabel]

/-- The unary refusal formats the pinned one-operand error without
mutating the report. -/
theorem empty_mismatch_suffix (image : Array String) (elapsed : Nat)
    (s : Store) (r : Report) (text : String) (old length log : Val)
    (witnessHeld : r.witness = some (.str text,old,length))
    (three : s 3 = .ref 800 [5,0])
    (held : s 800 = report r (times r.timings)) (history : s 901 = log) :
    Returns (world image elapsed) emptyCode 8 s (fun t =>
      returnTriple t = (emptyError text,report r (times r.timings),log)) := by
  obtain ⟨ver,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at witnessHeld
  subst w
  simp only [report,witness,times] at held
  relBlock [three,held]
  relBlock []
  relBlock []
  relBlock []
  relBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [returnTriple,emptyError,report,witness,times,held,history]

theorem empty_accept_suffix (image : Array String) (elapsed : Nat)
    (s : Store) (r : Report) (text : String) (old length updated : Val)
    (witnessHeld : r.witness = some (.str text,old,length))
    (one : s 1 = .ref 800 []) (three : s 3 = .ref 800 [5,0])
    (seven : s 7 = .nat 0) (held : s 800 = report r (times r.timings))
    (refreshed : BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (world image elapsed) emptyCode 7 s (fun t =>
      returnTriple t = (okValue,report (relabel r "in_language") updated,.node "retired" [old])) := by
  obtain ⟨ver,w,⟨a,b,c,d⟩,di,⟨p,q,x,y,z,u,k⟩,⟨t0,t1,t2,t3,t4,t5,t6⟩,se⟩ := r
  simp only at witnessHeld
  subst w
  simp only [report,witness,times] at held
  simp only [refreshInput,times] at refreshed
  relBlock []
  relBlock [three,held]
  relBlock [three,held,seven]
  relBlock []
  relBlock [one,held,refreshed]
  relBlock []
  refine Returns.done rfl rfl rfl ?_
  simp [returnTriple,okValue,report,witness,times,relabel]

end RegexRel.OneReader.RelationValidator
