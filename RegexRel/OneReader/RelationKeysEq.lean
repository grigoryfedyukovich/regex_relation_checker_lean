import RegexRel.OneReader.RelationKeys
import RegexRel.OneReader.MatchPathRun

namespace RegexRel.OneReader.RelationKeys
open ReportHelpers (CheckedBody)
open TimedWorker (vec getVec)
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
open MatchSizeBuilderCalls (run_advance)

def comparedLeft (a b c d : List Nat) : Store :=
  (((frame (product a b) (product c d)).set 4 (.ref 20 [0])).set 5 (.ref 21 [0])).set
    3 (.bool (decide (a=c)))
def comparedRight (a b c d : List Nat) : Store :=
  (((comparedLeft a b c d).set 6 (.ref 20 [1])).set 7 (.ref 21 [1])).set
    0 (.bool (decide (b=d)))

theorem left_step (a b c d : List Nat) :
    advance world Id.productEq.code[0] (frame (product a b) (product c d)) =
      some (1,comparedLeft a b c d) := by
  simp [advance,Id.code,compareField,fieldRef,arg,assignAll,Rhs.eval,Arg.eval,load,store,locate,
    walk,sub,put,End.next,world,frame,product,Store.set,comparedLeft]

theorem branch_step (a b c d : List Nat) :
    advance world Id.productEq.code[1] (comparedLeft a b c d) =
      some (if a=c then 2 else 3,comparedLeft a b c d) := by
  by_cases h : a=c <;>
    simp [advance,Id.code,arg,assignAll,Arg.eval,load,locate,sub,End.next,comparedLeft,Store.set,truth,h]

theorem right_step (a b c d : List Nat) :
    advance world Id.productEq.code[2] (comparedLeft a b c d) =
      some (4,comparedRight a b c d) := by
  simp [advance,Id.code,compareField,fieldRef,arg,assignAll,Rhs.eval,Arg.eval,load,store,locate,
    walk,sub,put,End.next,world,frame,product,Store.set,comparedLeft,comparedRight]

theorem false_step (a b c d : List Nat) :
    advance world Id.productEq.code[3] (comparedLeft a b c d) =
      some (4,(comparedLeft a b c d).set 0 (.bool false)) := rfl

theorem eq_product {img : Array String} (gate : Id.productEq.body.check img = true) (a b c d : List Nat) :
    Id.productEq.invoke img (frame (product a b) (product c d)) = some (.bool (decide ((a,b)=(c,d)))) := by
  rw [Id.invoke,CheckedBody.invoke_eq gate]
  change (run world Id.productEq.code 5 0 (frame (product a b) (product c d))).map (· 0) = _
  rw [run_advance (by rfl) (left_step a b c d) 4]
  by_cases h : a=c
  · have branch : advance world Id.productEq.code[1] (comparedLeft a b c d) = some (2,comparedLeft a b c d) := by
      simpa [h] using branch_step a b c d
    rw [run_advance (by rfl) branch 3,run_advance (by rfl) (right_step a b c d) 2]
    change some ((comparedRight a b c d) 0) = _
    simp [comparedRight,Store.set,h]
  · have branch : advance world Id.productEq.code[1] (comparedLeft a b c d) = some (3,comparedLeft a b c d) := by
      simpa [h] using branch_step a b c d
    rw [run_advance (by rfl) branch 3,run_advance (by rfl) (false_step a b c d) 2]
    change some (((comparedLeft a b c d).set 0 (.bool false)) 0) = _
    simp [Store.set,h]

theorem eq_subset {img : Array String} (gate : Id.singleEq.body.check img = true) (a b : List Nat) :
    Id.singleEq.invoke img (frame (subset a) (subset b)) = some (.bool (decide (a=b))) := by
  rw [Id.invoke,CheckedBody.invoke_eq gate]
  simp [ReportHelpers.observe,Id.body,Id.code,compareField,fieldRef,arg,
    run,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,world,frame,subset,Store.set]


end RegexRel.OneReader.RelationKeys
