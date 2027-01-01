import RegexRel.OneReader.RelationKeys

namespace RegexRel.OneReader.RelationKeys
open ReportHelpers (CheckedBody)
open TimedWorker (vec getVec)
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
theorem clone_product {img : Array String} (gate : Id.productClone.body.check img = true) (a b : List Nat) :
    Id.productClone.invoke img (frame (product a b) .released) = some (product a b) := by
  rw [Id.invoke,CheckedBody.invoke_eq gate]
  simp [ReportHelpers.observe,Id.body,Id.code,cloneField,construct,fieldRef,arg,
    run,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,world,frame,product,Store.set]

theorem clone_subset {img : Array String} (gate : Id.singleClone.body.check img = true) (a : List Nat) :
    Id.singleClone.invoke img (frame (subset a) .released) = some (subset a) := by
  rw [Id.invoke,CheckedBody.invoke_eq gate]
  simp [ReportHelpers.observe,Id.body,Id.code,cloneField,construct,fieldRef,arg,
    run,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,world,frame,subset,Store.set]


end RegexRel.OneReader.RelationKeys
