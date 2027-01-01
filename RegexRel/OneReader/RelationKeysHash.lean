import RegexRel.OneReader.RelationKeys

namespace RegexRel.OneReader.RelationKeys
open ReportHelpers (CheckedBody)
open TimedWorker (vec getVec)
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
theorem hash_product {img : Array String} (gate : Id.productHash.body.check img = true)
    (a b : List Nat) (old : List Val) :
    Id.productHash.hashInputs img (frame (product a b) .released old) =
      some (.node "HashInput" (old ++ [vec a,vec b])) := by
  have compiled : compile Id.productHash.capture.text = some Id.productHash.code := Id.productHash.body.compiled gate
  simp [Id.hashInputs,gate,compiled,Id.code,hashField,fieldRef,arg,guard,
    run,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,world,frame,product,Store.set,List.append_assoc]

theorem hash_subset {img : Array String} (gate : Id.singleHash.body.check img = true)
    (a : List Nat) (old : List Val) :
    Id.singleHash.hashInputs img (frame (subset a) .released old) =
      some (.node "HashInput" (old ++ [vec a])) := by
  have compiled : compile Id.singleHash.capture.text = some Id.singleHash.code := Id.singleHash.body.compiled gate
  simp [Id.hashInputs,gate,compiled,Id.code,hashField,fieldRef,arg,guard,
    run,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,world,frame,subset,Store.set]


end RegexRel.OneReader.RelationKeys
