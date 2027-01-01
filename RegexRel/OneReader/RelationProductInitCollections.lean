import RegexRel.OneReader.RelationProductInitBase

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem productInitSet7 {img k l r svc s} :
    advance (proofWorld img (.product k l r) svc) productCode[7] s = some (8,s.set 17 (visited (.product k l r) [])) := by
  have call : (proofWorld img (.product k l r) svc).call "HashSet::<analysis::ProductKey>::new" [] s = some (visited (.product k l r) [],s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_new_visited img (.product k l r) svc s
  simp [advance,productCode,assignAll,End.next,store,locate,walk,put,call]

def productInitInserted (k : ProductQuery) (l r : Nfa) (s : Store) (left right : List Nat) : Store :=
  (((s.set 19 (.ref 17 [])).set 17 (visited (.product k l r) [(left,right)])).set 18 (.bool true))

theorem productInitInsert8 {img k l r svc s left right} (gate : RelationKeys.gate img (.product k l r) = true)
    (h : s 17 = visited (.product k l r) []) (key : s 8 = RelationKeys.product left right) :
    advance (proofWorld img (.product k l r) svc) productCode[8] s = some (9,productInitInserted k l r s left right) := by
  let t := s.set 19 (.ref 17 [])
  have read : deref t (.ref 17 []) = some (visited (.product k l r) []) := by simp [t,deref,sub,Store.set,h]
  have inserted := insertKey_exact gate (left,right) [] read
  have called : (proofWorld img (.product k l r) svc).call "HashSet::<analysis::ProductKey>::insert"
      [.ref 17 [],RelationKeys.product left right] t = some (.bool true,t.set 17 (visited (.product k l r) [(left,right)])) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change insertKey img (.product k l r) t (.ref 17 []) (RelationKeys.encode (.product k l r) (left,right)) = _
    rw [inserted]
    simp [writeRef,put]
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[8].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 19 = .ref 17 [] := by simp [t,Store.set]
  have kv : t 8 = RelationKeys.product left right := by simp [t,Store.set,key]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,kv,called,productInitInserted,t,key]

def productInitQueue (s : Store) : Store := (s.set 21 (.node "[]" [.nat 0])).set 20 (queue [0])

theorem productInitQueue9 {img k l r svc s} :
    advance (proofWorld img (.product k l r) svc) productCode[9] s = some (10,productInitQueue s) := by
  let t := s.set 21 (.node "[]" [.nat 0])
  have called : (proofWorld img (.product k l r) svc).call "<VecDeque<usize> as From<[usize; 1]>>::from"
      [.node "[]" [.nat 0]] t = some (queue [0],t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_from]
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[9].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 21 = .node "[]" [.nat 0] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,productInitQueue,t]

theorem productInitCounter10 {img k l r svc s} :
    advance (proofWorld img (.product k l r) svc) productCode[10] s = some (11,s.set 22 (.nat 0)) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,End.next]

end RegexRel.OneReader.RelationSearch
