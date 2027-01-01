import RegexRel.OneReader.RelationSingleInitBase

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem initSet6 {img g svc s} :
    advance (proofWorld img (.single g) svc) singleCode[6] s = some (7,s.set 14 (visited (.single g) [])) := by
  have call : (proofWorld img (.single g) svc).call "HashSet::<SubsetKey>::new" [] s = some (visited (.single g) [],s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_new_visited img (.single g) svc s
  simp [advance,singleCode,assignAll,End.next,store,locate,walk,put,call]

def initInserted (g : Nfa) (s : Store) (key : List Nat) : Store :=
  (((s.set 16 (.ref 14 [])).set 14 (visited (.single g) [key])).set 15 (.bool true))

theorem initInsert7 {img g svc s key} (gate : RelationKeys.gate img (.single g) = true)
    (h : s 14 = visited (.single g) []) (k : s 6 = RelationKeys.subset key) :
    advance (proofWorld img (.single g) svc) singleCode[7] s = some (8,initInserted g s key) := by
  let t := s.set 16 (.ref 14 [])
  have read : deref t (.ref 14 []) = some (visited (.single g) []) := by simp [t,deref,sub,Store.set,h]
  have inserted := insertKey_exact gate key [] read
  have called : (proofWorld img (.single g) svc).call "HashSet::<SubsetKey>::insert"
      [.ref 14 [],RelationKeys.subset key] t = some (.bool true,t.set 14 (visited (.single g) [key])) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change insertKey img (.single g) t (.ref 14 []) (RelationKeys.encode (.single g) key) = _
    rw [inserted]
    simp [writeRef,put]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[7].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 16 = .ref 14 [] := by simp [t,Store.set]
  have kv : t 6 = RelationKeys.subset key := by simp [t,Store.set,k]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,kv,called,initInserted,t,k]

def initQueue (s : Store) : Store := (s.set 18 (.node "[]" [.nat 0])).set 17 (queue [0])

theorem initQueue8 {img g svc s} :
    advance (proofWorld img (.single g) svc) singleCode[8] s = some (9,initQueue s) := by
  let t := s.set 18 (.node "[]" [.nat 0])
  have called : (proofWorld img (.single g) svc).call "<VecDeque<usize> as From<[usize; 1]>>::from"
      [.node "[]" [.nat 0]] t = some (queue [0],t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_from]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[8].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 18 = .node "[]" [.nat 0] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,initQueue,t]

theorem initCounter9 {img g svc s} :
    advance (proofWorld img (.single g) svc) singleCode[9] s = some (10,s.set 19 (.nat 0)) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,End.next]

end RegexRel.OneReader.RelationSearch
