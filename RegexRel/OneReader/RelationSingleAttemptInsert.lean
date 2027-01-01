import RegexRel.OneReader.RelationSingleAttemptBase

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt keyEq)
open RelationSearchCapture (singleCode)
open TimedWorker (vec)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def beforeClone (s : Store) (gen parent : Nat) (next : List Nat) : Store :=
  (((at52 s gen parent next).set 83 (RelationKeys.subset next)).set 90 (.ref 14 [])).set 92 (.ref 83 [])
def at53 (s : Store) (gen parent : Nat) (next : List Nat) : Store :=
  (beforeClone s gen parent next).set 91 (RelationKeys.subset next)
def seen (g : Nfa) (ks : List (Key (.single g))) (k : List Nat) : Bool :=
  ks.any (keyEq (.single g) k)
def withInserted (g : Nfa) (ks : List (Key (.single g))) (k : List Nat) : List (Key (.single g)) :=
  if seen g ks k then ks else ks ++ [k]
def at54 (g : Nfa) (s : Store) (gen parent : Nat) (next : List Nat) (ks : List (Key (.single g))) : Store :=
  let t := at53 s gen parent next
  let after := if seen g ks next then t else t.set 14 (visited (.single g) (ks++[next]))
  after.set 89 (.bool (!seen g ks next))

theorem clone52 {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (gate : (RelationKeys.cloneId (.single g)).body.check img = true) (next : List Nat) :
    advance (proofWorld img (.single g) svc) singleCode[52] (at52 s st.generated parent next) =
      some (53,at53 s st.generated parent next) := by
  let t := beforeClone s st.generated parent next
  have read : deref t (.ref 83 []) = some (RelationKeys.encode (.single g) next) := by
    simp [t,beforeClone,deref,sub,Store.set,RelationKeys.encode]
  have cloned := cloneCall_exact gate next read
  have called : (proofWorld img (.single g) svc).call "<SubsetKey as Clone>::clone" [.ref 83 []] t =
      some (RelationKeys.subset next,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (cloneCall img (.single g) t (.ref 83 [])).map _ = _
    rw [cloned]
    rfl
  have assigned : assignAll (proofWorld img (.single g) svc) (at52 s st.generated parent next)
      singleCode[52].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      t,beforeClone,at52,Store.set,RelationKeys.subset]
  rw [advance,assigned]
  have r : t 92 = .ref 83 [] := by simp [t,beforeClone,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,at53,t]

theorem insert53 {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (gate : RelationKeys.gate img (.single g) = true) (next : List Nat) :
    advance (proofWorld img (.single g) svc) singleCode[53] (at53 s st.generated parent next) =
      some (54,at54 g s st.generated parent next st.store.visited) := by
  let t := at53 s st.generated parent next
  have read : deref t (.ref 14 []) = some (visited (.single g) st.store.visited) := by
    simp [t,at53,beforeClone,at52,at51,at50,beforeIndex,at49,deref,sub,Store.set,h.keys]
  have inserted := insertKey_exact gate next st.store.visited read
  have rc : t 90 = .ref 14 [] := by simp [t,at53,beforeClone,Store.set]
  have kv : t 91 = RelationKeys.encode (.single g) next := by simp [t,at53,Store.set,RelationKeys.encode]
  have called : (proofWorld img (.single g) svc).call "HashSet::<SubsetKey>::insert"
      [.ref 14 [],RelationKeys.encode (.single g) next] t =
      if seen g st.store.visited next then some (.bool false,t)
      else some (.bool true,t.set 14 (visited (.single g) (st.store.visited++[next]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change insertKey img (.single g) t (.ref 14 []) (RelationKeys.encode (.single g) next) = _
    rw [inserted]
    simp [seen,writeRef,put]
  have baseCall : (proofWorld img (.single g) svc).call "HashSet::<SubsetKey>::insert"
      [.ref 14 [],RelationKeys.encode (.single g) next] t =
      some (.bool (!seen g st.store.visited next),
        if seen g st.store.visited next then t else t.set 14 (visited (.single g) (st.store.visited++[next]))) := by
    rw [called]
    cases seen g st.store.visited next <;> rfl
  change advance (proofWorld img (.single g) svc) singleCode[53] t = _
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,rc,kv,baseCall,at54,t]

end RegexRel.OneReader.RelationSearch
