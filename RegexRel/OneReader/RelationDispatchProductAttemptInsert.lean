import RegexRel.OneReader.RelationDispatchProductAttemptBase

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt keyEq)
open RelationSearchCapture (productCode)
open TimedWorker (vec graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def pBeforeClone (s : Store) (gen parent : Nat) (next : List Nat × List Nat) : Store :=
  (((pAt64 s gen parent next.1 next.2).set 99 (RelationKeys.product next.1 next.2)).set 111 (.ref 17 [])).set 113 (.ref 99 [])
def pAt65 (s : Store) (gen parent : Nat) (next : List Nat × List Nat) : Store :=
  (pBeforeClone s gen parent next).set 112 (RelationKeys.product next.1 next.2)
def pSeen (q : ProductQuery) (l r : Nfa) (ks : List (Key (.product q l r))) (k : List Nat × List Nat) : Bool :=
  ks.any (keyEq (.product q l r) k)
def pWithInserted (q : ProductQuery) (l r : Nfa) (ks : List (Key (.product q l r))) (k : List Nat × List Nat) : List (Key (.product q l r)) :=
  if pSeen q l r ks k then ks else ks ++ [k]
def pAt66 (q : ProductQuery) (l r : Nfa) (s : Store) (gen parent : Nat)
    (next : List Nat × List Nat) (ks : List (Key (.product q l r))) : Store :=
  let t := pAt65 s gen parent next
  let after := if pSeen q l r ks next then t else t.set 17 (visited (.product q l r) (ks++[next]))
  after.set 110 (.bool (!pSeen q l r ks next))

theorem product_clone64 {img q l r svc st parent c s} (h : ProductAttemptFrame q l r st parent c s)
    (gate : (RelationKeys.cloneId (.product q l r)).body.check img = true) (next : List Nat × List Nat) :
    advance (proofWorld img (.product q l r) svc) productCode[64] (pAt64 s st.generated parent next.1 next.2) =
      some (65,pAt65 s st.generated parent next) := by
  let t := pBeforeClone s st.generated parent next
  have read : deref t (.ref 99 []) = some (RelationKeys.encode (.product q l r) next) := by
    simp [t,pBeforeClone,deref,sub,Store.set,RelationKeys.encode]
  have cloned := cloneCall_exact gate next read
  have called : (proofWorld img (.product q l r) svc).call "<analysis::ProductKey as Clone>::clone" [.ref 99 []] t =
      some (RelationKeys.product next.1 next.2,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (cloneCall img (.product q l r) t (.ref 99 [])).map _ = _
    rw [cloned]
    rfl
  have assigned : assignAll (proofWorld img (.product q l r) svc) (pAt64 s st.generated parent next.1 next.2)
      productCode[64].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      t,pBeforeClone,pAt64,pAt63,Store.set,RelationKeys.product]
    -- The left-step value remains live across preparation of the right operand.
    simp [pAt62,pBeforeSecondIndex,pAt61,Store.set]
  rw [advance,assigned]
  have a : t 113 = .ref 99 [] := by simp [t,pBeforeClone,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,pAt65,t]

theorem product_insert65 {img q l r svc st parent c s} (h : ProductAttemptFrame q l r st parent c s)
    (gate : RelationKeys.gate img (.product q l r) = true) (next : List Nat × List Nat) :
    advance (proofWorld img (.product q l r) svc) productCode[65] (pAt65 s st.generated parent next) =
      some (66,pAt66 q l r s st.generated parent next st.store.visited) := by
  let t := pAt65 s st.generated parent next
  have read : deref t (.ref 17 []) = some (visited (.product q l r) st.store.visited) := by
    simp [t,pAt65,pBeforeClone,pAt64,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,
      deref,sub,Store.set,h.keys]
  have inserted := insertKey_exact gate next st.store.visited read
  have rc : t 111 = .ref 17 [] := by simp [t,pAt65,pBeforeClone,Store.set]
  have kv : t 112 = RelationKeys.encode (.product q l r) next := by simp [t,pAt65,Store.set,RelationKeys.encode]
  have called : (proofWorld img (.product q l r) svc).call "HashSet::<analysis::ProductKey>::insert"
      [.ref 17 [],RelationKeys.encode (.product q l r) next] t =
      if pSeen q l r st.store.visited next then some (.bool false,t)
      else some (.bool true,t.set 17 (visited (.product q l r) (st.store.visited++[next]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change insertKey img (.product q l r) t (.ref 17 []) (RelationKeys.encode (.product q l r) next) = _
    rw [inserted]
    simp [pSeen,writeRef,put]
    rfl
  have baseCall : (proofWorld img (.product q l r) svc).call "HashSet::<analysis::ProductKey>::insert"
      [.ref 17 [],RelationKeys.encode (.product q l r) next] t =
      some (.bool (!pSeen q l r st.store.visited next),
        if pSeen q l r st.store.visited next then t else t.set 17 (visited (.product q l r) (st.store.visited++[next]))) := by
    rw [called]
    cases pSeen q l r st.store.visited next <;> rfl
  change advance (proofWorld img (.product q l r) svc) productCode[65] t = _
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,rc,kv,baseCall,pAt66,t]

end RegexRel.OneReader.RelationSearch
