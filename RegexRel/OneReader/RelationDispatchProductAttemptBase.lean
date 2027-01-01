import RegexRel.OneReader.RelationSearchWorldFacts
import RegexRel.OneReader.RelationSearchCode
import RegexRel.OneReader.RelationActualNodes
import RegexRel.OneReader.RelationFrontendPath

/-! Actual product BFS successor prefix bb57 through bb64. Both NFA
steps read the two original key fields of the same popped node. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open TimedWorker (vec graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def productNodes (q : Query) (st : RustSearchStorage.Store q) : Val :=
  RelationActualNodes.nodesVal (RelationKeys.encode q) st

structure ProductAttemptFrame (q : ProductQuery) (l r : Nfa) (st : State (.product q l r))
    (parent : Nat) (c : Char) (s : Store) : Prop where
  graphLeftRef : s 2 = .ref 505 []
  graphLeft : s 505 = BuilderEntry.encodeNfa l
  graphRightRef : s 3 = .ref 506 []
  graphRight : s 506 = BuilderEntry.encodeNfa r
  nodes : s 11 = productNodes (.product q l r) st.store
  keys : s 17 = visited (.product q l r) st.store.visited
  fifo : s 20 = queue st.store.queue
  counter : s 22 = .nat st.generated
  popped : s 26 = .nat parent
  letter : s 88 = .char c

def pAt58 (s : Store) (gen : Nat) : Store :=
  s.set 98 (.node "" [.nat (gen+1),.bool false])
def pBeforeIndex (s : Store) (gen : Nat) : Store :=
  ((pAt58 s gen).set 22 (.nat (gen+1))).set 104 (.ref 11 [])
def pAt59 (s : Store) (gen parent : Nat) : Store :=
  (pBeforeIndex s gen).set 103 (.ref 11 [parent])
def pAt60 (s : Store) (gen parent : Nat) : Store :=
  ((pAt59 s gen parent).set 102 (.ref 11 [parent,0,0])).set 101 (.ref 11 [parent,0,0])
def pAt61 (s : Store) (gen parent : Nat) (left : List Nat) : Store :=
  (pAt60 s gen parent).set 100 (vec left)
def pBeforeSecondIndex (s : Store) (gen parent : Nat) (left : List Nat) : Store :=
  (pAt61 s gen parent left).set 109 (.ref 11 [])
def pAt62 (s : Store) (gen parent : Nat) (left : List Nat) : Store :=
  (pBeforeSecondIndex s gen parent left).set 108 (.ref 11 [parent])
def pAt63 (s : Store) (gen parent : Nat) (left : List Nat) : Store :=
  ((pAt62 s gen parent left).set 107 (.ref 11 [parent,0,1])).set 106 (.ref 11 [parent,0,1])
def pAt64 (s : Store) (gen parent : Nat) (left right : List Nat) : Store :=
  (pAt63 s gen parent left).set 105 (vec right)

theorem product_counter57 {img q l r svc st parent c s}
    (h : ProductAttemptFrame q l r st parent c s) (bound : st.generated+1 < 2^64) :
    advance (proofWorld img (.product q l r) svc) productCode[57] s =
      some (58,pAt58 s st.generated) := by
  have cur : st.generated < 2^64 := by omega
  have bound' : st.generated+1 < 18446744073709551616 := bound
  have cur' : st.generated < 18446744073709551616 := cur
  have notOver : ¬18446744073709551615 ≤ st.generated := by omega
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,truth,wordBinary,cur',bound',notOver,Nat.mod_eq_of_lt bound',h.counter,pAt58]

theorem product_indexCall {img q l r svc st parent n t}
    (read : deref t (.ref 11 []) = some (productNodes (.product q l r) st))
    (found : nodeAt st parent = some n) :
    (proofWorld img (.product q l r) svc).call
      "<Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index"
      [.ref 11 [],.nat parent] t = some (.ref 11 [parent],t) := by
  have idx := RelationActualNodes.actual_index (RelationKeys.encode (.product q l r)) st parent n read found
  rw [proofWorld_other _ _ _ _ _ _ (by decide)]
  change (indexRef t (.ref 11 []) parent).bind _ = _
  rw [idx]
  rfl

theorem product_readIndex58 {img q l r svc st parent c s}
    (h : ProductAttemptFrame q l r st parent c s)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.product q l r) svc) productCode[58] (pAt58 s st.generated) =
      some (59,pAt59 s st.generated parent) := by
  let t := pBeforeIndex s st.generated
  have read : deref t (.ref 11 []) = some (productNodes (.product q l r) st.store) := by
    simp [t,pBeforeIndex,pAt58,deref,sub,Store.set,h.nodes]
  have called := product_indexCall (img:=img) (svc:=svc) read found
  have assigned : assignAll (proofWorld img (.product q l r) svc) (pAt58 s st.generated)
      productCode[58].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,pAt58,t,pBeforeIndex,Store.set]
  rw [advance,assigned]
  have a : t 104 = .ref 11 [] := by simp [t,pBeforeIndex,Store.set]
  have b : t 26 = .nat parent := by simp [t,pBeforeIndex,pAt58,Store.set,h.popped]
  change (some t).bind ((productCode[58]).last.next (proofWorld img (.product q l r) svc)) =
    some (59,t.set 103 (.ref 11 [parent]))
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called]

theorem product_leftKey59 (img q l r svc s gen parent) :
    advance (proofWorld img (.product q l r) svc) productCode[59] (pAt59 s gen parent) =
      some (60,pAt60 s gen parent) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pAt59,pAt60,pBeforeIndex,pAt58,proofWorld,world]

theorem product_leftStep60 {img q l r svc st parent c s}
    (h : ProductAttemptFrame q l r st parent c s) (checks : NfaChecks img)
    (valid : NfaWF (graphReserve l) l)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical l.states.length n.key.1) (next : List Nat)
    (stepped : RustNfaStep.step l l.states.length n.key.1 (RustDebugChar.ofChar c) = some next) :
    advance (proofWorld img (.product q l r) svc) productCode[60] (pAt60 s st.generated parent) =
      some (61,pAt61 s st.generated parent next) := by
  let t := pAt60 s st.generated parent
  have readGraph : deref t (.ref 505 []) = some (BuilderEntry.encodeNfa l) := by
    simp [t,deref,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,sub,h.graphLeft]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 11 [parent,0,0]) = some (vec n.key.1) := by
    simp [t,deref,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have actual := stepCall_exact checks readGraph readKey valid canonical c
  rw [stepped] at actual
  have called : (proofWorld img (.product q l r) svc).call "Nfa::step"
      [.ref 505 [],.ref 11 [parent,0,0],.char c] t = some (vec next,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_step,actual]
    rfl
  have a : t 2 = .ref 505 [] := by simp [t,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.graphLeftRef]
  have b : t 101 = .ref 11 [parent,0,0] := by simp [t,pAt60,Store.set]
  have d : t 88 = .char c := by simp [t,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.letter]
  change advance (proofWorld img (.product q l r) svc) productCode[60] t = some (61,t.set 100 (vec next))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,d,called]

theorem product_readIndex61 {img q l r svc st parent c s}
    (h : ProductAttemptFrame q l r st parent c s)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n) (left : List Nat) :
    advance (proofWorld img (.product q l r) svc) productCode[61] (pAt61 s st.generated parent left) =
      some (62,pAt62 s st.generated parent left) := by
  let t := pBeforeSecondIndex s st.generated parent left
  have read : deref t (.ref 11 []) = some (productNodes (.product q l r) st.store) := by
    simp [t,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,deref,sub,Store.set,h.nodes]
  have called := product_indexCall (img:=img) (svc:=svc) read found
  have assigned : assignAll (proofWorld img (.product q l r) svc) (pAt61 s st.generated parent left)
      productCode[61].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,pAt61,t,pBeforeSecondIndex,Store.set]
  rw [advance,assigned]
  have a : t 109 = .ref 11 [] := by simp [t,pBeforeSecondIndex,Store.set]
  have b : t 26 = .nat parent := by simp [t,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.popped]
  change (some t).bind ((productCode[61]).last.next (proofWorld img (.product q l r) svc)) =
    some (62,t.set 108 (.ref 11 [parent]))
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called]

theorem product_rightKey62 (img q l r svc s gen parent left) :
    advance (proofWorld img (.product q l r) svc) productCode[62] (pAt62 s gen parent left) =
      some (63,pAt63 s gen parent left) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pAt62,pAt63,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,proofWorld,world]

theorem product_rightStep63 {img q l r svc st parent c s}
    (h : ProductAttemptFrame q l r st parent c s) (checks : NfaChecks img)
    (valid : NfaWF (graphReserve r) r)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical r.states.length n.key.2) (left next : List Nat)
    (stepped : RustNfaStep.step r r.states.length n.key.2 (RustDebugChar.ofChar c) = some next) :
    advance (proofWorld img (.product q l r) svc) productCode[63] (pAt63 s st.generated parent left) =
      some (64,pAt64 s st.generated parent left next) := by
  let t := pAt63 s st.generated parent left
  have readGraph : deref t (.ref 506 []) = some (BuilderEntry.encodeNfa r) := by
    simp [t,deref,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,sub,h.graphRight]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 11 [parent,0,1]) = some (vec n.key.2) := by
    simp [t,deref,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have actual := stepCall_exact checks readGraph readKey valid canonical c
  rw [stepped] at actual
  have called : (proofWorld img (.product q l r) svc).call "Nfa::step"
      [.ref 506 [],.ref 11 [parent,0,1],.char c] t = some (vec next,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_step,actual]
    rfl
  have a : t 3 = .ref 506 [] := by simp [t,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.graphRightRef]
  have b : t 106 = .ref 11 [parent,0,1] := by simp [t,pAt63,Store.set]
  have d : t 88 = .char c := by simp [t,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,h.letter]
  change advance (proofWorld img (.product q l r) svc) productCode[63] t = some (64,t.set 105 (vec next))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,d,called]

end RegexRel.OneReader.RelationSearch
