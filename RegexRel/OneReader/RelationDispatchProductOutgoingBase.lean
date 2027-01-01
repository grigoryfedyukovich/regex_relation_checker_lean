import RegexRel.OneReader.RelationDispatchProductAccept

/-! The two original product outgoing-set calls create deferred iterator
plans from the exact same popped node as the acceptance tests. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
open TimedWorker (vec)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def deferredLeft (parent : Nat) : Val :=
  RelationSearch.lazyPlan (.ref 505 []) (.ref 11 [parent,0,0])
def deferredRight (parent : Nat) : Val :=
  RelationSearch.lazyPlan (.ref 506 []) (.ref 11 [parent,0,1])
def pOutPrep36 (s : Store) : Store := s.set 74 (.ref 11 [])
def pOut37 (s : Store) (parent : Nat) : Store := (pOutPrep36 s).set 73 (.ref 11 [parent])
def pOut38 (s : Store) (parent : Nat) : Store :=
  ((pOut37 s parent).set 72 (.ref 11 [parent,0,0])).set 71 (.ref 11 [parent,0,0])
def pOut39 (s : Store) (parent : Nat) : Store :=
  (pOut38 s parent).set 70 (deferredLeft parent)
def pOutPrep39 (s : Store) (parent : Nat) : Store :=
  (pOut39 s parent).set 79 (.ref 11 [])
def pOut40 (s : Store) (parent : Nat) : Store :=
  (pOutPrep39 s parent).set 78 (.ref 11 [parent])
def pOut41 (s : Store) (parent : Nat) : Store :=
  ((pOut40 s parent).set 77 (.ref 11 [parent,0,1])).set 76 (.ref 11 [parent,0,1])
def pOut42 (s : Store) (parent : Nat) : Store :=
  (pOut41 s parent).set 75 (deferredRight parent)

theorem product_outIndex36 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (n : Node (.product q l r))
    (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.product q l r) svc) productCode[36] s =
      some (37,pOut37 s parent) := by
  let t := pOutPrep36 s
  have read : deref t (.ref 11 []) = some (productNodes (.product q l r) st.store) := by
    simp [t,pOutPrep36,deref,sub,Store.set,h.nodes]
  have called := product_indexCall (img:=img) (svc:=svc) read found
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[36].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,pOutPrep36,Store.set]
  rw [advance,assigned]
  have a : t 74 = .ref 11 [] := by simp [t,pOutPrep36,Store.set]
  have b : t 26 = .nat parent := by simp [t,pOutPrep36,Store.set,h.popped]
  change (some t).bind ((productCode[36]).last.next (proofWorld img (.product q l r) svc)) =
    some (37,t.set 73 (.ref 11 [parent]))
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called]

theorem product_outLeftKey37 (img q l r svc s parent) :
    advance (proofWorld img (.product q l r) svc) productCode[37] (pOut37 s parent) =
      some (38,pOut38 s parent) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pOut37,pOut38,pOutPrep36,proofWorld,world]

theorem product_outLeft38 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s)
    (gate : RelationOutgoing.outer.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.product q l r) svc) productCode[38] (pOut38 s parent) =
      some (39,pOut39 s parent) := by
  let t := pOut38 s parent
  have readGraph : deref t (.ref 505 []) = some (BuilderEntry.encodeNfa l) := by
    simp [t,deref,pOut38,pOut37,pOutPrep36,Store.set,sub,h.leftGraph]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 11 [parent,0,0]) = some (vec n.key.1) := by
    simp [t,deref,pOut38,pOut37,pOutPrep36,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have actual := plan_exact gate (graph_exact readGraph) (ids_exact readKey)
  have called : (proofWorld img (.product q l r) svc).call "Nfa::outgoing_sets"
      [.ref 505 [],.ref 11 [parent,0,0]] t = some (deferredLeft parent,t) := by
    rw [proofWorld_outgoing,actual]
    rfl
  have a : t 2 = .ref 505 [] := by simp [t,pOut38,pOut37,pOutPrep36,Store.set,h.leftRef]
  have b : t 71 = .ref 11 [parent,0,0] := by simp [t,pOut38,Store.set]
  change advance (proofWorld img (.product q l r) svc) productCode[38] t = some (39,t.set 70 (deferredLeft parent))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,actual,bind,Option.bind_some,deferredLeft,deferredRight]

theorem product_outIndex39 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (n : Node (.product q l r))
    (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.product q l r) svc) productCode[39] (pOut39 s parent) =
      some (40,pOut40 s parent) := by
  let t := pOutPrep39 s parent
  have read : deref t (.ref 11 []) = some (productNodes (.product q l r) st.store) := by
    simp [t,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,deref,sub,Store.set,h.nodes]
  have called := product_indexCall (img:=img) (svc:=svc) read found
  have assigned : assignAll (proofWorld img (.product q l r) svc) (pOut39 s parent)
      productCode[39].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,pOut39,t,pOutPrep39,Store.set]
  rw [advance,assigned]
  have a : t 79 = .ref 11 [] := by simp [t,pOutPrep39,Store.set]
  have b : t 26 = .nat parent := by simp [t,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,h.popped]
  change (some t).bind ((productCode[39]).last.next (proofWorld img (.product q l r) svc)) =
    some (40,t.set 78 (.ref 11 [parent]))
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called]

theorem product_outRightKey40 (img q l r svc s parent) :
    advance (proofWorld img (.product q l r) svc) productCode[40] (pOut40 s parent) =
      some (41,pOut41 s parent) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pOut40,pOut41,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,proofWorld,world]

theorem product_outRight41 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s)
    (gate : RelationOutgoing.outer.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.product q l r) svc) productCode[41] (pOut41 s parent) =
      some (42,pOut42 s parent) := by
  let t := pOut41 s parent
  have readGraph : deref t (.ref 506 []) = some (BuilderEntry.encodeNfa r) := by
    simp [t,deref,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,sub,h.rightGraph]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 11 [parent,0,1]) = some (vec n.key.2) := by
    simp [t,deref,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have actual := plan_exact gate (graph_exact readGraph) (ids_exact readKey)
  have called : (proofWorld img (.product q l r) svc).call "Nfa::outgoing_sets"
      [.ref 506 [],.ref 11 [parent,0,1]] t = some (deferredRight parent,t) := by
    rw [proofWorld_outgoing,actual]
    rfl
  have a : t 3 = .ref 506 [] := by simp [t,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,h.rightRef]
  have b : t 76 = .ref 11 [parent,0,1] := by simp [t,pOut41,Store.set]
  change advance (proofWorld img (.product q l r) svc) productCode[41] t = some (42,t.set 75 (deferredRight parent))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,actual,bind,Option.bind_some,deferredLeft,deferredRight]

end RegexRel.OneReader.RelationSearch
