import RegexRel.OneReader.RelationDispatchProductHeadPop

/-! Both actual NFA acceptance calls and the actual relation classifier
on the popped product node. A found tag is the independent model's
queryBad decision, not an externally supplied result. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
open TimedWorker (vec NfaChecks)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure ProductAcceptFrame (q : ProductQuery) (l r : Nfa) (st : State (.product q l r))
    (parent : Nat) (s : Store) : Prop where
  query : s 1 = RelationValidator.queryValue q
  leftRef : s 2 = .ref 505 []
  rightRef : s 3 = .ref 506 []
  leftGraph : s 505 = BuilderEntry.encodeNfa l
  rightGraph : s 506 = BuilderEntry.encodeNfa r
  nodes : s 11 = productNodes (.product q l r) st.store
  popped : s 26 = .nat parent

def pBadPrep18 (s : Store) : Store := s.set 40 (.ref 11 [])
def pBad19 (s : Store) (parent : Nat) : Store := (pBadPrep18 s).set 39 (.ref 11 [parent])
def pBad20 (s : Store) (parent : Nat) : Store :=
  ((pBad19 s parent).set 38 (.ref 11 [parent,0,0])).set 37 (.ref 11 [parent,0,0])
def pBad21 (s : Store) (parent : Nat) (left : Bool) : Store :=
  (pBad20 s parent).set 36 (.bool left)
def pBadPrep21 (s : Store) (parent : Nat) (left : Bool) : Store :=
  (pBad21 s parent left).set 45 (.ref 11 [])
def pBad22 (s : Store) (parent : Nat) (left : Bool) : Store :=
  (pBadPrep21 s parent left).set 44 (.ref 11 [parent])
def pBad23 (s : Store) (parent : Nat) (left : Bool) : Store :=
  ((pBad22 s parent left).set 43 (.ref 11 [parent,0,1])).set 42 (.ref 11 [parent,0,1])
def pBad24 (s : Store) (parent : Nat) (left right : Bool) : Store :=
  (pBad23 s parent left).set 41 (.bool right)
def pBad25 (s : Store) (parent : Nat) (q : ProductQuery) (left right : Bool) : Store :=
  (pBad24 s parent left right).set 46 (RelationClassifier.optValue (RelationClassifier.label q left right))
def pBadDone (s : Store) (parent : Nat) (q : ProductQuery) (left right : Bool) : Store :=
  (pBad25 s parent q left right).set 47 (.nat (if q.bad left right then 1 else 0))

theorem product_acceptIndex18 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (n : Node (.product q l r))
    (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.product q l r) svc) productCode[18] s =
      some (19,pBad19 s parent) := by
  let t := pBadPrep18 s
  have read : deref t (.ref 11 []) = some (productNodes (.product q l r) st.store) := by
    simp [t,pBadPrep18,deref,sub,Store.set,h.nodes]
  have called := product_indexCall (img:=img) (svc:=svc) read found
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[18].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,pBadPrep18,Store.set]
  rw [advance,assigned]
  have a : t 40 = .ref 11 [] := by simp [t,pBadPrep18,Store.set]
  have b : t 26 = .nat parent := by simp [t,pBadPrep18,Store.set,h.popped]
  change (some t).bind ((productCode[18]).last.next (proofWorld img (.product q l r) svc)) =
    some (19,t.set 39 (.ref 11 [parent]))
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called]

theorem product_acceptLeftKey19 (img q l r svc s parent) :
    advance (proofWorld img (.product q l r) svc) productCode[19] (pBad19 s parent) =
      some (20,pBad20 s parent) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pBad19,pBad20,pBadPrep18,proofWorld,world]

theorem product_acceptLeft20 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (checks : NfaChecks img)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical l.states.length n.key.1) (left : Bool)
    (accepts : RustNfaSubset.accepting l n.key.1 = some left) :
    advance (proofWorld img (.product q l r) svc) productCode[20] (pBad20 s parent) =
      some (21,pBad21 s parent left) := by
  let t := pBad20 s parent
  have readGraph : deref t (.ref 505 []) = some (BuilderEntry.encodeNfa l) := by
    simp [t,deref,pBad20,pBad19,pBadPrep18,Store.set,sub,h.leftGraph]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 11 [parent,0,0]) = some (vec n.key.1) := by
    simp [t,deref,pBad20,pBad19,pBadPrep18,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have actual := acceptCall_exact checks readGraph readKey canonical
  rw [accepts] at actual
  have called : (proofWorld img (.product q l r) svc).call "Nfa::is_accepting"
      [.ref 505 [],.ref 11 [parent,0,0]] t = some (.bool left,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_accept,actual]
    rfl
  have a : t 2 = .ref 505 [] := by simp [t,pBad20,pBad19,pBadPrep18,Store.set,h.leftRef]
  have b : t 37 = .ref 11 [parent,0,0] := by simp [t,pBad20,Store.set]
  change advance (proofWorld img (.product q l r) svc) productCode[20] t = some (21,t.set 36 (.bool left))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,called]

theorem product_acceptIndex21 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (n : Node (.product q l r))
    (found : nodeAt st.store parent = some n) (left : Bool) :
    advance (proofWorld img (.product q l r) svc) productCode[21] (pBad21 s parent left) =
      some (22,pBad22 s parent left) := by
  let t := pBadPrep21 s parent left
  have read : deref t (.ref 11 []) = some (productNodes (.product q l r) st.store) := by
    simp [t,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,deref,sub,Store.set,h.nodes]
  have called := product_indexCall (img:=img) (svc:=svc) read found
  have assigned : assignAll (proofWorld img (.product q l r) svc) (pBad21 s parent left)
      productCode[21].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,pBad21,t,pBadPrep21,Store.set]
  rw [advance,assigned]
  have a : t 45 = .ref 11 [] := by simp [t,pBadPrep21,Store.set]
  have b : t 26 = .nat parent := by simp [t,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,h.popped]
  change (some t).bind ((productCode[21]).last.next (proofWorld img (.product q l r) svc)) =
    some (22,t.set 44 (.ref 11 [parent]))
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called]

theorem product_acceptRightKey22 (img q l r svc s parent left) :
    advance (proofWorld img (.product q l r) svc) productCode[22] (pBad22 s parent left) =
      some (23,pBad23 s parent left) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pBad22,pBad23,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,proofWorld,world]

theorem product_acceptRight23 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (checks : NfaChecks img)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical r.states.length n.key.2) (left right : Bool)
    (accepts : RustNfaSubset.accepting r n.key.2 = some right) :
    advance (proofWorld img (.product q l r) svc) productCode[23] (pBad23 s parent left) =
      some (24,pBad24 s parent left right) := by
  let t := pBad23 s parent left
  have readGraph : deref t (.ref 506 []) = some (BuilderEntry.encodeNfa r) := by
    simp [t,deref,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,sub,h.rightGraph]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 11 [parent,0,1]) = some (vec n.key.2) := by
    simp [t,deref,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have actual := acceptCall_exact checks readGraph readKey canonical
  rw [accepts] at actual
  have called : (proofWorld img (.product q l r) svc).call "Nfa::is_accepting"
      [.ref 506 [],.ref 11 [parent,0,1]] t = some (.bool right,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_accept,actual]
    rfl
  have a : t 3 = .ref 506 [] := by simp [t,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,h.rightRef]
  have b : t 42 = .ref 11 [parent,0,1] := by simp [t,pBad23,Store.set]
  change advance (proofWorld img (.product q l r) svc) productCode[23] t = some (24,t.set 41 (.bool right))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,called]

theorem product_classify24 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s) (gate : RelationClassifier.check img = true)
    (left right : Bool) :
    advance (proofWorld img (.product q l r) svc) productCode[24] (pBad24 s parent left right) =
      some (25,pBad25 s parent q left right) := by
  let t := pBad24 s parent left right
  have a : t 1 = RelationValidator.queryValue q := by simp [t,pBad24,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,h.query]
  have b : t 36 = .bool left := by simp [t,pBad24,pBad23,pBad22,pBadPrep21,pBad21,Store.set]
  have c : t 41 = .bool right := by simp [t,pBad24,Store.set]
  have called : (proofWorld img (.product q l r) svc).call "analysis::classify_relation"
      [RelationValidator.queryValue q,.bool left,.bool right] t =
      some (RelationClassifier.optValue (RelationClassifier.label q left right),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (RelationValidator.queryModel (RelationValidator.queryValue q)).bind _ = _
    rw [RelationValidator.queryModel_exact]
    simp [RelationClassifier.exact gate]
  change advance (proofWorld img (.product q l r) svc) productCode[24] t =
    some (25,t.set 46 (RelationClassifier.optValue (RelationClassifier.label q left right)))
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,a,b,c,called]

theorem product_classify25 (img q l r svc s parent left right) :
    advance (proofWorld img (.product q l r) svc) productCode[25] (pBad25 s parent q left right) =
      some (if q.bad left right then 26 else 36,pBadDone s parent q left right) := by
  cases q <;> cases left <;> cases right <;>
    simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,truth,
      pBad25,pBadDone,proofWorld,world,ProductQuery.bad,RelationClassifier.optValue,RelationClassifier.label]

/-- Complete bad-node decision in the actual pinned product body. Both
acceptance predicates and the classifier use the original live key. -/
theorem product_head_accept {img q l r svc st parent s} (h : ProductAcceptFrame q l r st parent s)
    (state : pStateMatches q l r st s) (checks : NfaChecks img)
    (gate : RelationClassifier.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (lc : RustNfaSubset.Canonical l.states.length n.key.1)
    (rc : RustNfaSubset.Canonical r.states.length n.key.2)
    (matched : Bool) (model : RustSearchMachine.queryBad (.product q l r) n.key = some matched) :
    Reaches (proofWorld img (.product q l r) svc) productCode
      ([18,19,20,21,22,23,24,25]++[if matched then 26 else 36]) s
      (fun t => pStateMatches q l r st t ∧
        ∃ a b, RustNfaSubset.accepting l n.key.1 = some a ∧ RustNfaSubset.accepting r n.key.2 = some b ∧
          t 46 = RelationClassifier.optValue (RelationClassifier.label q a b) ∧
          (RelationClassifier.label q a b).isSome = matched ∧ t 26 = .nat parent) := by
  have eq : RustSearchMachine.queryBad (.product q l r) n.key =
      (do let a ← RustNfaSubset.accepting l n.key.1
          let b ← RustNfaSubset.accepting r n.key.2
          return q.bad a b) := rfl
  rw [eq] at model
  cases la : RustNfaSubset.accepting l n.key.1 with
  | none => simp [la] at model
  | some a =>
    cases ra : RustNfaSubset.accepting r n.key.2 with
    | none => simp [la,ra] at model
    | some b =>
      simp [la,ra] at model
      subst matched
      obtain ⟨hn,hv,hq,hgen⟩ := state
      apply Reaches.step rfl (product_acceptIndex18 h n found)
      apply Reaches.step rfl (product_acceptLeftKey19 img q l r svc s parent)
      apply Reaches.step rfl (product_acceptLeft20 h checks n found lc a la)
      apply Reaches.step rfl (product_acceptIndex21 h n found a)
      apply Reaches.step rfl (product_acceptRightKey22 img q l r svc s parent a)
      apply Reaches.step rfl (product_acceptRight23 h checks n found rc a b ra)
      apply Reaches.step rfl (product_classify24 h gate a b)
      apply Reaches.step rfl (product_classify25 img q l r svc s parent a b)
      apply Reaches.stop
      constructor
      · simp [pStateMatches,pBadDone,pBad25,pBad24,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,
          Store.set,hn,hv,hq,hgen]
      · refine ⟨a,b,rfl,rfl,?_,RelationClassifier.label_bad q a b,?_⟩
        · simp [pBadDone,pBad25,Store.set]
        · simp [pBadDone,pBad25,pBad24,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,h.popped]

end RegexRel.OneReader.RelationSearch
