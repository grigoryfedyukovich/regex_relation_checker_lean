import RegexRel.OneReader.RelationDispatchProductOutgoingBase
import RegexRel.OneReader.RelationAlphabetServiceLinked

/-! Reach the product's actual materialized representative iterator.
The two deferred child iterators are concatenated in original order;
the nested checked representative body returns exactly the source
expansion list. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
open TimedWorker (vec)
open RustAstAdapter (CheckedSet)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def pChained (parent : Nat) : Val := .node "Chain" [deferredLeft parent,deferredRight parent]
def pOut43 (s : Store) (parent : Nat) : Store := (pOut42 s parent).set 69 (pChained parent)
def pLabelVec (labels : List CheckedSet) : Val := .node "slice" (labels.map RelationOutgoing.encodeLabel)
def pOut44 (s : Store) (parent : Nat) (labels : List CheckedSet) : Store :=
  (pOut43 s parent).set 68 (pLabelVec labels)
def pOut45 (s : Store) (parent : Nat) (labels : List CheckedSet) : Store :=
  ((pOut44 s parent labels).set 82 (.ref 68 [])).set 81 (.ref 68 [])
def pRepChars (labels : List CheckedSet) : Val :=
  .node "Chars" (((RustSearchExpand.representatives labels).map RustDebugChar.toChar).map Val.char)
def pOut46 (s : Store) (parent : Nat) (labels : List CheckedSet) : Store :=
  (pOut45 s parent labels).set 80 (pRepChars labels)
def pOut47 (s : Store) (parent : Nat) (labels : List CheckedSet) : Store :=
  (pOut46 s parent labels).set 83 (pRepChars labels)
def pOut48 (s : Store) (parent : Nat) (labels : List CheckedSet) : Store :=
  (pOut47 s parent labels).set 84 (pRepChars labels)

theorem product_chain42 {img q l r svc s parent} :
    advance (proofWorld img (.product q l r) svc) productCode[42] (pOut42 s parent) =
      some (43,pOut43 s parent) := by
  let t := pOut42 s parent
  have a : t 70 = deferredLeft parent := by
    simp [t,pOut42,pOut41,pOut40,pOutPrep39,pOut39,Store.set]
  have b : t 75 = deferredRight parent := by simp [t,pOut42,Store.set]
  have called : (proofWorld img (.product q l r) svc).call chainName
      [deferredLeft parent,deferredRight parent] t = some (pChained parent,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    rfl
  have nameEq : chainName = "<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::chain::<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>" := by decide
  rw [nameEq] at called
  change advance (proofWorld img (.product q l r) svc) productCode[42] t =
    some (43,t.set 69 (pChained parent))
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,store,locate,walk,sub,put,a,b,called,chainName,flatMapType]

theorem product_collect43 {img q l r svc st parent s}
    (h : ProductAcceptFrame q l r st parent s)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (inner : RelationOutgoing.inner.check img = true) (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (labelsL labelsR : List CheckedSet)
    (outL : RustNfaOutgoing.outgoing l n.key.1 = some labelsL)
    (outR : RustNfaOutgoing.outgoing r n.key.2 = some labelsR) :
    advance (proofWorld img (.product q l r) svc) productCode[43] (pOut43 s parent) =
      some (44,pOut44 s parent (labelsL++labelsR)) := by
  let t := pOut43 s parent
  have g1 : deref t (.ref 505 []) = some (BuilderEntry.encodeNfa l) := by
    simp [t,deref,pOut43,pOut42,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,sub,h.leftGraph]
  have g2 : deref t (.ref 506 []) = some (BuilderEntry.encodeNfa r) := by
    simp [t,deref,pOut43,pOut42,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,sub,h.rightGraph]
  have found' : st.store.nodes[parent]? = some n := found
  have k1 : deref t (.ref 11 [parent,0,0]) = some (vec n.key.1) := by
    simp [t,deref,pOut43,pOut42,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  have k2 : deref t (.ref 11 [parent,0,1]) = some (vec n.key.2) := by
    simp [t,deref,pOut43,pOut42,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,h.nodes,productNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.product,sub,found']
  obtain ⟨rowsL,selectedL,eqL⟩ := Option.map_eq_some_iff.mp outL
  obtain ⟨rowsR,selectedR,eqR⟩ := Option.map_eq_some_iff.mp outR
  have a := collectOne_exact inner leaf (graph_exact g1) (ids_exact k1) selectedL
  have b := collectOne_exact inner leaf (graph_exact g2) (ids_exact k2) selectedR
  have joined : collectPlan img t (pChained parent) = some ((labelsL++labelsR).map RelationOutgoing.encodeLabel) := by
    change (do
      let xs ← collectOne img t (deferredLeft parent)
      let ys ← collectOne img t (deferredRight parent)
      return xs ++ ys) = _
    rw [show deferredLeft parent = RelationSearch.lazyPlan (.ref 505 []) (.ref 11 [parent,0,0]) from rfl,
      show deferredRight parent = RelationSearch.lazyPlan (.ref 506 []) (.ref 11 [parent,0,1]) from rfl,a,b,eqL,eqR]
    simp
  have called : (proofWorld img (.product q l r) svc).call collectChainName [pChained parent] t =
      some (pLabelVec (labelsL++labelsR),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (collectPlan img t (pChained parent)).bind _ = _
    rw [joined]
    rfl
  have r' : t 69 = pChained parent := by simp [t,pOut43,Store.set]
  have nameEq : collectChainName = "<std::iter::Chain<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>, FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>> as Iterator>::collect::<Vec<&CharSet>>" := by decide
  rw [nameEq] at called
  change advance (proofWorld img (.product q l r) svc) productCode[43] t =
    some (44,t.set 68 (pLabelVec (labelsL++labelsR)))
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,store,locate,walk,sub,put,r',called,collectChainName,flatMapType]

theorem product_outDeref44 (img q l r svc s parent labels) :
    advance (proofWorld img (.product q l r) svc) productCode[44] (pOut44 s parent labels) =
      some (45,pOut45 s parent labels) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,pOut44,pOut45,proofWorld,world]

theorem product_represent45 {img q l r svc st parent s address}
    (h : ProductAcceptFrame q l r st parent s) (n : Node (.product q l r))
    (found : nodeAt st.store parent = some n)
    (gate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (lw : NfaWF (TimedWorker.graphReserve l) l) (rw : NfaWF (TimedWorker.graphReserve r) r)
    (labelsL labelsR : List CheckedSet)
    (outL : RustNfaOutgoing.outgoing l n.key.1 = some labelsL) (outR : RustNfaOutgoing.outgoing r n.key.2 = some labelsR) :
    advance (proofWorld img (.product q l r) (RelationAlphabet.checkedServices img address svc))
      productCode[45] (pOut45 s parent (labelsL++labelsR)) =
      some (46,pOut46 s parent (labelsL++labelsR)) := by
  let t := pOut45 s parent (labelsL++labelsR)
  have seen : deref t (.ref 68 []) = some (.node "slice" ((labelsL++labelsR).map RelationOutgoing.encodeLabel)) := by
    simp [t,pOut45,pOut44,pLabelVec,Store.set,deref,sub]
  have called := RelationAlphabet.product_call_exact gate address ok svc t (.ref 68 [])
    (TimedWorker.graphReserve l) (TimedWorker.graphReserve r) q l r lw rw n.key.1 n.key.2 labelsL labelsR outL outR seen
  have a : t 81 = .ref 68 [] := by simp [t,pOut45,Store.set]
  change advance (proofWorld img (.product q l r) (RelationAlphabet.checkedServices img address svc)) productCode[45] t =
    some (46,t.set 80 (pRepChars (labelsL++labelsR)))
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,store,locate,walk,sub,put,a,called,pRepChars]

theorem product_into_iter46 (img q l r svc s parent labels) :
    advance (proofWorld img (.product q l r) svc) productCode[46] (pOut46 s parent labels) =
      some (47,pOut47 s parent labels) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    pOut46,pOut47,pRepChars,Store.set,proofWorld,world]

theorem product_iter47 (img q l r svc s parent labels) :
    advance (proofWorld img (.product q l r) svc) productCode[47] (pOut47 s parent labels) =
      some (48,pOut48 s parent labels) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,pOut47,pOut48,Store.set]

/-- Complete actual expansion-entry path. The child NFA outgoing equations
are derived from canonical keys in the source driver. The same checked
representative interpreter is used before the actual IntoIter at bb48. -/
theorem product_expansion_entry {img q l r svc st parent s address}
    (h : ProductAcceptFrame q l r st parent s) (state : pStateMatches q l r st s)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (outer : RelationOutgoing.outer.check img = true)
    (inner : RelationOutgoing.inner.check img = true) (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (gate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (lw : NfaWF (TimedWorker.graphReserve l) l) (rw : NfaWF (TimedWorker.graphReserve r) r)
    (labelsL labelsR : List CheckedSet)
    (outL : RustNfaOutgoing.outgoing l n.key.1 = some labelsL) (outR : RustNfaOutgoing.outgoing r n.key.2 = some labelsR) :
    Reaches (proofWorld img (.product q l r) (RelationAlphabet.checkedServices img address svc))
      productCode [36,37,38,39,40,41,42,43,44,45,46,47,48] s
      (fun t => t = pOut48 s parent (labelsL++labelsR) ∧ pStateMatches q l r st t ∧
        t 84 = pRepChars (labelsL++labelsR)) := by
  let svc' := RelationAlphabet.checkedServices img address svc
  change Reaches (proofWorld img (.product q l r) svc') productCode _ s _
  apply Reaches.step rfl (product_outIndex36 h n found)
  apply Reaches.step rfl (product_outLeftKey37 img q l r svc' s parent)
  apply Reaches.step rfl (product_outLeft38 h outer n found)
  apply Reaches.step rfl (product_outIndex39 h n found)
  apply Reaches.step rfl (product_outRightKey40 img q l r svc' s parent)
  apply Reaches.step rfl (product_outRight41 h outer n found)
  apply Reaches.step rfl product_chain42
  apply Reaches.step rfl (product_collect43 h n found inner leaf labelsL labelsR outL outR)
  apply Reaches.step rfl (product_outDeref44 img q l r svc' s parent _)
  apply Reaches.step rfl (product_represent45 h n found gate ok lw rw labelsL labelsR outL outR)
  apply Reaches.step rfl (product_into_iter46 img q l r svc' s parent _)
  apply Reaches.step rfl (product_iter47 img q l r svc' s parent _)
  apply Reaches.stop
  obtain ⟨hn,hv,hq,hgen⟩ := state
  simp [pStateMatches,pOut48,pOut47,pOut46,pOut45,pOut44,pOut43,pOut42,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,Store.set,hn,hv,hq,hgen]

end RegexRel.OneReader.RelationSearch
