import RegexRel.OneReader.RelationSingleAccept
import RegexRel.OneReader.RelationAlphabetServiceLinked

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchStorage (Node nodeAt)
open RustAstAdapter (CheckedSet)
open RelationSearchCapture (singleCode)
open TimedWorker (vec)
open RelationFrontend (Reaches)
open RelationAlphabet (checkedServices AddressOK representativeGate)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def outgoingIndex (s : Store) (id : Nat) : Store := (s.set 63 (.ref 8 [])).set 62 (.ref 8 [id])

theorem outgoingIndex31 {img g svc s st id} (h : s 8 = actualNodes (.single g) st)
    (i : s 23 = .nat id) (n : Node (.single g)) (found : nodeAt st id = some n) :
    advance (proofWorld img (.single g) svc) singleCode[31] s = some (32,outgoingIndex s id) := by
  let t := s.set 63 (.ref 8 [])
  have read : deref t (.ref 8 []) = some (actualNodes (.single g) st) := by simp [t,deref,sub,Store.set,h]
  have idx := RelationActualNodes.actual_index (RelationKeys.encode (.single g)) st id n read found
  have called : (proofWorld img (.single g) svc).call "<Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index"
      [.ref 8 [],.nat id] t = some (.ref 8 [id],t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (indexRef t (.ref 8 []) id).bind _ = _
    rw [idx]
    rfl
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[31].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 63 = .ref 8 [] := by simp [t,Store.set]
  have j : t 23 = .nat id := by simp [t,Store.set,i]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,j,called,outgoingIndex,t,i]

def outgoingKey (s : Store) (id : Nat) : Store := (s.set 61 (.ref 8 [id,0,0])).set 60 (.ref 8 [id,0,0])

theorem outgoingKey32 {img g svc s id} (h : s 62 = .ref 8 [id]) :
    advance (proofWorld img (.single g) svc) singleCode[32] s = some (33,outgoingKey s id) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,h,proofWorld,world,outgoingKey]

def planValue (id : Nat) : Val := RelationSearch.lazyPlan (.ref 505 []) (.ref 8 [id,0,0])

theorem outgoing33 {img g svc s st id} (gate : RelationOutgoing.outer.check img = true)
    (h : s 8 = actualNodes (.single g) st) (r : s 60 = .ref 8 [id,0,0])
    (gr : s 1 = .ref 505 []) (gv : s 505 = BuilderEntry.encodeNfa g)
    (n : Node (.single g)) (found : nodeAt st id = some n) :
    advance (proofWorld img (.single g) svc) singleCode[33] s = some (34,s.set 59 (planValue id)) := by
  have readG : deref s (.ref 505 []) = some (BuilderEntry.encodeNfa g) := by simp [deref,sub,gv]
  have f : st.nodes[id]? = some n := found
  have readK : deref s (.ref 8 [id,0,0]) = some (vec n.key) := by
    simp [deref,sub,h,actualNodes,RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,
      RelationKeys.encode,RelationKeys.subset,f]
  have pl := plan_exact gate (graph_exact readG) (ids_exact readK)
  have called : (proofWorld img (.single g) svc).call "Nfa::outgoing_sets" [.ref 505 [],.ref 8 [id,0,0]] s =
      some (planValue id,s) := by simp [proofWorld_outgoing,pl,planValue]
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,r,gr,called,pl,planValue]

theorem outgoing34 {img g svc s st id} (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (h : s 8 = actualNodes (.single g) st) (gv : s 505 = BuilderEntry.encodeNfa g)
    (p : s 59 = planValue id) (n : Node (.single g)) (found : nodeAt st id = some n)
    (labels : List CheckedSet) (out : RustNfaOutgoing.outgoing g n.key = some labels) :
    advance (proofWorld img (.single g) svc) singleCode[34] s =
      some (35,s.set 58 (.node "slice" (labels.map RelationOutgoing.encodeLabel))) := by
  have readG : deref s (.ref 505 []) = some (BuilderEntry.encodeNfa g) := by simp [deref,sub,gv]
  have f : st.nodes[id]? = some n := found
  have readK : deref s (.ref 8 [id,0,0]) = some (vec n.key) := by
    simp [deref,sub,h,actualNodes,RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,
      RelationKeys.encode,RelationKeys.subset,f]
  have rows : ∃ rows, RustNfaOutgoing.selectedRows g.states n.key = some rows ∧ RustNfaOutgoing.labels rows = labels := by
    unfold RustNfaOutgoing.outgoing at out
    cases h : RustNfaOutgoing.selectedRows g.states n.key
    · simp [h] at out
    · exact ⟨_,rfl,by simpa [h] using out⟩
  obtain ⟨rows,sel,eq⟩ := rows
  have col := collectOne_exact innerGate leaf (graph_exact readG) (ids_exact readK) sel
  rw [eq] at col
  have called : (proofWorld img (.single g) svc).call collectFlatName [planValue id] s =
      some (.node "slice" (labels.map RelationOutgoing.encodeLabel),s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (collectOne img s (planValue id)).bind _ = _
    unfold planValue
    rw [col]
    rfl
  change (proofWorld img (.single g) svc).call "<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::collect::<Vec<&CharSet>>" [planValue id] s = _ at called
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,p,called]

def outgoingRef (s : Store) : Store := (s.set 66 (.ref 58 [])).set 65 (.ref 58 [])

theorem outgoing35 {img g svc s} :
    advance (proofWorld img (.single g) svc) singleCode[35] s = some (36,outgoingRef s) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,proofWorld,world,outgoingRef]

def representativeValues (labels : List CheckedSet) : Val :=
  .node "Chars" (((RustSearchExpand.representatives labels).map RustDebugChar.toChar).map Val.char)

theorem outgoing36 {img g svc s address} (gate : representativeGate img = true) (ok : AddressOK address)
    (resources : Resources) (wf : NfaWF resources g) (ks : List Nat) (labels : List CheckedSet)
    (out : RustNfaOutgoing.outgoing g ks = some labels) (p : s 65 = .ref 58 [])
    (raw : s 58 = .node "slice" (labels.map RelationOutgoing.encodeLabel)) :
    advance (proofWorld img (.single g) (checkedServices img address svc)) singleCode[36] s =
      some (37,s.set 64 (representativeValues labels)) := by
  have read : deref s (.ref 58 []) = some (.node "slice" (labels.map RelationOutgoing.encodeLabel)) := by simp [deref,sub,raw]
  have called := RelationAlphabet.single_call_exact gate address ok svc s (.ref 58 []) resources g wf ks labels out read
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,p,called,representativeValues]

theorem outgoing37 {img g svc s chars} (h : s 64 = .node "Chars" chars) :
    advance (proofWorld img (.single g) svc) singleCode[37] s = some (38,s.set 67 (.node "Chars" chars)) := by
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,h,proofWorld,world]

theorem outgoing38 {img g svc s v} (h : s 67 = v) :
    advance (proofWorld img (.single g) svc) singleCode[38] s = some (39,s.set 68 v) := by
  simp [advance,singleCode,assignAll,Rhs.eval,End.next,Arg.eval,load,locate,walk,sub,store,put,h]

end RegexRel.OneReader.RelationSearch
