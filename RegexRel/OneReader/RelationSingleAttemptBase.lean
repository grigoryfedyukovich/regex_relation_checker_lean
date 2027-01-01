import RegexRel.OneReader.RelationSearchWorldFacts
import RegexRel.OneReader.RelationSearchCode
import RegexRel.OneReader.RelationActualNodes
import RegexRel.OneReader.RelationFrontendPath

/-! The actual singleton BFS successor-attempt prefix: increment the checked
counter, index the popped node, follow its key reference, and call the
compiled NFA step. The proof is parametric in the live storage state. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (singleCode)
open TimedWorker (vec getVec graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def actualNodes (q : Query) (st : RustSearchStorage.Store q) : Val :=
  RelationActualNodes.nodesVal (RelationKeys.encode q) st

structure SingleAttemptFrame (g : Nfa) (st : State (.single g)) (parent : Nat)
    (c : Char) (s : Store) : Prop where
  graphRef : s 1 = .ref 505 []
  graphValue : s 505 = BuilderEntry.encodeNfa g
  nodes : s 8 = actualNodes (.single g) st.store
  keys : s 14 = visited (.single g) st.store.visited
  fifo : s 17 = queue st.store.queue
  counter : s 19 = .nat st.generated
  popped : s 23 = .nat parent
  letter : s 72 = .char c

def at49 (s : Store) (gen : Nat) : Store :=
  s.set 82 (.node "" [.nat (gen+1),.bool false])
def beforeIndex (s : Store) (gen : Nat) : Store :=
  ((at49 s gen).set 19 (.nat (gen+1))).set 88 (.ref 8 [])
def at50 (s : Store) (gen parent : Nat) : Store :=
  (beforeIndex s gen).set 87 (.ref 8 [parent])
def at51 (s : Store) (gen parent : Nat) : Store :=
  ((at50 s gen parent).set 86 (.ref 8 [parent,0,0])).set 85 (.ref 8 [parent,0,0])
def at52 (s : Store) (gen parent : Nat) (next : List Nat) : Store :=
  (at51 s gen parent).set 84 (vec next)

theorem counter48 {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (bound : st.generated+1 < 2^64) :
    advance (proofWorld img (.single g) svc) singleCode[48] s =
      some (49, at49 s st.generated) := by
  have current : st.generated < 2^64 := by omega
  have bound' : st.generated+1 < 18446744073709551616 := bound
  have current' : st.generated < 18446744073709551616 := current
  have notOver : ¬18446744073709551615 ≤ st.generated := by omega
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,truth,wordBinary,current',bound',notOver,Nat.mod_eq_of_lt bound',h.counter,at49]

theorem readIndex49 {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.single g) svc) singleCode[49] (at49 s st.generated) =
      some (50, at50 s st.generated parent) := by
  let t := beforeIndex s st.generated
  have read : deref t (.ref 8 []) = some (actualNodes (.single g) st.store) := by
    simp [t,beforeIndex,at49,deref,sub,Store.set,h.nodes]
  have idx := RelationActualNodes.actual_index (RelationKeys.encode (.single g)) st.store parent n read found
  have svcCall : (proofWorld img (.single g) svc).call "<Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index"
      [.ref 8 [],.nat parent] t = some (.ref 8 [parent],t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (indexRef t (.ref 8 []) parent).bind _ = _
    rw [idx]
    rfl
  have assigned : assignAll (proofWorld img (.single g) svc) (at49 s st.generated)
      singleCode[49].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,at49,t,beforeIndex,Store.set]
  rw [advance,assigned]
  have a : t 88 = .ref 8 [] := by simp [t,beforeIndex,Store.set]
  have b : t 23 = .nat parent := by simp [t,beforeIndex,at49,Store.set,h.popped]
  change (some t).bind ((singleCode[49]).last.next (proofWorld img (.single g) svc)) = some (50,t.set 87 (.ref 8 [parent]))
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,svcCall]

theorem key51 {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n) :
    advance (proofWorld img (.single g) svc) singleCode[50] (at50 s st.generated parent) =
      some (51,at51 s st.generated parent) := by
  -- The original place path selects the existing node key; no copy of a
  -- model successor is installed.
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,at50,at51,beforeIndex,at49,proofWorld,world]

theorem step52 {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key) (next : List Nat)
    (stepped : RustNfaStep.step g g.states.length n.key (RustDebugChar.ofChar c) = some next) :
    advance (proofWorld img (.single g) svc) singleCode[51] (at51 s st.generated parent) =
      some (52,at52 s st.generated parent next) := by
  let t := at51 s st.generated parent
  have readGraph : deref t (.ref 505 []) = some (BuilderEntry.encodeNfa g) := by
    simp [t,deref,at51,at50,beforeIndex,at49,Store.set,sub,h.graphValue]
  have found' : st.store.nodes[parent]? = some n := found
  have readKey : deref t (.ref 8 [parent,0,0]) = some (vec n.key) := by
    simp [t,deref,at51,at50,beforeIndex,at49,Store.set,h.nodes,actualNodes,
      RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,RelationKeys.subset,
      sub,found']
  have actual := stepCall_exact checks readGraph readKey valid canonical c
  rw [stepped] at actual
  have callActual : (proofWorld img (.single g) svc).call "Nfa::step"
      [.ref 505 [],.ref 8 [parent,0,0],.char c] t = some (vec next,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_step,actual]
    rfl
  have r1 : t 1 = .ref 505 [] := by simp [t,at51,at50,beforeIndex,at49,Store.set,h.graphRef]
  have r2 : t 85 = .ref 8 [parent,0,0] := by simp [t,at51,Store.set]
  have r3 : t 72 = .char c := by simp [t,at51,at50,beforeIndex,at49,Store.set,h.letter]
  change advance (proofWorld img (.single g) svc) singleCode[51] t = some (52,t.set 84 (vec next))
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    r1,r2,r3,callActual]

end RegexRel.OneReader.RelationSearch
