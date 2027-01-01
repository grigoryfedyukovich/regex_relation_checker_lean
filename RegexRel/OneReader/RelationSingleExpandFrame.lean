import RegexRel.OneReader.RelationSingleIterator
import RegexRel.OneReader.RelationSingleAttemptPreserve
import RegexRel.OneReader.MatchFrontendSplice

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
open MatchSizeBuilderCalls (follow follow_splice)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- Existence of an actually followed path between the indicated original PCs.
Composition uses the actual reached store; no control or branch oracle. -/
def Between (w : World) (code : List Code) (p q : Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ middle, Reaches w code (p::middle++[q]) s P

theorem Between.then {w code p q r s P Q} (a : Between w code p q s P)
    (b : ∀ t, P t → Between w code q r t Q) : Between w code p r s Q := by
  obtain ⟨m,t,ran,h⟩ := a
  obtain ⟨n,u,more,j⟩ := b t h
  refine ⟨m++q::n,u,?_,j⟩
  rw [show (p::(m++q::n)++[r]) = ((p::m) ++ (q::n++[r])) by simp [List.append_assoc]]
  change follow w code ((p::m) ++ q::(n++[r])) s = some u
  rw [follow_splice w code (p::m) q (n++[r]) s]
  change (follow w code (p::m++[q]) s).bind (follow w code (q::n++[r])) = _
  rw [ran]
  exact more

theorem Between.post {w code p q s P Q} (a : Between w code p q s P)
    (b : ∀ t, P t → Q t) : Between w code p q s Q := by
  obtain ⟨m,h⟩ := a
  exact ⟨m,h.post b⟩

structure SingleCommon (g : Nfa) (st : State (.single g)) (svc : Services)
    (cap deadline : Nat) (a : Val) (cfgRest : List Val) (s : Store) : Prop where
  state : stateMatches g st s
  graphRef : s 1 = .ref 505 []
  graph : s 505 = BuilderEntry.encodeNfa g
  configRef : s 2 = .ref 507 []
  config : s 507 = .node "Config" (a :: .nat cap :: cfgRest)
  started : s 3 = .nat (svc.now 0)
  deadlineValue : s 4 = .nat deadline
  cursor : s cursorSlot = .nat (st.observations+1)
  clockLog : ∃ log, s clockSlot = .node "Clock" log
  dropLog : ∃ log, s dropSlot = .node "Drops" log

structure SingleExpandFrame (g : Nfa) (st : State (.single g)) (svc : Services)
    (cap deadline parent : Nat) (a : Val) (cfgRest : List Val) (letters : List Scalar) (s : Store) : Prop where
  common : SingleCommon g st svc cap deadline a cfgRest s
  popped : s 23 = .nat parent
  chars : s 68 = charsValue (letters.map RustDebugChar.toChar)

def singleObservation (svc : Services) (i : Nat) : Nat :=
  svc.now (i+1) - svc.now 0

theorem commonAttempt {g svc st cap deadline a cfgRest s t}
    (h : SingleCommon g st svc cap deadline a cfgRest s)
    (o : RustSearchSuccessor.Attempt (.single g))
    (obs : (attemptState o).observations = st.observations)
    (state : stateMatches g (attemptState o) t)
    (keep : stableAttempt s t) (drop : ∃ log, t dropSlot = .node "Drops" log) :
    SingleCommon g (attemptState o) svc cap deadline a cfgRest t := by
  obtain ⟨r,gval,cr,cv,b,d,p,l,c,i,j⟩ := keep
  refine ⟨state,r.trans h.graphRef,gval.trans h.graph,cr.trans h.configRef,cv.trans h.config,
    b.trans h.started,d.trans h.deadlineValue,?_,?_,drop⟩
  · rw [i,h.cursor,obs]
  · obtain ⟨log,eq⟩ := h.clockLog
    exact ⟨log,j.trans eq⟩

theorem expandEmpty {img g svc st cap deadline parent a cfgRest s}
    (h : SingleExpandFrame g st svc cap deadline parent a cfgRest [] s) :
    Between (proofWorld img (.single g) svc) singleCode 39 10 s
      (SingleCommon g st svc cap deadline a cfgRest) := by
  let t40 := nextChars s []
  let t43 := t40.set 71 (.nat 0)
  obtain ⟨log,dl⟩ := h.common.dropLog
  let t64 := iterDrop t43 68 (charsValue []) log
  let t10 := iterDrop t64 58 (s 58) (log++[.node "Drop" [.ref 68 [],charsValue []]])
  have h69 : t40 69 = .node "None" [] := by simp [t40,nextChars,Store.set]
  have h68 : t43 68 = charsValue [] := by simp [t43,t40,nextChars,Store.set,h.chars]
  have j43 : t43 dropSlot = .node "Drops" log := by simp [t43,t40,nextChars,Store.set,dropSlot,show s 502 = .node "Drops" log from dl]
  have h58 : t64 58 = s 58 := by simp [t64,t43,t40,iterDrop,nextChars,Store.set,dropSlot]
  have j64 : t64 dropSlot = .node "Drops" (log++[.node "Drop" [.ref 68 [],charsValue []]]) := by simp [t64,iterDrop,Store.set,dropSlot]
  have post : SingleCommon g st svc cap deadline a cfgRest t10 := by
    obtain ⟨hn,hk,hq,hgen⟩ := h.common.state
    obtain ⟨cl,clok⟩ := h.common.clockLog
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨(log++[.node "Drop" [.ref 68 [],charsValue []]])++[.node "Drop" [.ref 58 [],s 58]],?_⟩⟩ <;>
      simp [t10,t64,t43,t40,iterDrop,nextChars,Store.set,cursorSlot,clockSlot,dropSlot,stateMatches,
        hn,hk,hq,hgen,h.common.graphRef,h.common.graph,h.common.configRef,h.common.config,
        h.common.started,h.common.deadlineValue,show s 500 = .nat (st.observations+1) from h.common.cursor,
        show s 501 = .node "Clock" cl from clok]
  refine ⟨[40,43,64],?_⟩
  apply Reaches.step rfl (iter39 h.chars)
  apply Reaches.step rfl (iterBranch40_none h69)
  apply Reaches.step rfl (iterDrop43 h68 j43)
  apply Reaches.step rfl (iterDrop64 h58 j64)
  exact Reaches.stop post

end RegexRel.OneReader.RelationSearch
