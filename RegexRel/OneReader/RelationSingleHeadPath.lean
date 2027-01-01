import RegexRel.OneReader.RelationSinglePop

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (queuePop)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

structure SingleHeadFrame (g : Nfa) (st : State (.single g)) (svc : Services) (deadline : Nat)
    (log : List Val) (s : Store) : Prop where
  model : stateMatches g st s
  began : s 3 = .nat (svc.now 0)
  duration : s 4 = .nat deadline
  clock : s cursorSlot = .nat (st.observations+1)
  history : s clockSlot = .node "Clock" log

def observedHead (st : State (.single g)) (ids : List Nat) : State (.single g) :=
  {st with store := {st.store with queue := ids},observations := st.observations+1}

def headObservation (svc : Services) (st : State (.single g)) : Nat :=
  svc.now (st.observations+1) - svc.now 0

theorem emptyHead_path {img g svc st deadline log s}
    (h : SingleHeadFrame g st svc deadline log s) (empty : st.store.queue = []) :
    Reaches (proofWorld img (.single g) svc) singleCode [10,11,65] s
      (fun t => stateMatches g st t ∧ t cursorSlot = s cursorSlot ∧ t clockSlot = s clockSlot) := by
  have q : s 17 = queue [] := by rw [← empty]; exact h.model.2.2.1
  let t := poppedFrame s []
  have returned : t 20 = .node "None" [] := by simp [t,poppedFrame,Store.set]
  apply Reaches.step rfl (pop10 q)
  apply Reaches.step rfl (popBranch11_empty returned)
  apply Reaches.stop
  obtain ⟨hn,hk,hq,hgen⟩ := h.model
  simp [t,poppedFrame,stateMatches,Store.set,hn,hk,hq,hgen,cursorSlot,clockSlot]

theorem poppedHead_path {img g svc st deadline log s id ids}
    (h : SingleHeadFrame g st svc deadline log s)
    (queueEq : st.store.queue = id::ids)
    (monotone : svc.now 0 ≤ svc.now (st.observations+1)) :
    Reaches (proofWorld img (.single g) svc) singleCode
      [10,11,12,13,14,if deadline ≤ headObservation svc st then 15 else 17] s
      (fun t => SingleHeadFrame g (observedHead st ids) svc deadline
        (log++[.node "Elapsed" [.nat (svc.now 0),.nat (svc.now (st.observations+1)),.nat (headObservation svc st)]]) t ∧
        t 23 = .nat id) := by
  let p := poppedFrame s (id::ids)
  let z := p.set 22 (.nat 1)
  let e := elapsedHead z id (st.observations+1) (svc.now 0) (svc.now (st.observations+1)) log
  let t := deadlineHead e (headObservation svc st) deadline
  have q : s 17 = queue (id::ids) := by rw [← queueEq]; exact h.model.2.2.1
  have popped : p 20 = .node "Some" [.nat id] := by simp [p,poppedFrame,Store.set]
  have zp : z 20 = .node "Some" [.nat id] := by simp [z,Store.set,popped]
  have zb : z 3 = .nat (svc.now 0) := by simp [z,p,poppedFrame,Store.set,h.began]
  have zc : z cursorSlot = .nat (st.observations+1) := by simp [z,p,poppedFrame,Store.set,cursorSlot,show s 500 = .nat (st.observations+1) from h.clock]
  have zl : z clockSlot = .node "Clock" log := by simp [z,p,poppedFrame,Store.set,clockSlot,show s 501 = .node "Clock" log from h.history]
  have ed : e 26 = .nat (headObservation svc st) := by simp [e,elapsedHead,Store.set,headObservation]
  have e4 : e 4 = .nat deadline := by simp [e,z,p,poppedFrame,elapsedHead,Store.set,cursorSlot,clockSlot,h.duration]
  have tb : t 24 = .bool (decide (deadline ≤ headObservation svc st)) := by simp [t,deadlineHead,Store.set]
  have post : SingleHeadFrame g (observedHead st ids) svc deadline
        (log++[.node "Elapsed" [.nat (svc.now 0),.nat (svc.now (st.observations+1)),.nat (headObservation svc st)]]) t ∧
        t 23 = .nat id := by
    obtain ⟨hn,hk,hq,hgen⟩ := h.model
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp [t,e,z,p,deadlineHead,headObservation,elapsedHead,poppedFrame,Store.set,stateMatches,observedHead,
        actualNodes,RelationActualNodes.nodesVal,hn,hk,hq,hgen,h.began,h.duration,cursorSlot,clockSlot]
  apply Reaches.step rfl (pop10 q)
  apply Reaches.step rfl (popBranch11_cons popped)
  apply Reaches.step rfl (elapsed12 zp zb zc zl monotone)
  apply Reaches.step rfl (deadline13 ed e4)
  have br := deadline14 (img:=img) (g:=g) (svc:=svc) tb
  have br' : advance (proofWorld img (.single g) svc) singleCode[14] t =
      some (if deadline ≤ headObservation svc st then 15 else 17,t) := by
    by_cases h : deadline ≤ headObservation svc st <;> simpa only [h,decide_true,decide_false,if_true,if_false,Bool.true_eq, Bool.false_eq_true] using br
  exact Reaches.step rfl br' (Reaches.stop post)

end RegexRel.OneReader.RelationSearch
