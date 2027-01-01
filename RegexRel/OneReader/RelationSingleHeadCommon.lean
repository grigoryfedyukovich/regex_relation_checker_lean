import RegexRel.OneReader.RelationSingleExpandFrame
import RegexRel.OneReader.RelationSingleHeadPath
import RegexRel.OneReader.RelationSingleAccept

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
open TimedWorker (NfaChecks)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem emptyHead_common {img g svc st cap deadline a cfgRest s}
    (h : SingleCommon g st svc cap deadline a cfgRest s) (empty : st.store.queue = []) :
    Between (proofWorld img (.single g) svc) singleCode 10 65 s
      (SingleCommon g st svc cap deadline a cfgRest) := by
  have q : s 17 = queue [] := by rw [← empty]; exact h.state.2.2.1
  let t := poppedFrame s []
  have returned : t 20 = .node "None" [] := by simp [t,poppedFrame,Store.set]
  refine ⟨[11],?_⟩
  apply Reaches.step rfl (pop10 q)
  apply Reaches.step rfl (popBranch11_empty returned)
  apply Reaches.stop
  obtain ⟨hn,hk,hq,hgen⟩ := h.state
  obtain ⟨cl,clok⟩ := h.clockLog
  obtain ⟨dl,dlok⟩ := h.dropLog
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨dl,?_⟩⟩ <;>
    simp [t,poppedFrame,stateMatches,Store.set,hn,hk,hq,hgen,cursorSlot,clockSlot,dropSlot,
      h.graphRef,h.graph,h.configRef,h.config,h.started,h.deadlineValue,
      show s 500 = .nat (st.observations+1) from h.cursor,
      show s 501 = .node "Clock" cl from clok,show s 502 = .node "Drops" dl from dlok]

theorem poppedHead_common {img g svc st cap deadline a cfgRest log s id ids}
    (h : SingleCommon g st svc cap deadline a cfgRest s)
    (history : s clockSlot = .node "Clock" log)
    (queueEq : st.store.queue = id::ids)
    (monotone : svc.now 0 ≤ svc.now (st.observations+1)) :
    Between (proofWorld img (.single g) svc) singleCode 10 (if deadline ≤ headObservation svc st then 15 else 17) s
      (fun t => SingleCommon g (observedHead st ids) svc cap deadline a cfgRest t ∧
        t 23 = .nat id) := by
  let p := poppedFrame s (id::ids)
  let z := p.set 22 (.nat 1)
  let e := elapsedHead z id (st.observations+1) (svc.now 0) (svc.now (st.observations+1)) log
  let t := deadlineHead e (headObservation svc st) deadline
  have q : s 17 = queue (id::ids) := by rw [← queueEq]; exact h.state.2.2.1
  have popped : p 20 = .node "Some" [.nat id] := by simp [p,poppedFrame,Store.set]
  have zp : z 20 = .node "Some" [.nat id] := by simp [z,Store.set,popped]
  have zb : z 3 = .nat (svc.now 0) := by simp [z,p,poppedFrame,Store.set,h.started]
  have zc : z cursorSlot = .nat (st.observations+1) := by simp [z,p,poppedFrame,Store.set,cursorSlot,show s 500 = .nat (st.observations+1) from h.cursor]
  have zl : z clockSlot = .node "Clock" log := by simp [z,p,poppedFrame,Store.set,clockSlot,show s 501 = .node "Clock" log from history]
  have ed : e 26 = .nat (headObservation svc st) := by simp [e,elapsedHead,Store.set,headObservation]
  have e4 : e 4 = .nat deadline := by simp [e,z,p,poppedFrame,elapsedHead,Store.set,cursorSlot,clockSlot,h.deadlineValue]
  have tb : t 24 = .bool (decide (deadline ≤ headObservation svc st)) := by simp [t,deadlineHead,Store.set]
  have post : SingleCommon g (observedHead st ids) svc cap deadline a cfgRest t ∧
        t 23 = .nat id := by
    obtain ⟨hn,hk,hq,hgen⟩ := h.state
    obtain ⟨dl,dlok⟩ := h.dropLog
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨log++[.node "Elapsed" [.nat (svc.now 0),.nat (svc.now (st.observations+1)),.nat (headObservation svc st)]],?_⟩,⟨dl,?_⟩⟩,?_⟩ <;>
      simp [t,e,z,p,deadlineHead,headObservation,elapsedHead,poppedFrame,Store.set,stateMatches,observedHead,
        actualNodes,RelationActualNodes.nodesVal,hn,hk,hq,hgen,h.started,h.deadlineValue,cursorSlot,clockSlot,dropSlot,
        h.graphRef,h.graph,h.configRef,h.config,show s 502 = .node "Drops" dl from dlok]
  refine ⟨[11,12,13,14],?_⟩
  apply Reaches.step rfl (pop10 q)
  apply Reaches.step rfl (popBranch11_cons popped)
  apply Reaches.step rfl (elapsed12 zp zb zc zl monotone)
  apply Reaches.step rfl (deadline13 ed e4)
  have br := deadline14 (img:=img) (g:=g) (svc:=svc) tb
  have br' : advance (proofWorld img (.single g) svc) singleCode[14] t =
      some (if deadline ≤ headObservation svc st then 15 else 17,t) := by
    by_cases h : deadline ≤ headObservation svc st <;> simpa only [h,decide_true,decide_false,if_true,if_false,Bool.true_eq, Bool.false_eq_true] using br
  exact Reaches.step rfl br' (Reaches.stop post)

theorem headAccept_common {img g svc s st id cap deadline a cfgRest}
    (hm : SingleCommon g st svc cap deadline a cfgRest s) (i : s 23 = .nat id)
    (n : Node (.single g)) (found : nodeAt st.store id = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (checks : NfaChecks img) (b : Bool) (accepts : RustNfaSubset.accepting g n.key = some b) :
    Between (proofWorld img (.single g) svc) singleCode 17 (if b then 21 else 31) s
      (fun t => SingleCommon g st svc cap deadline a cfgRest t ∧ t 23 = .nat id) := by
  have h := hm.state.1
  have r := hm.graphRef
  have v := hm.graph
  let u := headIndex s id
  let t := headKey u id
  have u36 : u 36 = .ref 8 [id] := by simp [u,headIndex,Store.set]
  have t8 : t 8 = actualNodes (.single g) st.store := by simp [t,u,headKey,headIndex,Store.set,h]
  have t34 : t 34 = .ref 8 [id,0,0] := by simp [t,headKey,Store.set]
  have t1 : t 1 = .ref 505 [] := by simp [t,u,headKey,headIndex,Store.set,r]
  have tg : t 505 = BuilderEntry.encodeNfa g := by simp [t,u,headKey,headIndex,Store.set,v]
  have t23 : t 23 = .nat id := by simp [t,u,headKey,headIndex,Store.set,i]
  refine ⟨[18,19,20],?_⟩
  apply Reaches.step rfl (headIndex17 h i n found)
  apply Reaches.step rfl (headKey18 u36)
  apply Reaches.step rfl (headAccept19 t8 t34 t1 tg n found canonical checks b accepts)
  have tag : (t.set 33 (.bool b)) 33 = .bool b := by simp [Store.set]
  apply Reaches.step rfl (acceptBranch20 tag)
  apply Reaches.stop
  obtain ⟨hn,hk,hq,hgen⟩ := hm.state
  obtain ⟨cl,clok⟩ := hm.clockLog
  obtain ⟨dl,dlok⟩ := hm.dropLog
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨dl,?_⟩⟩,?_⟩ <;>
    simp [t,u,headKey,headIndex,Store.set,stateMatches,hn,hk,hq,hgen,i,cursorSlot,clockSlot,dropSlot,
      hm.graphRef,hm.graph,hm.configRef,hm.config,hm.started,hm.deadlineValue,
      show s 500 = .nat (st.observations+1) from hm.cursor,
      show s 501 = .node "Clock" cl from clok,show s 502 = .node "Drops" dl from dlok]


end RegexRel.OneReader.RelationSearch
