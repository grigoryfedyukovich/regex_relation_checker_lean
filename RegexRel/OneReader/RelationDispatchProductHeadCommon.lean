import RegexRel.OneReader.RelationDispatchProductHeadExact
import RegexRel.OneReader.RelationDispatchProductExpandFrame

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open TimedWorker (NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def productObservedHead (st : State (.product q l r)) (rest : List Nat) : State (.product q l r) :=
  RustSearchExpand.poll {st with store := {st.store with queue := rest}}

theorem product_empty_head {img q l r svc st cap deadline a cfgRest s}
    (h : ProductCommon q l r st svc cap deadline a cfgRest s)
    (empty : st.store.queue = []) :
    Between (proofWorld img (.product q l r) svc) productCode 11 77 s
      (ProductCommon q l r st svc cap deadline a cfgRest) := by
  have fifo : s 20 = queue [] := by rw [← empty]; exact h.state.2.2.1
  refine ⟨[12],?_⟩
  apply Reaches.step rfl (product_pop11_nil fifo)
  have nonev : pPopNil s 23 = .node "None" [] := by simp [pPopNil,Store.set]
  apply Reaches.step rfl (product_pop12_nil nonev)
  apply Reaches.stop
  obtain ⟨hn,hk,hq,hgen⟩ := h.state
  obtain ⟨cl,j⟩ := h.clockLog
  obtain ⟨dl,d⟩ := h.dropLog
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨dl,?_⟩⟩ <;>
    simp [pPopNil,pPopFrame,Store.set,pStateMatches,cursorSlot,clockSlot,dropSlot,
      hn,hk,hq,hgen,h.query,h.leftRef,h.rightRef,h.configRef,h.leftGraph,h.rightGraph,h.config,
      h.started,h.deadlineValue,show s 500 = .nat (st.observations+1) from h.cursor,
      show s 501 = .node "Clock" cl from j,show s 502 = .node "Drops" dl from d]

theorem product_popped_head {img q l r svc st cap deadline a cfgRest s id rest}
    (h : ProductCommon q l r st svc cap deadline a cfgRest s)
    (queueEq : st.store.queue = id::rest)
    (monotone : svc.now 0 ≤ svc.now (st.observations+1)) :
    Between (proofWorld img (.product q l r) svc) productCode 11
      (if deadline ≤ productObservation svc st.observations then 16 else 18) s
      (fun t => ProductCommon q l r (productObservedHead st rest) svc cap deadline a cfgRest t ∧
        t 26 = .nat id) := by
  obtain ⟨log,j⟩ := h.clockLog
  have ran := product_head_poll_exact (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc)
    h.state queueEq h.started h.deadlineValue h.cursor j monotone
  refine ⟨[12,13,14,15], ran.post ?_⟩
  intro t eq
  subst t
  obtain ⟨hn,hk,hq,hgen⟩ := h.state
  obtain ⟨dl,d⟩ := h.dropLog
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_, ?_,
      ⟨log++[.node "Elapsed" [.nat (svc.now 0),.nat (svc.now (st.observations+1)),.nat (productObservation svc st.observations)]],?_⟩,
      ⟨dl,?_⟩⟩,?_⟩ <;>
    simp [pHeadPolled,pGe15,pGePrepared,pElapsed14,pClocked,pPollPrepared,pPopCons,pPopFrame,Store.set,
      pStateMatches,productObservedHead,RustSearchExpand.poll,cursorSlot,clockSlot,dropSlot,productObservation,
      hn,hk,hq,hgen,h.query,h.leftRef,h.rightRef,h.configRef,h.leftGraph,h.rightGraph,h.config,
      h.started,h.deadlineValue,show s 502 = .node "Drops" dl from d]
  rfl

theorem product_common_accept_frame {q l r st svc cap deadline a cfgRest s id}
    (h : ProductCommon q l r st svc cap deadline a cfgRest s) (popped : s 26 = .nat id) :
    ProductAcceptFrame q l r st id s :=
  ⟨h.query,h.leftRef,h.rightRef,h.leftGraph,h.rightGraph,h.state.1,popped⟩

theorem product_accept_between {img q l r svc st cap deadline a cfgRest s id}
    (h : ProductCommon q l r st svc cap deadline a cfgRest s) (popped : s 26 = .nat id)
    (checks : NfaChecks img) (gate : RelationClassifier.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store id = some n)
    (lc : RustNfaSubset.Canonical l.states.length n.key.1)
    (rc : RustNfaSubset.Canonical r.states.length n.key.2)
    (matched : Bool) (bad : RustSearchMachine.queryBad (.product q l r) n.key = some matched) :
    Between (proofWorld img (.product q l r) svc) productCode 18 (if matched then 26 else 36) s
      (fun t => ProductCommon q l r st svc cap deadline a cfgRest t ∧
        t 26 = .nat id ∧ ∃ al ar, RustNfaSubset.accepting l n.key.1 = some al ∧
          RustNfaSubset.accepting r n.key.2 = some ar ∧
          t 46 = RelationClassifier.optValue (RelationClassifier.label q al ar) ∧
          (RelationClassifier.label q al ar).isSome = matched) := by
  have reached := product_head_accept_exact (img:=img) (svc:=svc) (product_common_accept_frame h popped)
    h.state checks gate n found lc rc matched bad
  refine ⟨[19,20,21,22,23,24,25],reached.post ?_⟩
  intro t eq
  obtain ⟨al,ar,hl,hr,eq,hm⟩ := eq
  subst t
  obtain ⟨hn,hk,hq,hgen⟩ := h.state
  obtain ⟨cl,cj⟩ := h.clockLog
  obtain ⟨dl,dj⟩ := h.dropLog
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨dl,?_⟩⟩,?_,al,ar,hl,hr,?_,?_⟩ <;>
    simp [pBadDone,pBad25,pBad24,pBad23,pBad22,pBadPrep21,pBad21,pBad20,pBad19,pBadPrep18,Store.set,
      pStateMatches,cursorSlot,clockSlot,dropSlot,hn,hk,hq,hgen,h.query,h.leftRef,h.rightRef,h.configRef,
      h.leftGraph,h.rightGraph,h.config,h.started,h.deadlineValue,popped,
      show s 500 = .nat (st.observations+1) from h.cursor,
      show s 501 = .node "Clock" cl from cj,show s 502 = .node "Drops" dl from dj,
      hm,RelationClassifier.label_bad]

end RegexRel.OneReader.RelationSearch
