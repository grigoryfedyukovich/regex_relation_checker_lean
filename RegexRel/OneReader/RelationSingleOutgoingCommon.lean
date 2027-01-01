import RegexRel.OneReader.RelationSingleHeadCommon
import RegexRel.OneReader.RelationSingleOutgoingPath

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchStorage (Node nodeAt)
open RustAstAdapter (CheckedSet)
open RelationSearchCapture (singleCode)
open RelationAlphabet (checkedServices AddressOK representativeGate)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem outgoing_common {img g svc s st id address cap deadline a cfgRest}
    (outerGate : RelationOutgoing.outer.check img = true)
    (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (repGate : representativeGate img = true) (ok : AddressOK address)
    (resources : Resources) (wf : NfaWF resources g)
    (h : SingleCommon g st (checkedServices img address svc) cap deadline a cfgRest s)
    (i : s 23 = .nat id)
    (n : Node (.single g)) (found : nodeAt st.store id = some n)
    (labels : List CheckedSet) (out : RustNfaOutgoing.outgoing g n.key = some labels) :
    Between (proofWorld img (.single g) (checkedServices img address svc)) singleCode 31 39 s
      (SingleExpandFrame g st (checkedServices img address svc) cap deadline id a cfgRest (RustSearchExpand.representatives labels)) := by
  have p := outgoing_path (svc:=svc) outerGate innerGate leaf repGate ok resources wf h.state.1 i h.graphRef h.graph n found labels out
  refine ⟨[32,33,34,35,36,37,38],p.post ?_⟩
  intro t eq
  subst t
  obtain ⟨hn,hk,hq,hgen⟩ := h.state
  obtain ⟨cl,clok⟩ := h.clockLog
  obtain ⟨dl,dlok⟩ := h.dropLog
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨dl,?_⟩⟩,?_,?_⟩ <;>
    simp [preparedReps,outgoingIndex,outgoingKey,outgoingRef,Store.set,stateMatches,hn,hk,hq,hgen,i,
      h.graphRef,h.graph,h.configRef,h.config,h.started,h.deadlineValue,
      cursorSlot,clockSlot,dropSlot,show s 500 = _ from h.cursor,
      show s 501 = _ from clok,show s 502 = _ from dlok,representativeValues,charsValue]
end RegexRel.OneReader.RelationSearch
