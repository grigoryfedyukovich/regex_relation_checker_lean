import RegexRel.OneReader.RelationDispatchProductHeadCommon
import RegexRel.OneReader.RelationDispatchProductOutgoing

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open RustAstAdapter (CheckedSet)
open TimedWorker (NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-- From the actual bad-node false branch into the exact representative
iterator, preserving every common owner and the full BFS state. -/
theorem product_outgoing_between {img q l r svc st cap deadline a cfgRest s id address}
    (h : ProductCommon q l r st (RelationAlphabet.checkedServices img address svc) cap deadline a cfgRest s)
    (popped : s 26 = .nat id)
    (n : Node (.product q l r)) (found : nodeAt st.store id = some n)
    (outer : RelationOutgoing.outer.check img = true)
    (inner : RelationOutgoing.inner.check img = true) (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (gate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (lw : NfaWF (TimedWorker.graphReserve l) l) (rw : NfaWF (TimedWorker.graphReserve r) r)
    (labelsL labelsR : List CheckedSet)
    (outL : RustNfaOutgoing.outgoing l n.key.1 = some labelsL) (outR : RustNfaOutgoing.outgoing r n.key.2 = some labelsR) :
    Between (proofWorld img (.product q l r) (RelationAlphabet.checkedServices img address svc)) productCode 36 48 s
      (ProductExpandFrame q l r st (RelationAlphabet.checkedServices img address svc) cap deadline id a cfgRest
        (RustSearchExpand.representatives (labelsL++labelsR))) := by
  have reached := product_expansion_entry (svc:=svc) (product_common_accept_frame h popped) h.state n found
    outer inner leaf gate ok lw rw labelsL labelsR outL outR
  refine ⟨[37,38,39,40,41,42,43,44,45,46,47],reached.post ?_⟩
  intro t eq
  obtain ⟨eq,state,charv⟩ := eq
  subst t
  obtain ⟨cl,cj⟩ := h.clockLog
  obtain ⟨dl,dj⟩ := h.dropLog
  refine ⟨⟨state,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨dl,?_⟩⟩,?_,charv⟩ <;>
    simp [pOut48,pOut47,pOut46,pOut45,pOut44,pOut43,pOut42,pOut41,pOut40,pOutPrep39,pOut39,pOut38,pOut37,pOutPrep36,
      Store.set,cursorSlot,clockSlot,dropSlot,h.query,h.leftRef,h.rightRef,h.configRef,
      h.leftGraph,h.rightGraph,h.config,h.started,h.deadlineValue,popped,
      show s 500 = .nat (st.observations+1) from h.cursor,
      show s 501 = .node "Clock" cl from cj,show s 502 = .node "Drops" dl from dj]

end RegexRel.OneReader.RelationSearch
