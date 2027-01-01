import RegexRel.OneReader.RelationSingleDrive
import RegexRel.OneReader.RelationSingleInitModel
import RegexRel.OneReader.MatchPathRun

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key Valid)
open RustNfaArena
open RustSearchInit (State initSearch rootStore initialize_contract cap_reserves)
open RustSearchStorage (forCap)
open RustSearchExpand (Ready)
open RustSearchDriver (Report)
open RelationAlphabet (checkedServices AddressOK representativeGate)
open RelationSearchCapture (singleCode)
open TimedWorker (NfaChecks graphReserve)
open MatchSizeBuilderCalls (run_resume)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem Between.returns {w code p q s P Q} (path : Between w code p q s P)
    (finish : ∀ t, P t → Returns w code q t Q) : Returns w code p s Q := by
  obtain ⟨middle,t,followed,post⟩ := path
  obtain ⟨fuel,u,h,ran⟩ := finish t post
  refine ⟨middle.length+1+fuel,u,h,fun k => ?_⟩
  rw [Nat.add_assoc,run_resume middle p q (fuel+k) followed]
  exact ran k

theorem singleInit_ready {g cap key} (valid : NfaWF (graphReserve g) g)
    (positive : 0 < cap)
    (initialized : initSearch (tightSide g valid) cap (forCap cap) = some (singleRootState g key)) :
    Ready (tightSide g valid) cap (singleRootState g key) := by
  obtain ⟨other,st,ran,store,fit,wf,_,_,parents,edges,_,gen,obs⟩ :=
    initialize_contract (query:=.single g) (tightSide g valid) cap (forCap cap) positive (cap_reserves cap positive)
  rw [initialized] at ran
  cases ran
  refine ⟨wf,parents,edges,?_,?_⟩ <;> simp [singleRootState,rootStore]

/-- Entry and all FIFO/search iterations of the original singleton body,
up to its precise native terminal continuation; no intermediate source
state or control outcome is hypothesized. -/
theorem singleRun_boundary {img g svc address cap ms a rest b}
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (outerGate : RelationOutgoing.outer.check img = true)
    (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (repGate : representativeGate img = true) (ok : AddressOK address)
    (monotone : ∀ i, svc.now 0 ≤ svc.now i)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (fanout wordLimit : Nat) (wordFits : wordLimit < 2^64) (budget : cap * fanout ≤ wordLimit)
    (width : ∀ (key : Key (.single g)) labels, Valid (.single g) key →
      RustSearchExpand.outgoing (.single g) key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout)
    (report : Report (.single g))
    (model : SourceRelation.Search.run (tightSide g valid) cap (ms*1000000) (singleObservation svc) = some report) :
    Between (proofWorld img (.single g) (checkedServices img address svc)) singleCode 0 (singleStopPC report.reason)
      (initial (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)))
      (SingleTerminal g (checkedServices img address svc) cap (ms*1000000) a (.nat ms::rest) report) := by
  let sv := checkedServices img address svc
  obtain ⟨key,initialized,root⟩ := singleInit_model (svc:=sv) checks valid cg gate positive bsvc adm
  have ready := singleInit_ready valid positive initialized
  have drive : SourceRelation.Search.drive (tightSide g valid) cap (ms*1000000)
      (singleObservation svc) cap (singleRootState g key) = some report := by
    rw [SourceRelation.Search.run_exact _ _ _ _ positive,RustSearchDriver.run,initialized] at model
    exact (SourceRelation.Search.drive_exact _ _ _ _ _ _ (singleReady_live ready)).trans model
  have path : Between (proofWorld img (.single g) sv) singleCode 0 10
      (initial (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)))
      (SingleCommon g (singleRootState g key) sv cap (ms*1000000) a (.nat ms::rest)) := by
    refine ⟨[1,2,3,4,5,76,77,6,7,8,9],root.post ?_⟩
    intro t h
    exact ⟨h.state,h.graphRef,h.graph,h.configRef,h.config,h.started,h.duration,h.cursor,
      ⟨_,h.clockLog⟩,⟨_,h.dropLog⟩⟩
  exact path.then (fun t h => singleDrive_exact (img:=img) (svc:=svc) checks valid gate cg outerGate innerGate leaf repGate ok
    (tightSide g valid) rfl monotone fanout wordLimit wordFits width cap (singleRootState g key) t report
    h ready (by simpa [singleRootState] using budget) drive)

end RegexRel.OneReader.RelationSearch
