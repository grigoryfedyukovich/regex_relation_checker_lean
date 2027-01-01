import RegexRel.OneReader.RelationSingleRunBoundary
import RegexRel.RustSearchResources

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query)
open RustNfaArena
open RelationAlphabet (checkedServices AddressOK representativeGate)
open RelationSearchCapture (singleCode)
open TimedWorker (NfaChecks graphReserve)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

/-- The graph-derived fanout bound discharges the arbitrary outgoing-width
condition. The source engine's totality theorem chooses the report; it is
not a caller-supplied answer. The retained word/cap condition is the
admitted Rust machine-counter resource bound. -/
theorem singleRun_boundary_total {img g svc address cap ms a rest b}
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (outerGate : RelationOutgoing.outer.check img = true)
    (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (repGate : representativeGate img = true) (ok : AddressOK address)
    (monotone : ∀ i, svc.now 0 ≤ svc.now i)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (budget : cap * RustSearchResources.fanout (.single g) < 2^64) :
    ∃ report, SourceRelation.Search.run (tightSide g valid) cap (ms*1000000) (singleObservation svc) = some report ∧
      RustSearchDriver.StoreSafe (tightSide g valid) cap report ∧
      Between (proofWorld img (.single g) (checkedServices img address svc)) singleCode 0 (singleStopPC report.reason)
        (initial (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)))
        (SingleTerminal g (checkedServices img address svc) cap (ms*1000000) a (.nat ms::rest) report) := by
  let fanout := RustSearchResources.fanout (.single g)
  have bound : cap * fanout ≤ 2^64-1 := Nat.le_pred_of_lt budget
  obtain ⟨report,ran,safe⟩ :=
    RustSearchDriver.run_admitted (query:=.single g) (tightSide g valid) cap (ms*1000000) fanout (2^64-1)
      (singleObservation svc) positive bound (RustSearchResources.outgoing_bound (.single g))
  have model := (SourceRelation.Search.run_exact (query:=.single g) (tightSide g valid) cap (ms*1000000) (singleObservation svc) positive).trans ran
  exact ⟨report,model,safe,
    singleRun_boundary checks valid gate cg outerGate innerGate leaf repGate ok monotone positive bsvc adm fanout (2^64-1)
      (Nat.sub_lt (Nat.pow_pos (by decide : 0 < (2:Nat))) (by decide)) bound (RustSearchResources.outgoing_bound (.single g)) report model⟩

end RegexRel.OneReader.RelationSearch
