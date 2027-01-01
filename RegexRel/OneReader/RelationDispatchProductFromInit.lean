import RegexRel.OneReader.RelationDispatchProductRootCommon
import RegexRel.OneReader.RelationDispatchProductDriver

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery Valid)
open RustNfaArena
open RustAstAdapter (CheckedSet)
open RustSearchDriver (Report)
open TimedWorker (NfaChecks graphReserve)
open RelationSearchCapture (productCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Product root and entire outer driver from native PC0, with actual
initialization and nested checked alphabet service. The independent
source run supplies no intermediate native return or control branch. -/
theorem productFromInit_exact {img q l r svc address cap ms a rest b}
    (checks : NfaChecks img) (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (keyGate : RelationKeys.gate img (.product q l r) = true)
    (cloneGate : (RelationKeys.cloneId (.product q l r)).body.check img = true)
    (classGate : RelationClassifier.check img = true)
    (outer : RelationOutgoing.outer.check img = true)
    (inner : RelationOutgoing.inner.check img = true) (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now 0 ≤ svc.now i)
    (fanout : Nat)
    (fanBound : ∀ (key : Key (.product q l r)) (labels : List CheckedSet),
      Valid (.product q l r) key → RustSearchExpand.outgoing (.product q l r) key = some labels →
        (RustSearchExpand.representatives labels).length ≤ fanout)
    (bound : cap*fanout < 2^64)
    (report : Report (.product q l r))
    (model : SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv)
      cap (ms*1000000) (productObservation svc) = some report) :
    Between (proofWorld img (.product q l r) (RelationAlphabet.checkedServices img address svc)) productCode 0
      (productDriverPC report.reason) (initial (.product q l r) (.node "Config" (a::.nat cap::.nat ms::rest)))
      (ProductDriverExit q l r (RelationAlphabet.checkedServices img address svc) (tightSide l lv,tightSide r rv) cap (ms*1000000) a (.nat ms::rest) report) := by
  let checked := RelationAlphabet.checkedServices img address svc
  obtain ⟨left,right,init,reached⟩ := productInit_model (svc:=checked) checks lv rv cloneGate keyGate positive bsvc adm
  obtain ⟨start,ready⟩ := product_root_start_ready positive init
  rw [SourceRelation.Search.run,start,Nat.max_eq_right positive] at model
  simp only [Option.bind_some,Bind.bind] at model
  have pre : Between (proofWorld img (.product q l r) checked) productCode 0 11
      (initial (.product q l r) (.node "Config" (a::.nat cap::.nat ms::rest)))
      (ProductCommon q l r (productRootState q l r (left,right)) checked cap (ms*1000000) a (.nat ms::rest)) :=
    ⟨[1,2,3,4,5,6,88,89,7,8,9,10],reached.post (fun _ h => product_root_common h)⟩
  apply pre.then
  intro t fr
  exact productDriver_exact checks lv rv keyGate cloneGate classGate outer inner leaf alphaGate ok
    (tightSide l lv,tightSide r rv) rfl rfl mono fanout fanBound cap
    (productRootState q l r (left,right)) t report fr ready (by simpa [productRootState] using bound) model

end RegexRel.OneReader.RelationSearch
