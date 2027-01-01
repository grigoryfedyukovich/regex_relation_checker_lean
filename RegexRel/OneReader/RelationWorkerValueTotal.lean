import RegexRel.OneReader.RelationWorkerValueGate
import RegexRel.OneReader.RelationDispatchProductWorkerExact

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch RustNfaArena
open RustSearchMachine (Query)
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem workerValue_single_total {img g svc address cap ms a rest b}
    (gate : workerValueGate img (.single g) = true) (ok : RelationAlphabet.AddressOK address)
    (valid : NfaWF (graphReserve g) g)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now i ≤ svc.now (i+1))
    (bound : cap*RustSearchResources.fanout (.single g) < 2^64)
    (enough : 4*cap+4 ≤ svc.reconstructFuel) :
    ∃ report : Report (.single g), ∃ fuel journal,
      SourceRelation.Search.run (query:=.single g) (tightSide g valid) cap (ms*1000000)
        (singleObservation svc) = some report ∧
      ∀ k, workerValueRun img svc address (fuel+k) (.single g)
        (.node "Config" (a::.nat cap::.nat ms::rest)) =
          some (BaseReport.outcomeValue (singleTerminalRaw (tightSide g valid) svc report),journal) := by
  obtain ⟨bodyGate,compiled,alpha,language⟩ := workerValue_single_gates gate
  obtain ⟨report,fuel,journal,model,ran⟩ := single_worker_total (a:=a) (rest:=rest) bodyGate compiled alpha ok language
    valid positive bsvc adm mono bound enough
  exact ⟨report,fuel,journal,model,fun k => (workerValueRun_exact gate).trans (ran k)⟩

theorem workerValue_product_total {img q l r svc address cap ms a rest b}
    (gate : workerValueGate img (.product q l r) = true) (ok : RelationAlphabet.AddressOK address)
    (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now i ≤ svc.now (i+1))
    (bound : cap*RustSearchResources.fanout (.product q l r) < 2^64)
    (enough : 4*cap+4 ≤ svc.reconstructFuel) :
    ∃ report : Report (.product q l r), ∃ fuel journal,
      SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv) cap (ms*1000000)
        (productObservation svc) = some report ∧
      ∀ k, workerValueRun img svc address (fuel+k) (.product q l r)
        (.node "Config" (a::.nat cap::.nat ms::rest)) =
          some (BaseReport.outcomeValue (productTerminalRaw (tightSide l lv,tightSide r rv) svc report),journal) := by
  obtain ⟨bodyGate,compiled,alpha⟩ := workerValue_product_gates gate
  obtain ⟨report,fuel,journal,model,ran⟩ := product_worker_total (a:=a) (rest:=rest) bodyGate compiled alpha ok
    lv rv positive bsvc adm mono bound enough
  exact ⟨report,fuel,journal,model,fun k => (workerValueRun_exact gate).trans (ran k)⟩

end RegexRel.OneReader.RelationDispatch
