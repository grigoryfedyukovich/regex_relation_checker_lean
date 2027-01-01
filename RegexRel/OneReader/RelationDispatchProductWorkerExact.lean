import RegexRel.OneReader.RelationDispatchProductTerminal
import RegexRel.OneReader.RelationDispatchWorker

/-! Actual whole product worker result, from checked entry and source
run to original return. No result or intermediate service is assumed. -/
namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustSearchMachine (Query ProductQuery Key Valid)
open RustNfaArena
open RustAstAdapter (CheckedSet)
open RustSearchDriver (Report)
open TimedWorker (NfaChecks graphReserve)
open RelationSearchCapture (Kind productCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem product_worker_from_source {img q l r svc address cap ms a rest b}
    (gate : RelationSearch.gate img (.product q l r) = true)
    (body : Kind.product.body.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now 0 ≤ svc.now i) (monoExtract : ∀ i, svc.now i ≤ svc.now (i+1))
    (fanout : Nat)
    (fanBound : ∀ (key : Key (.product q l r)) (labels : List CheckedSet),
      Valid (.product q l r) key → RustSearchExpand.outgoing (.product q l r) key = some labels →
        (RustSearchExpand.representatives labels).length ≤ fanout)
    (bound : cap*fanout < 2^64)
    (report : Report (.product q l r))
    (enough : 4*report.after.store.nodes.length+4 ≤ svc.reconstructFuel)
    (model : SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv)
      cap (ms*1000000) (productObservation svc) = some report) :
    ∃ fuel journal, ∀ k, workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k)
      (.product q l r) (.node "Config" (a::.nat cap::.nat ms::rest)) =
        some (BaseReport.outcomeValue (productTerminalRaw (tightSide l lv,tightSide r rv) svc report),journal) := by
  have all := gate
  simp only [RelationSearch.gate,Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨⟨⟨_,keys⟩,nfa⟩,out⟩,reconstruct⟩,classifier⟩,stopped⟩ := all
  have clone : (RelationKeys.cloneId (.product q l r)).body.check img = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keys).1).1
  have outPair := Bool.and_eq_true_iff.mp out
  have outer := (Bool.and_eq_true_iff.mp outPair.1).1
  have inner := (Bool.and_eq_true_iff.mp outPair.1).2
  have leaf := outPair.2
  have reached := productFromInit_exact (svc:=svc) (a:=a) (rest:=rest) (TimedWorker.checkNfa_sound nfa) lv rv keys clone classifier
    outer inner leaf alphaGate ok positive bsvc adm mono fanout fanBound bound report model
  let checked := RelationAlphabet.checkedServices img address svc
  have returned := productBetween_returns reached (fun t ht =>
    product_driver_terminal ht stopped reconstruct enough (show ∀ i, checked.now 0 ≤ checked.now i from mono)
      (show ∀ i, checked.now i ≤ checked.now (i+1) from monoExtract))
  obtain ⟨fuel,t,post,ran⟩ := returned
  obtain ⟨i,clock,drops,slots,packet⟩ := post
  refine ⟨fuel,searchJournal clock drops,?_⟩
  intro k
  rw [workerRun_exact gate body]
  change (run (proofWorld img (.product q l r) checked) productCode (fuel+k) 0
    (initial (.product q l r) (.node "Config" (a::.nat cap::.nat ms::rest)))).bind _ = _
  rw [ran k]
  have eq : productTerminalRaw (tightSide l lv,tightSide r rv) checked report =
      productTerminalRaw (tightSide l lv,tightSide r rv) svc report := by cases report.reason <;> rfl
  simp [events,packet.packet,packet.clockLog,packet.dropLog]
  exact congrArg BaseReport.outcomeValue eq

theorem product_model_total {q l r cap ms svc lv rv} (positive : 0 < cap)
    (bound : cap*RustSearchResources.fanout (.product q l r) < 2^64) :
    ∃ report : Report (.product q l r),
      SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv)
        cap (ms*1000000) (productObservation svc) = some report ∧
      report.after.store.nodes.length ≤ cap := by
  let profile : RustSearchMachine.Profile (.product q l r) := (tightSide l lv,tightSide r rv)
  obtain ⟨report,ran,safe⟩ := RustSearchDriver.run_admitted profile cap (ms*1000000)
    (RustSearchResources.fanout (.product q l r)) (2^64-1) (productObservation svc) positive (by omega)
    (RustSearchResources.outgoing_bound (.product q l r))
  refine ⟨report,(SourceRelation.Search.run_exact profile cap (ms*1000000) (productObservation svc) positive).trans ran,?_⟩
  rcases report with ⟨reason,after⟩
  cases reason <;> first | exact safe.store.nodesFit | exact Nat.le_of_eq safe.2

/-- Total checked product worker under the old graph/word bound and
explicit clock/Box contracts. The returned worker observation is the
source answer, using measured worker phases, with exact native journals. -/
theorem product_worker_total {img q l r svc address cap ms a rest b}
    (gate : RelationSearch.gate img (.product q l r) = true)
    (body : Kind.product.body.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now i ≤ svc.now (i+1))
    (bound : cap*RustSearchResources.fanout (.product q l r) < 2^64)
    (enough : 4*cap+4 ≤ svc.reconstructFuel) :
    ∃ report : Report (.product q l r), ∃ fuel journal,
      SourceRelation.Search.run (query:=.product q l r) (tightSide l lv,tightSide r rv)
        cap (ms*1000000) (productObservation svc) = some report ∧
      ∀ k, workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k)
        (.product q l r) (.node "Config" (a::.nat cap::.nat ms::rest)) =
          some (BaseReport.outcomeValue (productTerminalRaw (tightSide l lv,tightSide r rv) svc report),journal) := by
  obtain ⟨report,model,fit⟩ := product_model_total (svc:=svc) (lv:=lv) (rv:=rv) (ms:=ms) positive bound
  have sinceStart : ∀ i, svc.now 0 ≤ svc.now i := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact ih.trans (mono i)
  have recon : 4*report.after.store.nodes.length+4 ≤ svc.reconstructFuel := by omega
  have fanBound : ∀ key labels, Valid (.product q l r) key →
      RustSearchExpand.outgoing (.product q l r) key = some labels →
      (RustSearchExpand.representatives labels).length ≤ RustSearchResources.fanout (.product q l r) := by
    intro key labels valid outgoing
    exact (RustSearchExpand.length_bound labels).trans (RustSearchResources.outgoing_bound _ key labels valid outgoing)
  obtain ⟨fuel,journal,ran⟩ := product_worker_from_source gate body alphaGate ok lv rv positive bsvc adm
    sinceStart mono _ fanBound bound report recon model
  exact ⟨report,fuel,journal,model,ran⟩

end RegexRel.OneReader.RelationDispatch
