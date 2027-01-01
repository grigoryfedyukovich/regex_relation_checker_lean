import RegexRel.OneReader.RelationSingleDriverTerminal
import RegexRel.OneReader.RelationDispatchWorker

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustSearchMachine (Query)
open RustNfaArena
open RustSearchDriver (Report)
open TimedWorker (graphReserve)
open RelationSearchCapture (Kind singleCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- The actual singleton worker, from its original entry to actual ret,
with exact source outcome and observed clock/drop journal. -/
theorem single_worker_from_source {img g svc address cap ms a rest b}
    (gate : RelationSearch.gate img (.single g) = true)
    (body : Kind.single.body.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (language : singleLanguageGate img = true)
    (valid : NfaWF (graphReserve g) g)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now i ≤ svc.now (i+1))
    (bound : cap*RustSearchResources.fanout (.single g) < 2^64)
    (report : Report (.single g))
    (enough : 4*report.after.store.nodes.length+4 ≤ svc.reconstructFuel)
    (model : SourceRelation.Search.run (query:=.single g) (tightSide g valid)
      cap (ms*1000000) (singleObservation svc) = some report) :
    ∃ fuel journal, ∀ k, workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k)
      (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)) =
        some (BaseReport.outcomeValue (singleTerminalRaw (tightSide g valid) svc report),journal) := by
  have all := gate
  simp only [RelationSearch.gate,Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨⟨⟨_,keys⟩,nfa⟩,out⟩,reconstruct⟩,_⟩,stopped⟩ := all
  have clone : (RelationKeys.cloneId (.single g)).body.check img = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keys).1).1
  have outPair := Bool.and_eq_true_iff.mp out
  have outer := (Bool.and_eq_true_iff.mp outPair.1).1
  have inner := (Bool.and_eq_true_iff.mp outPair.1).2
  have leaf := outPair.2
  have sinceStart : ∀ i, svc.now 0 ≤ svc.now i := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact ih.trans (mono i)
  have reached := singleRun_boundary (svc:=svc) (a:=a) (rest:=rest)
    (TimedWorker.checkNfa_sound nfa) valid keys clone outer inner leaf alphaGate ok sinceStart
    positive bsvc adm (RustSearchResources.fanout (.single g)) (2^64-1)
    (Nat.sub_lt (Nat.pow_pos (by decide : 0 < (2:Nat))) (by decide))
    (Nat.le_pred_of_lt bound) (RustSearchResources.outgoing_bound (.single g)) report model
  let checked := RelationAlphabet.checkedServices img address svc
  have returned := reached.returns (fun t ht =>
    single_driver_terminal (tightSide g valid) ht stopped reconstruct language enough sinceStart mono
      (fun word found => single_found_tag (tightSide g valid) cap (ms*1000000) svc positive report word model found))
  obtain ⟨fuel,t,post,ran⟩ := returned
  obtain ⟨i,clock,drops,slots,packet⟩ := post
  refine ⟨fuel,searchJournal clock drops,?_⟩
  intro k
  rw [workerRun_exact gate body]
  change (run (proofWorld img (.single g) checked) singleCode (fuel+k) 0
    (initial (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)))).bind _ = _
  rw [ran k]
  have eq : singleTerminalRaw (tightSide g valid) checked report =
      singleTerminalRaw (tightSide g valid) svc report := by cases report.reason <;> rfl
  simp [events,packet.packet,packet.clockLog,packet.dropLog]
  exact congrArg BaseReport.outcomeValue eq

/-- No model-result hypothesis: the source search totality theorem gives
the same report returned by the entire actual singleton worker. -/
theorem single_worker_total {img g svc address cap ms a rest b}
    (gate : RelationSearch.gate img (.single g) = true)
    (body : Kind.single.body.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (language : singleLanguageGate img = true)
    (valid : NfaWF (graphReserve g) g)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (mono : ∀ i, svc.now i ≤ svc.now (i+1))
    (bound : cap*RustSearchResources.fanout (.single g) < 2^64)
    (enough : 4*cap+4 ≤ svc.reconstructFuel) :
    ∃ report : Report (.single g), ∃ fuel journal,
      SourceRelation.Search.run (query:=.single g) (tightSide g valid)
        cap (ms*1000000) (singleObservation svc) = some report ∧
      ∀ k, workerRun img (RelationAlphabet.checkedServices img address svc) (fuel+k)
        (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)) =
          some (BaseReport.outcomeValue (singleTerminalRaw (tightSide g valid) svc report),journal) := by
  let profile := tightSide g valid
  obtain ⟨report,ran,safe⟩ := RustSearchDriver.run_admitted (query:=.single g) profile cap (ms*1000000)
    (RustSearchResources.fanout (.single g)) (2^64-1) (singleObservation svc) positive
    (Nat.le_pred_of_lt bound) (RustSearchResources.outgoing_bound (.single g))
  have model := (SourceRelation.Search.run_exact (query:=.single g) profile cap (ms*1000000)
    (singleObservation svc) positive).trans ran
  have fit : report.after.store.nodes.length ≤ cap := by
    rcases report with ⟨reason,after⟩
    cases reason <;> first | exact safe.store.nodesFit | exact Nat.le_of_eq safe.2
  obtain ⟨fuel,journal,actual⟩ := single_worker_from_source (a:=a) (rest:=rest) gate body alphaGate ok language valid
    positive bsvc adm mono bound report (by omega) model
  exact ⟨report,fuel,journal,model,actual⟩

end RegexRel.OneReader.RelationDispatch
