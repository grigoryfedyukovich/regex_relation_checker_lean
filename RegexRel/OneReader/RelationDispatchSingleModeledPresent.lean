import RegexRel.OneReader.RelationDispatchSingleConfigLink

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (Side)
open RustSearchDriver (Report)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open SourceRelation.Checked
open RegexAbsenceCertificate (Prepared)
open RelationFrontend (FrontendPlan EmptyReady)
open RelationOutcomeCaller (ReportInputs validatorRecord validatorTiming)
open RelationValidatorCaller (TailE3 emptyCode emptyTailCheck emptyPost)
open RelationValidator (emptyExpected okValue)
open MatchValidatorService (ReplayChecks)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem empty_present_from_model {base img svc address cfg worker form plan s t pattern expr g n parse build}
    (wf : NfaWF (graphReserve g) g)
    (report : Report (.single g))
    (model : SourceRelation.Search.run (query:=.single g) (tightSide g wf)
      worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report)
    (admitted : SingleWorkerAdmitted img g svc address worker)
    (ready : EmptyReady s t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) (form.packet worker) n parse build)
    (receiver : s backendOwner = backendValue) (e3 : TailE3 base)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed bf : Nat)
    (bound : g.states.length ≤ (graphReserve g).wordMax)
    (gate : RelationOutcome.admitted img (.single g) = true) (tailGate : emptyTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ReportInputs runtime enc cfg (RustNfaBackend.project (tightSide g wf) report)
      (singleCallerTimes svc report parse build)) (word : String)
    (decided : (RustNfaBackend.project (tightSide g wf) report).status = .decided)
    (present : (RustNfaBackend.project (tightSide g wf) report).witness = some word)
    (timingFit : Refresh.total parse build (singleCallerTimes svc report parse build).backend
      (singleCallerTimes svc report parse build).extract elapsed 0 < 2^128) :
    ∃ fuel journal j hit vf gas final,
      let out := RustNfaBackend.project (tightSide g wf) report
      let times := singleCallerTimes svc report parse build
      let checked := RelationAlphabet.checkedServices img address svc
      let u := emptyAfterWorker t (form.packet worker) (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
      let x : RelationModel.Request := .empty pattern
      let built : Prepared := ⟨.single g,tightSide g wf⟩
      let v := validatorRecord x cfg.settings built out times
      let mid := RelationOutcomeCaller.emptyAfter u (Validate.report v (Validate.times v.timings),j)
      let timing := validatorTiming x cfg.settings built out times elapsed timingFit
      let result := emptyExpected v word hit timing.updated (.str "in_language")
      SourceRelation.Validation.validate (query:=.single g) (tightSide g wf) out =
        (if hit then .ok {out with relation := some .accepted} else .error word) ∧
      emptyPost mid final result ∧
      ∀ k, run (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed bf vf) emptyCode
        (gas+k) 22 t = some final := by
  obtain ⟨fuel,journal,ran⟩ := single_worker_cfg_source (form:=form) parse build admitted wf report model
  have once := ran 0
  simp only [Nat.add_zero] at once
  obtain ⟨j,hit,vf,gas,final,validated,post,suffix⟩ :=
    empty_present_from_worker (base:=base) (plan:=plan) ready receiver e3 traitOk implOk once runtime enc elapsed bf
      (tightSide g wf) wf bound gate tailGate checks refreshGate typed inputs word decided present timingFit
  exact ⟨fuel,journal,j,hit,vf,gas,final,validated,post,suffix⟩

end RegexRel.OneReader.RelationDispatch
