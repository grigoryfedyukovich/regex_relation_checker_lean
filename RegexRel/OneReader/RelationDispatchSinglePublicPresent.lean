import RegexRel.OneReader.RelationDispatchSingleModeledPresent
import RegexRel.OneReader.RelationDispatchPrefixJoin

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
open MatchSizeBuilderCalls (follow)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem empty_present_public_from_model {base img svc address cfg worker form plan s t pattern expr g n parse build}
    (wf : NfaWF (graphReserve g) g)
    (report : Report (.single g))
    (model : SourceRelation.Search.run (query:=.single g) (tightSide g wf)
      worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report)
    (admitted : SingleWorkerAdmitted img g svc address worker)
    (ready : EmptyReady (emptyEntered s (.str pattern) (form.packet cfg)) t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) (form.packet worker) n parse build)
    (publicGate : emptyPublicGate img = true)
    (reached : follow (RelationFrontend.world base img cfg form plan parse build) emptyCode RelationFrontend.emptyPCs
      (RelationFrontend.initialEmpty (emptyEntered s (.str pattern) (form.packet cfg)) cfg form pattern backendReceiver) = some t)
    (e3 : TailE3 base)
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
      ∀ k, runEmptyPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed bf vf)
        s (.str pattern) (form.packet cfg) (11+gas+k) = some (observe final) := by
  have receiver : (emptyEntered s (.str pattern) (form.packet cfg)) backendOwner = backendValue := by
    simp [emptyEntered,emptyEntryFrame,backendOwner,Store.set]
  obtain ⟨fuel,journal,j,hit,vf,gas,final,validated,post,suffix⟩ :=
    empty_present_from_model (base:=base) (plan:=plan) wf report model admitted ready receiver e3
      traitOk implOk runtime enc elapsed bf bound gate tailGate checks refreshGate typed inputs word decided present timingFit
  refine ⟨fuel,journal,j,hit,vf,gas,final,validated,post,?_⟩
  exact empty_public_from_funded_prefix
    (other:=installWorker (RelationOutcomeCaller.combined base img runtime enc elapsed bf vf) img
      (RelationAlphabet.checkedServices img address svc) fuel)
    publicGate reached gas final suffix

end RegexRel.OneReader.RelationDispatch
