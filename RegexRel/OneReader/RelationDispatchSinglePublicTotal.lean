import RegexRel.OneReader.RelationDispatchSingleValidationSound

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustSearchDriver (Report)
open RustNfaBackend (BackendReport)
open MatchJSON (Phases)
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
open MatchSizeBuilderCalls (follow)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

def emptyPublicPayload (x : RelationModel.Request) (cfg : MatchJSON.Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) (elapsed : Nat)
    (fit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) : Val :=
  let v := validatorRecord x cfg built out times
  match out.witness with
  | none => Validate.report v (Validate.times v.timings)
  | some _ => Validate.report (RelationValidator.relabel v "in_language")
      (validatorTiming x cfg built out times elapsed fit).updated

theorem empty_public_funded_total {base img svc address cfg worker form plan s t pattern expr g n parse build}
    (wf : NfaWF (graphReserve g) g)
    (admitted : SingleWorkerAdmitted img g svc address worker)
    (ready : EmptyReady (emptyEntered s (.str pattern) (form.packet cfg))
      t pattern cfg form backendReceiver expr (BuilderEntry.encodeNfa g) (form.packet worker) n parse build)
    (publicGate : emptyPublicGate img = true)
    (reached : follow (RelationFrontend.world base img cfg form plan parse build) emptyCode RelationFrontend.emptyPCs
      (RelationFrontend.initialEmpty (emptyEntered s (.str pattern) (form.packet cfg))
        cfg form pattern backendReceiver) = some t)
    (e3 : TailE3 base)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed bf : Nat)
    (bound : g.states.length ≤ (graphReserve g).wordMax)
    (gate : RelationOutcome.admitted img (.single g) = true) (tailGate : emptyTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ∀ report : Report (.single g),
      SourceRelation.Search.run (query:=.single g) (tightSide g wf)
        worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report →
      ReportInputs runtime enc cfg (RustNfaBackend.project (tightSide g wf) report)
        (singleCallerTimes svc report parse build))
    (timingFit : ∀ report : Report (.single g),
      SourceRelation.Search.run (query:=.single g) (tightSide g wf)
        worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report →
      Refresh.total parse build (singleCallerTimes svc report parse build).backend
        (singleCallerTimes svc report parse build).extract elapsed 0 < 2^128) :
    ∃ report : Report (.single g), ∃ model : SourceRelation.Search.run (query:=.single g)
      (tightSide g wf) worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report,
    ∃ fuel journal vf gas final,
      let out := RustNfaBackend.project (tightSide g wf) report
      let times := singleCallerTimes svc report parse build
      let checked := RelationAlphabet.checkedServices img address svc
      let built : Prepared := ⟨.single g,tightSide g wf⟩
      SourceRelation.Validation.validate (query:=.single g) (tightSide g wf) out = .ok out ∧
      final 0 = .node "Ok" [emptyPublicPayload (.empty pattern) cfg.settings built out times elapsed (timingFit report model)] ∧
      final RelationValidatorCaller.workerJournal = journal ∧
      ∀ k, runEmptyPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed bf vf)
          s (.str pattern) (form.packet cfg) (11+gas+k) = some (observe final) := by
  obtain ⟨report,_,_,model,_⟩ := single_worker_cfg_total worker form parse build admitted wf
  let out := RustNfaBackend.project (tightSide g wf) report
  let times := singleCallerTimes svc report parse build
  let x : RelationModel.Request := .empty pattern
  let built : Prepared := ⟨.single g,tightSide g wf⟩
  let v := validatorRecord x cfg.settings built out times
  let timing := validatorTiming x cfg.settings built out times elapsed (timingFit report model)
  have accepted := single_source_validate admitted wf report model
  cases witness : out.witness with
  | none =>
    obtain ⟨fuel,journal,j,vf,gas,final,valid,post,done⟩ :=
      empty_absent_public_from_model wf report model admitted ready publicGate reached e3 traitOk implOk
        runtime enc elapsed bf gate tailGate (inputs report model) witness
    refine ⟨report,model,fuel,journal,vf,gas,final,accepted,?_,?_,done⟩
    · simp only [emptyPublicPayload,show (RustNfaBackend.project (tightSide g wf) report).witness = none from witness]
      exact post.1
    · have kept := post.2.2.2.2.2.2.1
      simpa [RelationOutcomeCaller.emptyAfter,emptyAfterWorker,RelationValidatorCaller.workerJournal,RelationValidatorCaller.reportJournal,Store.set] using kept
  | some word =>
    have decided := single_present_decided (profile:=tightSide g wf) witness
    obtain ⟨fuel,journal,j,hit,vf,gas,final,valid,post,done⟩ :=
      empty_present_public_from_model wf report model admitted ready publicGate reached e3 traitOk implOk
        runtime enc elapsed bf bound gate tailGate checks refreshGate typed (inputs report model)
        word decided witness (timingFit report model)
    change SourceRelation.Validation.validate (query:=.single g) (tightSide g wf) out =
      (if hit then .ok {out with relation := some .accepted} else .error word) at valid
    rw [accepted] at valid
    cases hit with
    | false => simp at valid
    | true =>
      refine ⟨report,model,fuel,journal,vf,gas,final,accepted,?_,?_,done⟩
      · simp only [emptyPublicPayload,show (RustNfaBackend.project (tightSide g wf) report).witness = some word from witness]
        exact post.1
      · simp only [emptyExpected,if_true] at post
        have kept := post.2.2.2.2.2.2.1
        simpa [RelationOutcomeCaller.emptyAfter,emptyAfterWorker,RelationValidatorCaller.workerJournal,RelationValidatorCaller.reportJournal,Store.set] using kept

end RegexRel.OneReader.RelationDispatch
