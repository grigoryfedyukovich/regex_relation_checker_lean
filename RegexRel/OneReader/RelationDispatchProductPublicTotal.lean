import RegexRel.OneReader.RelationDispatchProductPublicAbsent
import RegexRel.OneReader.RelationDispatchProductPublicPresent
import RegexRel.OneReader.RelationDispatchProductValidationSound

/-! Total funded product caller within the explicit admitted resource and
E3 report contracts. The actual public return is the independently
projected/validated source report payload, never a supplied worker result. -/
namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (ProductQuery)
open RustSearchDriver (Report)
open RustNfaBackend (BackendReport binaryTag)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation.Rendering (tagName)
open RegexAbsenceCertificate (Prepared)
open RelationFrontend (FrontendPlan BinaryReady)
open RelationOutcomeCaller (ReportInputs validatorRecord validatorTiming)
open RelationValidatorCaller (TailE3 binaryCode binaryTailCheck binaryPost)
open RelationValidator (binaryExpected okValue)
open MatchValidatorService (ReplayChecks)
open MatchSizeBuilderCalls (follow)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def productPublicPayload (x : RelationModel.Request) (cfg : MatchJSON.Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) (elapsed : Nat)
    (fit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) : Option Val :=
  let v := validatorRecord x cfg built out times
  match out.witness with
  | none => some (Validate.report v (Validate.times v.timings))
  | some _ => out.relation.map fun tag =>
      Validate.report (RelationValidator.relabel v (tagName tag)) (validatorTiming x cfg built out times elapsed fit).updated

theorem binary_public_funded_total {base img svc address cfg worker form plan s t q l r le re lg rg ln rn parse build}
    (lw : NfaWF (graphReserve lg) lg) (rw : NfaWF (graphReserve rg) rg)
    (admitted : ProductWorkerAdmitted img q lg rg svc address worker)
    (ready : BinaryReady (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg))
      t q l r cfg form backendReceiver le re (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg)
      (form.packet worker) ln rn parse build)
    (publicGate : binaryPublicGate img = true)
    (reached : follow (RelationFrontend.world base img cfg form plan parse build) binaryCode RelationFrontend.binaryPCs
      (RelationFrontend.initialBinary (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg))
        cfg form q l r backendReceiver) = some t)
    (e3 : TailE3 base)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed ef : Nat)
    (lb : lg.states.length ≤ (graphReserve lg).wordMax) (rb : rg.states.length ≤ (graphReserve rg).wordMax)
    (gate : RelationOutcome.admitted img (.product q lg rg) = true) (tailGate : binaryTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ∀ report : Report (.product q lg rg),
      SourceRelation.Search.run (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw)
        worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report →
      ReportInputs runtime enc cfg (RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report)
        (productCallerTimes svc report parse build))
    (timingFit : ∀ report : Report (.product q lg rg),
      SourceRelation.Search.run (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw)
        worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report →
      Refresh.total parse build (productCallerTimes svc report parse build).backend
        (productCallerTimes svc report parse build).extract elapsed 0 < 2^128) :
    ∃ report : Report (.product q lg rg), ∃ model : SourceRelation.Search.run (query:=.product q lg rg)
      (tightSide lg lw,tightSide rg rw) worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report,
    ∃ fuel journal vf gas final payload,
      let out := RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report
      let times := productCallerTimes svc report parse build
      let checked := RelationAlphabet.checkedServices img address svc
      let built : Prepared := ⟨.product q lg rg,(tightSide lg lw,tightSide rg rw)⟩
      SourceRelation.Validation.validate (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw) out = .ok out ∧
      productPublicPayload (.pair q l r) cfg.settings built out times elapsed (timingFit report model) = some payload ∧
      final 0 = .node "Ok" [payload] ∧
      final RelationValidatorCaller.workerJournal = journal ∧
      ∀ k, runBinaryPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed vf ef)
          s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg) (19+gas+k) = some (observe final) := by
  obtain ⟨report,model,fit⟩ := product_model_total (svc:=svc) (lv:=lw) (rv:=rw) (ms:=worker.deadline.toNat)
    admitted.positive admitted.word
  let out := RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report
  let times := productCallerTimes svc report parse build
  let x : RelationModel.Request := .pair q l r
  let built : Prepared := ⟨.product q lg rg,(tightSide lg lw,tightSide rg rw)⟩
  let v := validatorRecord x cfg.settings built out times
  let timing := validatorTiming x cfg.settings built out times elapsed (timingFit report model)
  have accepted := product_source_validate admitted lw rw report model
  cases witness : out.witness with
  | none =>
    obtain ⟨fuel,journal,j,vf,gas,final,valid,post,done⟩ :=
      binary_absent_public_from_model lw rw report model admitted ready publicGate reached e3 traitOk implOk
        runtime enc elapsed ef gate tailGate (inputs report model) witness
    refine ⟨report,model,fuel,journal,vf,gas,final,Validate.report v (Validate.times v.timings),accepted,?_,?_,?_,done⟩
    · simp only [productPublicPayload,show (RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report).witness = none from witness]
      rfl
    · exact post.1
    · have kept := post.2.2.2.2.2.2.2.2.1
      simpa [RelationOutcomeCaller.binaryAfter,binaryAfterWorker,RelationValidatorCaller.workerJournal,RelationValidatorCaller.reportJournal,Store.set] using kept
  | some word =>
    have decided := product_present_decided (profile:=(tightSide lg lw,tightSide rg rw)) witness
    obtain ⟨fuel,journal,j,a,b,vf,gas,final,valid,post,done⟩ :=
      binary_present_public_from_model lw rw report model admitted ready publicGate reached e3 traitOk implOk
        runtime enc elapsed ef lb rb gate tailGate checks refreshGate typed (inputs report model)
        word decided witness (timingFit report model)
    change SourceRelation.Validation.validate (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw) out =
      (match binaryTag q a b with | none => .error word | some tag => .ok {out with relation := some tag}) at valid
    rw [accepted] at valid
    cases tagEq : binaryTag q a b with
    | none => simp [tagEq] at valid
    | some tag =>
      have same : out = {out with relation := some tag} := by simpa only [tagEq,Except.ok.injEq] using valid
      have relationEq : out.relation = some tag := congrArg BackendReport.relation same
      let payload := Validate.report (RelationValidator.relabel v (tagName tag)) timing.updated
      refine ⟨report,model,fuel,journal,vf,gas,final,payload,accepted,?_,?_,?_,done⟩
      · simp only [productPublicPayload,show (RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report).witness = some word from witness,
          show (RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report).relation = some tag from relationEq,Option.map_some]
        rfl
      · simp only [binaryExpected,tagEq,Option.map_some] at post
        exact post.1
      · simp only [binaryExpected,tagEq,Option.map_some] at post
        have kept := post.2.2.2.2.2.2.2.2.1
        simpa [RelationOutcomeCaller.binaryAfter,binaryAfterWorker,RelationValidatorCaller.workerJournal,RelationValidatorCaller.reportJournal,Store.set] using kept

end RegexRel.OneReader.RelationDispatch
