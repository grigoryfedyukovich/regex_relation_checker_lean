import RegexRel.OneReader.RelationDispatchProductModeledWorker

/-! Actual report caller, with its worker equation supplied by the
whole product worker theorem rather than by an assumed native return. -/
namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (ProductQuery Side)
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
open RelationSearchCapture (Kind)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem binary_absent_from_model {base img svc address cfg worker form plan s t q l r le re lg rg ln rn parse build}
    (lw : NfaWF (graphReserve lg) lg) (rw : NfaWF (graphReserve rg) rg)
    (report : Report (.product q lg rg))
    (model : SourceRelation.Search.run (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw)
      worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report)
    (admitted : ProductWorkerAdmitted img q lg rg svc address worker)
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) (form.packet worker) ln rn parse build)
    (receiver : s backendOwner = backendValue) (e3 : TailE3 base)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed ef : Nat)
    (gate : RelationOutcome.admitted img (.product q lg rg) = true) (tailGate : binaryTailCheck img = true)
    (inputs : ReportInputs runtime enc cfg (RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report)
      (productCallerTimes svc report parse build))
    (missing : (RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report).witness = none) :
    ∃ fuel journal j vf gas final,
      let out := RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report
      let times := productCallerTimes svc report parse build
      let checked := RelationAlphabet.checkedServices img address svc
      let u := binaryAfterWorker t (form.packet worker) (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
      let v := validatorRecord (.pair q l r) cfg.settings
        (⟨.product q lg rg,(tightSide lg lw,tightSide rg rw)⟩ : Prepared) out times
      let mid := RelationOutcomeCaller.binaryAfter u (Validate.report v (Validate.times v.timings),j)
      SourceRelation.Validation.validate (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw) out = .ok out ∧
      binaryPost mid final (okValue,Validate.report v (Validate.times v.timings),.released) ∧
      ∀ k, run (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed vf ef) binaryCode
        (gas+k) 45 t = some final := by
  obtain ⟨fuel,journal,ran⟩ := product_worker_cfg_from_model (form:=form) (parse:=parse) (build:=build) admitted lw rw report model
  have once := ran 0
  simp only [Nat.add_zero] at once
  obtain ⟨j,vf,gas,final,validated,post,suffix⟩ :=
    binary_absent_from_worker (base:=base) (plan:=plan) ready receiver e3 traitOk implOk once runtime enc elapsed ef
      (tightSide lg lw) (tightSide rg rw) lw rw gate tailGate inputs missing
  exact ⟨fuel,journal,j,vf,gas,final,validated,post,suffix⟩


end RegexRel.OneReader.RelationDispatch
