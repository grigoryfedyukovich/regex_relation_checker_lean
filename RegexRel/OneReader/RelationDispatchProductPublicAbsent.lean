import RegexRel.OneReader.RelationDispatchProductModeledAbsent
import RegexRel.OneReader.RelationDispatchPrefixJoin
import RegexRel.OneReader.RelationFrontendBinary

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
open MatchSizeBuilderCalls (follow)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem binary_absent_public_from_model {base img svc address cfg worker form plan s t q l r le re lg rg ln rn parse build}
    (lw : NfaWF (graphReserve lg) lg) (rw : NfaWF (graphReserve rg) rg)
    (report : Report (.product q lg rg))
    (model : SourceRelation.Search.run (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw)
      worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report)
    (admitted : ProductWorkerAdmitted img q lg rg svc address worker)
    (ready : BinaryReady (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg)) t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) (form.packet worker) ln rn parse build)
    (publicGate : binaryPublicGate img = true)
    (reached : follow (RelationFrontend.world base img cfg form plan parse build) binaryCode RelationFrontend.binaryPCs
      (RelationFrontend.initialBinary (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg))
        cfg form q l r backendReceiver) = some t)
    (e3 : TailE3 base)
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
      ∀ k, runBinaryPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed vf ef)
        s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg) (19+gas+k) = some (observe final) := by
  have receiver : (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg)) backendOwner = backendValue := by
    simp [binaryEntered,binaryEntryFrame,backendOwner,Store.set]
  obtain ⟨fuel,journal,j,vf,gas,final,validated,post,suffix⟩ :=
    binary_absent_from_model (base:=base) (plan:=plan) lw rw report model admitted ready receiver e3
      traitOk implOk runtime enc elapsed ef gate tailGate inputs missing
  refine ⟨fuel,journal,j,vf,gas,final,validated,post,?_⟩
  exact binary_public_from_funded_prefix
    (other:=installWorker (RelationOutcomeCaller.combined base img runtime enc elapsed vf ef) img
      (RelationAlphabet.checkedServices img address svc) fuel)
    publicGate reached gas final suffix

end RegexRel.OneReader.RelationDispatch
