import RegexRel.OneReader.RelationDispatchWorldCompose
import RegexRel.OneReader.RelationOutcomeCallerBinaryLinked
import RegexRel.OneReader.RelationOutcomeCallerEmptyLinked

/-! Compose the actual funded worker call with the exact actual report
constructor, witness validation and caller retirements, under one World.
The remaining symbolic premise is an equation for the actual checked
worker execution itself. -/
namespace RegexRel.OneReader.RelationDispatch
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (ProductQuery Side)
open RustNfaBackend (BackendReport binaryTag)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation.Rendering (tagName)
open RegexAbsenceCertificate (Prepared)
open RelationFrontend (FrontendPlan BinaryReady EmptyReady)
open RelationSearch (Services)
open RelationOutcomeCaller (ReportInputs validatorRecord validatorTiming)
open RelationValidatorCaller (TailE3 binaryCode emptyCode binaryTailCheck emptyTailCheck binaryPost emptyPost)
open RelationValidator (binaryExpected emptyExpected okValue)
open MatchValidatorService (ReplayChecks)
open MatchSizeBuilderCalls (run_advance)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def joinedBase (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : FrontendPlan) (times : Phases) (svc : Services) (fuel : Nat) : World :=
  RelationFrontend.world (installWorker base img svc fuel) img cfg form plan times.parse times.build

def joinedWorld (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : FrontendPlan) (times : Phases) (svc : Services) (fuel : Nat)
    (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) : World :=
  RelationFrontend.world (installWorker (RelationOutcomeCaller.combined base img r enc elapsed bf ef) img svc fuel)
    img cfg form plan times.parse times.build

theorem joinedWorld_eq (base img cfg form plan times svc fuel r enc elapsed bf ef) :
    joinedWorld base img cfg form plan times svc fuel r enc elapsed bf ef =
      RelationOutcomeCaller.combined (joinedBase base img cfg form plan times svc fuel) img r enc elapsed bf ef :=
  frontend_worker_commutes_combined base img cfg form plan times.parse times.build svc fuel r enc elapsed bf ef

theorem joinedBase_E3 {base : World} (e3 : TailE3 base) (img cfg form plan times svc fuel) :
    TailE3 (joinedBase base img cfg form plan times svc fuel) :=
  RelationFrontend.tailE3 (installWorkerE3 e3 img svc fuel) img cfg form plan times.parse times.build

theorem binary_worker_splice {base img svc fuel cfg form plan s t q l r le re lg rg budget ln rn out times journal}
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) budget ln rn times.parse times.build)
    (receiver : s backendOwner = backendValue)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (ran : workerRun img svc fuel (.product q lg rg) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal))
    (runtime : Runtime) (enc : Value → Val) (elapsed bf ef suffixFuel : Nat) (final : Store)
    (suffix : run (RelationOutcomeCaller.combined (joinedBase base img cfg form plan times svc fuel)
      img runtime enc elapsed bf ef) binaryCode suffixFuel 47
      (binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal) = some final) :
    run (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed bf ef) binaryCode
      (suffixFuel+1) 45 t = some final := by
  let u := binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
  have edge : advance (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed bf ef) binaryCode[45] t =
      some (47,u) := by
    unfold joinedWorld
    rw [binaryWorkerEdge ready receiver traitOk implOk,ran]
    rfl
  rw [run_advance rfl edge,joinedWorld_eq]
  exact suffix

theorem empty_worker_splice {base img svc fuel cfg form plan s t pattern expr g budget n out times journal}
    (ready : EmptyReady s t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) budget n times.parse times.build)
    (receiver : s backendOwner = backendValue)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (ran : workerRun img svc fuel (.single g) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal))
    (runtime : Runtime) (enc : Value → Val) (elapsed bf ef suffixFuel : Nat) (final : Store)
    (suffix : run (RelationOutcomeCaller.combined (joinedBase base img cfg form plan times svc fuel)
      img runtime enc elapsed bf ef) emptyCode suffixFuel 24
      (emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal) = some final) :
    run (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed bf ef) emptyCode
      (suffixFuel+1) 22 t = some final := by
  let u := emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
  have edge : advance (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed bf ef) emptyCode[22] t =
      some (24,u) := by
    unfold joinedWorld
    rw [emptyWorkerEdge ready receiver traitOk implOk,ran]
    rfl
  rw [run_advance rfl edge,joinedWorld_eq]
  exact suffix

theorem binary_absent_from_worker {base img svc fuel cfg form plan s t q l r le re lg rg budget ln rn out times journal}
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) budget ln rn times.parse times.build)
    (receiver : s backendOwner = backendValue) (e3 : TailE3 base)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (ran : workerRun img svc fuel (.product q lg rg) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal))
    (runtime : Runtime) (enc : Value → Val) (elapsed ef : Nat)
    (sideL : Side lg) (sideR : Side rg)
    (lw : NfaWF (TimedWorker.graphReserve lg) lg) (rw : NfaWF (TimedWorker.graphReserve rg) rg)
    (gate : RelationOutcome.admitted img (.product q lg rg) = true) (tailGate : binaryTailCheck img = true)
    (inputs : ReportInputs runtime enc cfg out times) (missing : out.witness = none) :
    ∃ j vf gas final,
      let u := binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
      let v := validatorRecord (.pair q l r) cfg.settings (⟨.product q lg rg,(sideL,sideR)⟩ : Prepared) out times
      let mid := RelationOutcomeCaller.binaryAfter u (Validate.report v (Validate.times v.timings),j)
      SourceRelation.Validation.validate (query:=.product q lg rg) (sideL,sideR) out = .ok out ∧
      binaryPost mid final (okValue,Validate.report v (Validate.times v.timings),.released) ∧
      ∀ k, run (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed vf ef) binaryCode
        (gas+k) 45 t = some final := by
  let u := binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
  let b := joinedBase base img cfg form plan times svc fuel
  obtain ⟨j,vf,sf,final,model,post,done⟩ := RelationOutcomeCaller.binary_absent_at_report b
    (joinedBase_E3 e3 img cfg form plan times svc fuel) runtime enc u q l r lg rg sideL sideR out times cfg form
    lw rw gate tailGate inputs (binaryWorkerLive ready receiver journal) missing elapsed ef
  refine ⟨j,vf,sf+2,final,model,post,fun k => ?_⟩
  rw [show sf+2+k = (sf+1+k)+1 by omega]
  exact binary_worker_splice ready receiver traitOk implOk ran runtime enc elapsed vf ef (sf+1+k) final (done k)

theorem empty_absent_from_worker {base img svc fuel cfg form plan s t pattern expr g budget n out times journal}
    (ready : EmptyReady s t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) budget n times.parse times.build)
    (receiver : s backendOwner = backendValue) (e3 : TailE3 base)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (ran : workerRun img svc fuel (.single g) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal))
    (runtime : Runtime) (enc : Value → Val) (elapsed bf : Nat) (side : Side g)
    (wf : NfaWF (TimedWorker.graphReserve g) g)
    (gate : RelationOutcome.admitted img (.single g) = true) (tailGate : emptyTailCheck img = true)
    (inputs : ReportInputs runtime enc cfg out times) (missing : out.witness = none) :
    ∃ j vf gas final,
      let u := emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
      let v := validatorRecord (.empty pattern) cfg.settings (⟨.single g,side⟩ : Prepared) out times
      let mid := RelationOutcomeCaller.emptyAfter u (Validate.report v (Validate.times v.timings),j)
      SourceRelation.Validation.validate (query:=.single g) side out = .ok out ∧
      emptyPost mid final (okValue,Validate.report v (Validate.times v.timings),.released) ∧
      ∀ k, run (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed bf vf) emptyCode
        (gas+k) 22 t = some final := by
  let u := emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
  let b := joinedBase base img cfg form plan times svc fuel
  obtain ⟨j,vf,sf,final,model,post,done⟩ := RelationOutcomeCaller.empty_absent_at_report b
    (joinedBase_E3 e3 img cfg form plan times svc fuel) runtime enc u pattern g side out times cfg form
    wf gate tailGate inputs (emptyWorkerLive ready receiver journal) missing elapsed bf
  refine ⟨j,vf,sf+2,final,model,post,fun k => ?_⟩
  rw [show sf+2+k = (sf+1+k)+1 by omega]
  exact empty_worker_splice ready receiver traitOk implOk ran runtime enc elapsed bf vf (sf+1+k) final (done k)

theorem binary_present_from_worker {base img svc fuel cfg form plan s t q l r le re lg rg budget ln rn out times journal}
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) budget ln rn times.parse times.build)
    (receiver : s backendOwner = backendValue) (e3 : TailE3 base)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (ran : workerRun img svc fuel (.product q lg rg) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal))
    (runtime : Runtime) (enc : Value → Val) (elapsed ef : Nat) (sideL : Side lg) (sideR : Side rg)
    (lw : NfaWF (TimedWorker.graphReserve lg) lg) (rw : NfaWF (TimedWorker.graphReserve rg) rg)
    (lb : lg.states.length ≤ (TimedWorker.graphReserve lg).wordMax)
    (rb : rg.states.length ≤ (TimedWorker.graphReserve rg).wordMax)
    (gate : RelationOutcome.admitted img (.product q lg rg) = true) (tailGate : binaryTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ReportInputs runtime enc cfg out times) (word : String) (decided : out.status = .decided)
    (present : out.witness = some word)
    (timingFit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) :
    ∃ j a b vf gas final,
      let u := binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
      let x : RelationModel.Request := .pair q l r
      let built : Prepared := ⟨.product q lg rg,(sideL,sideR)⟩
      let v := validatorRecord x cfg.settings built out times
      let mid := RelationOutcomeCaller.binaryAfter u (Validate.report v (Validate.times v.timings),j)
      let timing := validatorTiming x cfg.settings built out times elapsed timingFit
      let tag := binaryTag q a b
      let result := binaryExpected v word a b (tag.map tagName) timing.updated
        (.str (OutcomeReport.expected.initialRelation x out.relation))
      SourceRelation.Validation.validate (query:=.product q lg rg) (sideL,sideR) out =
        (match tag with | none => .error word | some relation => .ok {out with relation := some relation}) ∧
      binaryPost mid final result ∧
      ∀ k, run (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed vf ef) binaryCode
        (gas+k) 45 t = some final := by
  let u := binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
  let b := joinedBase base img cfg form plan times svc fuel
  obtain ⟨j,a,bval,vf,sf,final,model,post,done⟩ := RelationOutcomeCaller.binary_present_at_report b
    (joinedBase_E3 e3 img cfg form plan times svc fuel) runtime enc u q l r lg rg sideL sideR out times cfg form
    lw rw lb rb gate tailGate checks refreshGate typed inputs (binaryWorkerLive ready receiver journal) word decided present elapsed ef timingFit
  refine ⟨j,a,bval,vf,sf+2,final,model,post,fun k => ?_⟩
  rw [show sf+2+k = (sf+1+k)+1 by omega]
  exact binary_worker_splice ready receiver traitOk implOk ran runtime enc elapsed vf ef (sf+1+k) final (done k)

theorem empty_present_from_worker {base img svc fuel cfg form plan s t pattern expr g budget n out times journal}
    (ready : EmptyReady s t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) budget n times.parse times.build)
    (receiver : s backendOwner = backendValue) (e3 : TailE3 base)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (ran : workerRun img svc fuel (.single g) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal))
    (runtime : Runtime) (enc : Value → Val) (elapsed bf : Nat) (side : Side g)
    (wf : NfaWF (TimedWorker.graphReserve g) g)
    (bound : g.states.length ≤ (TimedWorker.graphReserve g).wordMax)
    (gate : RelationOutcome.admitted img (.single g) = true) (tailGate : emptyTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ReportInputs runtime enc cfg out times) (word : String) (decided : out.status = .decided)
    (present : out.witness = some word)
    (timingFit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) :
    ∃ j hit vf gas final,
      let u := emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
      let v := validatorRecord (.empty pattern) cfg.settings (⟨.single g,side⟩ : Prepared) out times
      let mid := RelationOutcomeCaller.emptyAfter u (Validate.report v (Validate.times v.timings),j)
      let timing := validatorTiming (.empty pattern) cfg.settings ⟨.single g,side⟩ out times elapsed timingFit
      let result := emptyExpected v word hit timing.updated (.str "in_language")
      SourceRelation.Validation.validate (query:=.single g) side out =
        (if hit then .ok {out with relation := some .accepted} else .error word) ∧
      emptyPost mid final result ∧
      ∀ k, run (joinedWorld base img cfg form plan times svc fuel runtime enc elapsed bf vf) emptyCode
        (gas+k) 22 t = some final := by
  let u := emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal
  let b := joinedBase base img cfg form plan times svc fuel
  obtain ⟨j,hit,vf,sf,final,model,post,done⟩ := RelationOutcomeCaller.empty_present_at_report b
    (joinedBase_E3 e3 img cfg form plan times svc fuel) runtime enc u pattern g side out times cfg form
    wf bound gate tailGate checks refreshGate typed inputs (emptyWorkerLive ready receiver journal) word decided present elapsed bf timingFit
  refine ⟨j,hit,vf,sf+2,final,model,post,fun k => ?_⟩
  rw [show sf+2+k = (sf+1+k)+1 by omega]
  exact empty_worker_splice ready receiver traitOk implOk ran runtime enc elapsed bf vf (sf+1+k) final (done k)

end RegexRel.OneReader.RelationDispatch
