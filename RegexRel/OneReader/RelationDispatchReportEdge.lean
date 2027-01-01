import RegexRel.OneReader.RelationDispatchCallerEdge
import RegexRel.OneReader.RelationOutcomeCallerSourceInputs

/-! Join the actual worker call edge to the report constructor's exact
live packet invariant. The only unresolved premise is a statement about
the result of the actual checked BFS execution, not an external answer
installed in the caller. -/
namespace RegexRel.OneReader.RelationDispatch
open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery Query)
open RustNfaBackend (BackendReport)
open MatchJSON (Phases)
open RelationFrontend (BinaryReady EmptyReady FrontendPlan binaryWorkerBorrowed emptyWorkerBorrowed)
open RelationOutcomeCaller (LiveBinary LiveEmpty)
open RegexRel.SourceRelation.Checked
open RelationValidatorCaller (binaryCode emptyCode workerJournal callerJournal validationJournal reportJournal)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem binaryWorkerLive {cfg form s t q l r le re lg rg budget ln rn out times}
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) budget ln rn times.parse times.build)
    (receiver : s backendOwner = backendValue) (journal : Val) :
    LiveBinary (binaryAfterWorker t budget
      (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal) q lg rg cfg form out times := by
  change s 995 = backendValue at receiver
  constructor <;> simp [binaryAfterWorker,binaryWorkerBorrowed,Store.set,workerJournal,
    RelationFrontend.configOwner,RelationOutcomeCaller.backendOwner,RelationOutcomeCaller.backendReceiver,
    RelationOutcomeCaller.backendValue,backendOwner,backendReceiver,backendValue,
    ready.query,ready.graphLeft,ready.graphRight,ready.configRef,ready.config,ready.backend,
    ready.backendOwner,ready.parseTime,ready.buildTime,receiver]
  exact ready.config

theorem emptyWorkerLive {cfg form s t pattern expr g budget n out times}
    (ready : EmptyReady s t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) budget n times.parse times.build)
    (receiver : s backendOwner = backendValue) (journal : Val) :
    LiveEmpty (emptyAfterWorker t budget
      (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal) g cfg form out times := by
  change s 995 = backendValue at receiver
  constructor <;> simp [emptyAfterWorker,emptyWorkerBorrowed,Store.set,workerJournal,
    RelationFrontend.configOwner,RelationOutcomeCaller.backendOwner,RelationOutcomeCaller.backendReceiver,
    RelationOutcomeCaller.backendValue,backendOwner,backendReceiver,backendValue,
    ready.graph,ready.configRef,ready.cfg,ready.backend,ready.backendOwner,
    ready.parseTime,ready.buildTime,receiver]
  exact ready.cfg

theorem binaryWorkerReport {base img svc fuel cfg form plan s t q l r le re lg rg budget ln rn out times journal}
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) budget ln rn times.parse times.build)
    (receiver : s backendOwner = backendValue)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (ran : workerRun img svc fuel (.product q lg rg) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal)) :
    ∃ u, advance (RelationFrontend.world (installWorker base img svc fuel) img cfg form plan times.parse times.build)
        binaryCode[45] t = some (47,u) ∧
      LiveBinary u q lg rg cfg form out times ∧ u workerJournal = journal ∧
      u callerJournal = s callerJournal ∧ u validationJournal = s validationJournal ∧
      u reportJournal = s reportJournal := by
  refine ⟨binaryAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal,?_,binaryWorkerLive ready receiver journal,?_⟩
  · rw [binaryWorkerEdge ready receiver traitOk implOk,ran]; rfl
  · simp [binaryAfterWorker,binaryWorkerBorrowed,Store.set,callerJournal,validationJournal,
      reportJournal,workerJournal,ready.callerLog,ready.validationLog,ready.reportLog]
    exact ⟨ready.callerLog,ready.validationLog,ready.reportLog⟩

theorem emptyWorkerReport {base img svc fuel cfg form plan s t pattern expr g budget n out times journal}
    (ready : EmptyReady s t pattern cfg form backendReceiver expr
      (BuilderEntry.encodeNfa g) budget n times.parse times.build)
    (receiver : s backendOwner = backendValue)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (ran : workerRun img svc fuel (.single g) budget =
      some (BaseReport.outcomeValue (AuxRoute.outcome out times),journal)) :
    ∃ u, advance (RelationFrontend.world (installWorker base img svc fuel) img cfg form plan times.parse times.build)
        emptyCode[22] t = some (24,u) ∧
      LiveEmpty u g cfg form out times ∧ u workerJournal = journal ∧
      u callerJournal = s callerJournal ∧ u validationJournal = s validationJournal ∧
      u reportJournal = s reportJournal := by
  refine ⟨emptyAfterWorker t budget (BaseReport.outcomeValue (AuxRoute.outcome out times)) journal,?_,emptyWorkerLive ready receiver journal,?_⟩
  · rw [emptyWorkerEdge ready receiver traitOk implOk,ran]; rfl
  · simp [emptyAfterWorker,emptyWorkerBorrowed,Store.set,callerJournal,validationJournal,reportJournal,
      workerJournal,ready.callerLog,ready.validatorLog,ready.reportLog]
    exact ⟨ready.callerLog,ready.validatorLog,ready.reportLog⟩

end RegexRel.OneReader.RelationDispatch
