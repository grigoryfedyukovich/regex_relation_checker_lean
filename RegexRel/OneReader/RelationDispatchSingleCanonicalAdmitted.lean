import RegexRel.OneReader.RelationDispatchSingleCanonicalTotal
import RegexRel.OneReader.RelationDispatchCanonicalService

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF)
open RustParserRecursive (Parsed)
open RustSearchDriver (Report)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open SourceMatch.Size (required)
open SourceMatch.Trust
open SourceRelation.Checked
open RegexAbsenceCertificate (Prepared)
open RelationFrontend (emptyPlan operandFuel emptyPrefixCheck)
open RelationOutcomeCaller (ReportInputs)
open RelationValidatorCaller (TailE3 emptyTailCheck)
open MatchValidatorService (ReplayChecks)
open TimedWorker (graphReserve)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-! Canonical Empty success under shared graph-independent service and clock contracts. -/
theorem canonical_empty_public_admitted {img cfg worker pattern tree n}
    (prefixGate : emptyPrefixCheck img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (base : World) (form : ConfigForm) (s : Store)
    (extra parse build : Nat)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker)
    (svc : Services) (address : Nat)
    (workerGate : singleImageGate img = true)
    (services : CanonicalRelationServices svc address cfg)
    (publicGate : emptyPublicGate img = true) (e3 : TailE3 base)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed bf : Nat)
    (reportGate : singleReportGate img = true)
    (tailGate : emptyTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (metaFit : ReportBackendMetadata.Fits runtime enc)
    (runtimeFit : ReportAssumptionsAdapter.RuntimeFits runtime enc cfg.settings)
    (width : CanonicalRelationWidth svc parse build elapsed) :
    ∃ pb g, ∃ wf : NfaWF (graphReserve g) g, ∃ built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g,
    ∃ report : Report (.single g), ∃ model : SourceRelation.Search.run (query:=.single g)
      (tightSide g wf) worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report,
    ∃ fuel journal vf gas final,
      let out := RustNfaBackend.project (tightSide g wf) report
      let times := singleCallerTimes svc report parse build
      let checked := RelationAlphabet.checkedServices img address svc
      let prepared : Prepared := ⟨.single g,tightSide g wf⟩
      let plan := emptyPlan pattern pb (operandFuel tree extra)
      g.states.length = n ∧
      RelationModel.Complete cfg.policy (.empty pattern) prepared worker.cap.toNat
        (worker.deadline.toNat*1000000) (singleObservation svc) out ∧
      SourceRelation.Validation.validate (query:=.single g) (tightSide g wf) out = .ok out ∧
      final 0 = .node "Ok" [emptyPublicPayload (.empty pattern) cfg.settings prepared out times elapsed (canonical_single_timing_fit width report)] ∧
      final RelationValidatorCaller.workerJournal = journal ∧
      ∀ k, runEmptyPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed bf vf)
        s (.str pattern) (form.packet cfg) (11+gas+k) = some (observe final) := by
  have buildFit : build < 2^128 := by
    have bounded := width 0
    omega
  exact canonical_empty_public_funded prefixGate texts scope member parsed sized
    base form s extra parse build buildFit funded svc address (fun _ built => single_canonical_admitted workerGate scope services parsed sized built funded)
    publicGate e3 traitOk implOk runtime enc elapsed bf
    (fun g _ => single_report_gate reportGate g) tailGate checks refreshGate typed
    (fun _ _ _ report _ => report_inputs_of_width metaFit runtimeFit (canonical_single_timing_fit width report))
    (fun _ _ _ report _ => canonical_single_timing_fit width report)

end RegexRel.OneReader.RelationDispatch
