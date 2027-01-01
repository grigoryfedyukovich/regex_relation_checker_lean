import RegexRel.OneReader.RelationDispatchSinglePublicTotal
import RegexRel.OneReader.RelationDispatchSingleSemantic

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

/-- Canonical, funded forward Empty route. The actual entire public entry
returns the independently determined source report, with exact yes/no/unknown
fit polarities, shortest witness soundness and successful validation. The
boundary remains conditional on canonical input, successful source frontend,
funded branch, checked capture and explicit numerical/E3 service contracts.
Not an E4-V whole-state Rust refinement or strict E9 theorem. -/
theorem canonical_empty_public_funded {img cfg worker pattern tree n}
    (prefixGate : emptyPrefixCheck img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (base : World) (form : ConfigForm) (s : Store)
    (extra parse build : Nat) (width : build < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker)
    (svc : Services) (address : Nat)
    (admission : ∀ g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g →
      SingleWorkerAdmitted img g svc address worker)
    (publicGate : emptyPublicGate img = true) (e3 : TailE3 base)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed bf : Nat)
    (reportGate : ∀ g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g →
      RelationOutcome.admitted img (.single g) = true)
    (tailGate : emptyTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ∀ g (wf : NfaWF (graphReserve g) g), SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g →
      ∀ report : Report (.single g),
      SourceRelation.Search.run (query:=.single g) (tightSide g wf)
        worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report →
      ReportInputs runtime enc cfg (RustNfaBackend.project (tightSide g wf) report)
        (singleCallerTimes svc report parse build))
    (timingFit : ∀ g (wf : NfaWF (graphReserve g) g), SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g →
      ∀ report : Report (.single g),
      SourceRelation.Search.run (query:=.single g) (tightSide g wf)
        worker.cap.toNat (worker.deadline.toNat*1000000) (singleObservation svc) = some report →
      Refresh.total parse build (singleCallerTimes svc report parse build).backend
        (singleCallerTimes svc report parse build).extract elapsed 0 < 2^128) :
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
      final 0 = .node "Ok" [emptyPublicPayload (.empty pattern) cfg.settings prepared out times elapsed (timingFit g wf built report model)] ∧
      final RelationValidatorCaller.workerJournal = journal ∧
      ∀ k, runEmptyPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed bf vf)
        s (.str pattern) (form.packet cfg) (11+gas+k) = some (observe final) := by
  obtain ⟨pb,g,t,wf,built,count,lang,ready,reached⟩ :=
    empty_canonical_public_prefix prefixGate texts scope member parsed sized base form s extra parse build width funded
  have adm := admission g built
  obtain ⟨report,model,fuel,journal,vf,gas,final,valid,payload,kept,ran⟩ :=
    empty_public_funded_total wf adm ready publicGate reached e3 traitOk implOk runtime enc elapsed bf
      wf.wordBound (reportGate g built) tailGate checks refreshGate typed (inputs g wf built) (timingFit g wf built)
  have semantic := empty_source_complete (cfg:=cfg) (pattern:=pattern) wf lang svc worker.cap.toNat
    (worker.deadline.toNat*1000000) adm.positive report model
  exact ⟨pb,g,wf,built,report,model,fuel,journal,vf,gas,final,count,semantic,valid,payload,kept,ran⟩

end RegexRel.OneReader.RelationDispatch
