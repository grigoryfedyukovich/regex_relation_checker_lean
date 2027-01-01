import RegexRel.OneReader.RelationDispatchProductCanonicalPublic
import RegexRel.OneReader.RelationDispatchCanonicalService

/-! Canonical product success under shared, graph-independent services and clocks. -/
namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa NfaWF interpret)
open RustSearchMachine (ProductQuery)
open RustSearchDriver (Report)
open RustNfaBackend (BackendReport)
open TimedWorker (graphReserve)
open RelationSearch
open RelationFrontend (FrontendPlan binaryPrefixCheck)
open SourceMatch.Size (required)
open SourceMatch.Trust
open MatchRelA4BaseReport (Runtime Value)
open RelationOutcomeCaller (ReportInputs)
open RelationValidatorCaller (TailE3 binaryTailCheck)
open MatchValidatorService (ReplayChecks)
open RegexAbsenceCertificate (Prepared)
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

/-- A funded canonical product request returns the exact source report
and validated native payload, with an actual uniform-fuel whole public
execution and the old YES/NO/minimum-witness semantics. -/
theorem canonical_binary_public_admitted {img : Array String} {cfg worker : NativeConfig}
    {left right : String} {lt rt : Parsed} {ln rn : Nat}
    (prefixGate : binaryPrefixCheck img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (leftMember : left ∈ texts) (rightMember : right ∈ texts)
    (leftParsed : SourceMatch.Guarded.parse cfg left = .ok lt)
    (rightParsed : SourceMatch.Guarded.parse cfg right = .ok rt)
    (leftSized : required lt.expr cfg.cap.toNat = .ok ln)
    (rightSized : required rt.expr cfg.cap.toNat = .ok rn)
    (base : World) (form : ConfigForm) (s : Store) (q : ProductQuery)
    (lextra rextra parse build : Nat)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker)
    (svc : Services) (address : Nat)
    (workerGate : productImageGate img = true)
    (services : CanonicalRelationServices svc address cfg)
    (publicGate : binaryPublicGate img = true)
    (e3 : TailE3 base)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (runtime : Runtime) (enc : Value → Val) (elapsed ef : Nat)
    (reportGate : productReportGate img = true)
    (tailGate : binaryTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (metaFit : ReportBackendMetadata.Fits runtime enc)
    (runtimeFit : ReportAssumptionsAdapter.RuntimeFits runtime enc cfg.settings)
    (width : CanonicalRelationWidth svc parse build elapsed) :
    ∃ plan lg rg, ∃ lw : NfaWF (graphReserve lg) lg, ∃ rw : NfaWF (graphReserve rg) rg,
    ∃ leftBuilt : SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg,
    ∃ rightBuilt : SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg,
    ∃ report : Report (.product q lg rg), ∃ model : SourceRelation.Search.run (query:=.product q lg rg)
      (tightSide lg lw,tightSide rg rw) worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report,
    ∃ fuel journal vf gas final payload,
      let out := RustNfaBackend.project (tightSide lg lw,tightSide rg rw) report
      let times := productCallerTimes svc report parse build
      let checked := RelationAlphabet.checkedServices img address svc
      let built : Prepared := ⟨.product q lg rg,(tightSide lg lw,tightSide rg rw)⟩
      lg.states.length = ln ∧ rg.states.length = rn ∧
      (∀ word, word ∈ (interpret lg lw).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList) ∧
      (∀ word, word ∈ (interpret rg rw).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList) ∧
      RustNfaBackend.SoundReport
        (RustNfaBackend.relationLanguage q (RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
          (RegexSourceLanguage.PatternLanguage cfg.policy right.toList))
        (RustNfaBackend.foundVerdict (.product q lg rg)) out ∧
      SourceRelation.Validation.validate (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw) out = .ok out ∧
      productPublicPayload (.pair q left right) cfg.settings built out times elapsed
          (canonical_product_timing_fit width report) = some payload ∧
      final 0 = .node "Ok" [payload] ∧ final RelationValidatorCaller.workerJournal = journal ∧
      ∀ k, runBinaryPublic img (joinedWorld base img cfg form plan times checked fuel runtime enc elapsed vf ef)
        s (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg) (19+gas+k) = some (observe final) := by
  have buildFit : build < 2^128 := by
    have bounded := width 0
    omega
  exact canonical_binary_public_funded prefixGate texts scope leftMember rightMember leftParsed rightParsed leftSized rightSized
    base form s q lextra rextra parse build buildFit funded svc address
    (fun _ _ lb rb => product_canonical_admitted q workerGate scope services leftParsed rightParsed leftSized rightSized lb rb funded)
    publicGate e3 traitOk implOk runtime enc elapsed ef
    (fun l r _ _ => product_report_gate reportGate q l r) tailGate checks refreshGate typed
    (fun _ _ _ _ _ _ report _ => report_inputs_of_width metaFit runtimeFit (canonical_product_timing_fit width report))
    (fun _ _ _ _ _ _ report _ => canonical_product_timing_fit width report)

end RegexRel.OneReader.RelationDispatch
