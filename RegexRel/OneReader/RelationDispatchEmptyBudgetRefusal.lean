import RegexRel.OneReader.RelationDispatchEmptyBuildRefusal

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open RustParserRecursive (Parsed)
open SourceMatch.Size (required)
open SourceMatch.Trust
open RustNfaArena (Nfa)
open RelationFrontend (emptyPlan OperandFuel operandFuel)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
open RelationValidatorCaller (TailE3 emptyCode callerJournal validationJournal reportJournal workerJournal record)
open MatchSizeBuilderCalls (requiredRaw builderRaw checkedBudgetRaw checkedBudgetRaw_exact returns_after_path)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

theorem empty_budget_refusal_suffix {img cfg form}
    (gate : BuildRefusalGates img) (base : World) (e3 : TailE3 base)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s start : Store) (owner : s backendOwner = backendValue) (pattern : String) (pb : PublicParserBudget)
    (f : OperandFuel) (expr graph : Val) (n parse build : Nat) (width : parse+build < 2^128)
    (kept : EmptyParsed s start pattern cfg form backendReceiver expr parse)
    (sized : requiredRaw img expr cfg.cap.toNat f.size = some (.node "Ok" [.nat n]))
    (built : builderRaw img expr f.body f.repeatFuel f.depth f.entry = some graph)
    (remaining : checkedBudgetRaw img cfg form (form.packet cfg) (.nat build) = some none) :
    Returns (buildRefusalWorld base img cfg form (emptyPlan pattern pb f) r enc parse build) emptyCode 12 start
      (fun t => BuildRefusalPost s (buildRefusalResult r enc (.node "Empty" []) "regex" cfg .timeout n none parse build)
        (record (record (s callerJournal) 36 graph) 5 expr) (BuildRefusal.expectedLog r enc) t ∧
        t 36 = .released ∧ t 5 = .released) := by
  have configAt : start 994 = form.packet cfg := kept.config
  have backendAt : start 995 = .node "AutomataBackend" [] := kept.backendOwner.trans owner
  have backendRefAt : start 3 = .dynRef "analysis::RelationBackend" 995 [] := kept.backend
  have configRefAt : start 2 = .ref 994 [] := kept.configRef
  have timeAt := kept.parseTime
  have exprAt := kept.expr
  have ownerDrop := e3.dropOwner
  simp only [callerJournal] at ownerDrop
  have reportCall (u : Store) := checkedRelationBuildRefusal_exact (form:=form) gate metadata runtime
    (.node "Empty" []) "regex" .timeout n none parse build width rfl rfl u
  simp only [backendReceiver,backendOwner,backendValue,refusalCount,BaseReport.optionValue,refusalTimes,BuilderErrorMessage.tag] at reportCall
  buildRefusalGo [configAt,configRefAt,exprAt,RelationFrontend.config_cap,sized]
  buildRefusalGo []
  buildRefusalGo []
  buildRefusalGo [exprAt,built]
  buildRefusalGo []
  buildRefusalGo [configAt,configRefAt,remaining,MatchRoute.packRemaining]
  buildRefusalGo [MatchRoute.packRemaining]
  buildRefusalGo [configAt,configRefAt,backendAt,backendRefAt,timeAt,reportCall]
  buildRefusalGo []
  buildRefusalGo [ownerDrop]
  buildRefusalGo [ownerDrop,exprAt]
  have cl : start 990 = s 990 := kept.callerLog
  have vl : start 991 = s 991 := kept.validatorLog
  have wl : start 993 = s 993 := kept.workerLog
  buildRefusalStop [buildRefusalResult,cl,vl,wl]

/-- Exact public Empty before search when construction exhausted the
deadline: the builder actually ran, the remaining-budget body actually
returned None, and the original graph/AST retirement occurs. -/
theorem canonical_empty_budget_refusal {img cfg}
    (publicGate : emptyPublicGate img = true) (children : RelationFrontend.ChildChecks img)
    (gate : BuildRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts) (tree : Parsed)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree) (n : Nat)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (extra parse build : Nat) (width : parse+build < 2^128)
    (timeout : SourceMatch.Guarded.remaining cfg build = none) :
    ∃ pb g fuel obs, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
      obs.result = .node "Ok" [buildRefusalResult r enc (.node "Empty" []) "regex" cfg .timeout n none parse build] ∧
      obs.callerDrops = record (record (s callerJournal) 36 (BuilderEntry.encodeNfa g)) 5 (ParserGroup.modelValue tree.expr) ∧
      obs.validationDrops = s validationJournal ∧ obs.reportDrops = BuildRefusal.expectedLog r enc ∧ obs.worker = s workerJournal ∧
      ∀ k, runEmptyPublic img (buildRefusalWorld base img cfg form (emptyPlan pattern pb (operandFuel tree extra)) r enc parse build)
        (refusalSeed s) (.str pattern) (form.packet cfg) (fuel+k) = some obs := by
  obtain ⟨pb,ran⟩ := checkedReportParse_accepts children.parser cfg form texts scope pattern member tree parsed
  obtain ⟨g,built,_,_,_⟩ := TimedWorker.canonicalGraph parsed sized scope.cap.2
  let f := operandFuel tree extra
  let entered := emptyEntered (refusalSeed s) (.str pattern) (form.packet cfg)
  let expr := ParserGroup.modelValue tree.expr
  have owner : entered backendOwner = backendValue :=
    (emptyEntered_preservation (refusalSeed s) (.str pattern) (form.packet cfg)).1
  obtain ⟨start,reached,kept⟩ := empty_build_parsed (buildRefusalBase base img cfg form r enc) img cfg form
    entered pattern backendReceiver expr pb f parse build ran
  have bound := RelationFrontend.operand_required children.size cfg tree extra n sized
  have graph := RelationFrontend.operand_builder parsed sized scope.cap.2 children.builderEntry children.builderBody extra built
  have remaining := checkedBudgetRaw_exact children.budget cfg form build (by omega)
  rw [timeout] at remaining
  have tail := empty_budget_refusal_suffix gate base e3 r enc metadata runtime entered start owner pattern pb f expr
    (BuilderEntry.encodeNfa g) n parse build width kept bound graph remaining
  obtain ⟨fuel,t,post,exec⟩ := returns_after_path [1,2,5] reached tail
  have logs := (emptyEntered_preservation (refusalSeed s) (.str pattern) (form.packet cfg)).2
  refine ⟨pb,g,fuel,observe t,built,post.1.1,?_,?_,post.1.2.2.2.1,?_,?_⟩
  · have cl : entered callerJournal = s callerJournal := logs.1.trans (by rfl)
    exact post.1.2.1.trans (congrArg (fun log => record (record log 36 (BuilderEntry.encodeNfa g)) 5 expr) cl)
  · exact post.1.2.2.1.trans (logs.2.1.trans (by rfl))
  · exact post.1.2.2.2.2.trans (logs.2.2.2.trans (by rfl))
  · intro k
    rw [runEmptyPublic_exact publicGate]
    exact congrArg (Option.map observe) (exec k)

end RegexRel.OneReader.RelationDispatch
