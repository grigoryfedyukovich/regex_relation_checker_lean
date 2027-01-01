import RegexRel.OneReader.RelationDispatchBinarySizeRefusal
import RegexRel.OneReader.RelationDispatchEmptyBudgetRefusal

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open RustParserRecursive (Parsed)
open RustSearchMachine (ProductQuery)
open SourceMatch.Size (required)
open SourceMatch.Trust
open RelationFrontend (binaryPlan OperandFuel operandFuel BinaryParsed Reaches)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
open RelationValidatorCaller (TailE3 binaryCode callerJournal validationJournal reportJournal workerJournal record)
open MatchSizeBuilderCalls (requiredRaw builderRaw checkedBudgetRaw checkedBudgetRaw_exact returns_after_path)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

structure BinaryUnfunded (s t : Store) (q : ProductQuery) (left right : String)
    (cfg : NativeConfig) (form : ConfigForm) (backend le re lg rg : Val)
    (ln rn parse build : Nat) extends BinaryParsed s t q left right cfg form backend le re parse : Prop where
  graphLeft : t 74 = lg
  graphRight : t 76 = rg
  sizeLeft : t 55 = .nat ln
  sizeRight : t 66 = .nat rn
  buildTime : t 78 = .nat build
  remaining : t 87 = .node "None" []

/-- Exact actual dual build and remaining-budget switch when no time
remains. The two live graphs retain their checked values at bb46. -/
theorem binary_unfunded_prefix (base : World) (image : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s start : Store) (q : ProductQuery) (left right : String)
    (backend le re lg rg : Val)
    (lp rp : PublicParserBudget) (lf rf : OperandFuel) (ln rn parse build : Nat)
    (kept : BinaryParsed s start q left right cfg form backend le re parse)
    (sl : requiredRaw image le cfg.cap.toNat lf.size = some (.node "Ok" [.nat ln]))
    (sr : requiredRaw image re cfg.cap.toNat rf.size = some (.node "Ok" [.nat rn]))
    (bl : builderRaw image le lf.body lf.repeatFuel lf.depth lf.entry = some lg)
    (br : builderRaw image re rf.body rf.repeatFuel rf.depth rf.entry = some rg)
    (remaining : checkedBudgetRaw image cfg form (form.packet cfg) (.nat build) = some none) :
    Reaches (RelationFrontend.world base image cfg form (binaryPlan left right lp rp lf rf) parse build)
      binaryCode [30,31,33,35,37,39,40,41,42,44,46] start
      (fun t => BinaryUnfunded s t q left right cfg form backend le re lg rg ln rn parse build) := by
  have keep := kept.toBinaryKeep
  have configAt : start 994 = form.packet cfg := keep.config
  binaryBlock [configAt,keep.configRef,keep.config,RelationFrontend.config_cap,kept.exprLeft,sl]
  binaryBlock []
  binaryBlock [configAt,keep.configRef,keep.config,RelationFrontend.config_cap,kept.exprRight,sr]
  binaryBlock []
  binaryBlock []
  binaryBlock [kept.exprLeft,bl]
  binaryBlock [kept.exprRight,br]
  binaryBlock []
  binaryBlock [configAt,keep.configRef,keep.config,remaining,MatchRoute.packRemaining]
  binaryBlock [MatchRoute.packRemaining]
  apply Reaches.stop
  constructor
  · constructor
    · constructor <;> simp [keep.query,keep.left,keep.right,keep.configRef,keep.backend,keep.config,
        keep.callerLog,keep.validationLog,keep.reportLog,keep.workerLog,keep.backendOwner,
        RelationFrontend.configOwner,callerJournal,validationJournal,reportJournal,workerJournal] <;>
        first | exact keep.config | exact keep.callerLog | exact keep.validationLog | exact keep.reportLog | exact keep.workerLog
    · simp [kept.exprLeft]
    · simp [kept.exprRight]
    · simp [kept.parseTime]
  all_goals rfl

/-- Actual unfunded suffix: a construction timeout report and four owner
retirements in original compiler order. No worker call occurs. -/
theorem binary_budget_refusal_suffix {img cfg form}
    (gate : BuildRefusalGates img) (base : World) (e3 : TailE3 base)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s start : Store) (owner : s backendOwner = backendValue) (q : ProductQuery) (left right : String)
    (lp rp : PublicParserBudget) (lf rf : OperandFuel) (le re lg rg : Val)
    (ln rn parse build : Nat) (width : parse+build < 2^128)
    (kept : BinaryUnfunded s start q left right cfg form backendReceiver le re lg rg ln rn parse build) :
    Returns (buildRefusalWorld base img cfg form (binaryPlan left right lp rp lf rf) r enc parse build) binaryCode 46 start
      (fun t => BuildRefusalPost s (buildRefusalResult r enc (RelationValidator.queryValue q) "right" cfg .timeout ln (some rn) parse build)
        (record (record (record (record (s callerJournal) 76 rg) 74 lg) 34 re) 19 le)
        (BuildRefusal.expectedLog r enc) t ∧ t 76 = .released ∧ t 74 = .released ∧ t 34 = .released ∧ t 19 = .released) := by
  have keep := kept.toBinaryParsed.toBinaryKeep
  have configAt : start 994 = form.packet cfg := keep.config
  have backendAt : start 995 = .node "AutomataBackend" [] := keep.backendOwner.trans owner
  have backendRefAt : start 5 = .dynRef "analysis::RelationBackend" 995 [] := keep.backend
  have configRefAt : start 4 = .ref 994 [] := keep.configRef
  have queryAt := keep.query
  have timeAt := kept.parseTime
  have buildAt := kept.buildTime
  have lnAt := kept.sizeLeft
  have rnAt := kept.sizeRight
  have leftAt := kept.exprLeft
  have rightAt := kept.exprRight
  have lgAt := kept.graphLeft
  have rgAt := kept.graphRight
  have ownerDrop := e3.dropOwner
  simp only [callerJournal] at ownerDrop
  have cl : start 990 = s 990 := keep.callerLog
  have vl : start 991 = s 991 := keep.validationLog
  have wl : start 993 = s 993 := keep.workerLog
  have reportCall (u : Store) := checkedRelationBuildRefusal_exact (form:=form) gate metadata runtime (RelationValidator.queryValue q)
    "right" .timeout ln (some rn) parse build width (binary_query_tag q) (binary_right_role q) u
  simp only [backendReceiver,backendOwner,backendValue,refusalCount,BaseReport.optionValue,refusalTimes,BuilderErrorMessage.tag] at reportCall
  buildRefusalGo [configAt,configRefAt,backendAt,backendRefAt,queryAt,timeAt,buildAt,lnAt,rnAt,reportCall]
  buildRefusalGo []
  buildRefusalGo [ownerDrop,rgAt]
  buildRefusalGo [ownerDrop,lgAt]
  buildRefusalGo [ownerDrop,rightAt]
  buildRefusalGo [ownerDrop,leftAt]
  buildRefusalStop [buildRefusalResult,cl,vl,wl]

/-- The entire actual public product route on insufficient build time.
Both canonical graph creations, both checked size gates, and the original
remaining-time body precede the report. -/
theorem canonical_binary_budget_refusal {img cfg}
    (publicGate : binaryPublicGate img = true) (children : RelationFrontend.ChildChecks img)
    (gate : BuildRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (lt rt : Parsed) (pl : SourceMatch.Guarded.parse cfg left = .ok lt) (pr : SourceMatch.Guarded.parse cfg right = .ok rt)
    (ln rn : Nat) (sl : required lt.expr cfg.cap.toNat = .ok ln) (sr : required rt.expr cfg.cap.toNat = .ok rn)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (lextra rextra parse build : Nat) (width : parse+build < 2^128)
    (timeout : SourceMatch.Guarded.remaining cfg build = none) :
    ∃ lp rp lg rg fuel obs,
      SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg ∧ SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg ∧
      obs.result = .node "Ok" [buildRefusalResult r enc (RelationValidator.queryValue q) "right" cfg .timeout ln (some rn) parse build] ∧
      obs.callerDrops = record (record (record (record (s callerJournal) 76 (BuilderEntry.encodeNfa rg)) 74 (BuilderEntry.encodeNfa lg))
        34 (ParserGroup.modelValue rt.expr)) 19 (ParserGroup.modelValue lt.expr) ∧
      obs.validationDrops = s validationJournal ∧ obs.reportDrops = BuildRefusal.expectedLog r enc ∧ obs.worker = s workerJournal ∧
      ∀ k, runBinaryPublic img (buildRefusalWorld base img cfg form (binaryPlan left right lp rp (operandFuel lt lextra) (operandFuel rt rextra)) r enc parse build)
        (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg) (fuel+k) = some obs := by
  obtain ⟨lp,ranL⟩ := checkedReportParse_accepts children.parser cfg form texts scope left lm lt pl
  obtain ⟨rp,ranR⟩ := checkedReportParse_accepts children.parser cfg form texts scope right rm rt pr
  have ranRight := RelationFrontend.rightParser_accepts form pl pr ranL ranR
  obtain ⟨lg,lBuilt,_,_,_⟩ := TimedWorker.canonicalGraph pl sl scope.cap.2
  obtain ⟨rg,rBuilt,_,_,_⟩ := TimedWorker.canonicalGraph pr sr scope.cap.2
  let lf := operandFuel lt lextra
  let rf := operandFuel rt rextra
  let entered := binaryEntered (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)
  let le := ParserGroup.modelValue lt.expr
  let re := ParserGroup.modelValue rt.expr
  have owner : entered backendOwner = backendValue :=
    (binaryEntered_preservation (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)).1
  obtain ⟨start,reached,kept⟩ := binary_build_parsed (buildRefusalBase base img cfg form r enc) img cfg form entered
    q left right backendReceiver le re lp rp lf rf parse build ranL ranRight
  have leftSize := RelationFrontend.operand_required children.size cfg lt lextra ln sl
  have rightSize := RelationFrontend.operand_required children.size cfg rt rextra rn sr
  have leftGraph := RelationFrontend.operand_builder pl sl scope.cap.2 children.builderEntry children.builderBody lextra lBuilt
  have rightGraph := RelationFrontend.operand_builder pr sr scope.cap.2 children.builderEntry children.builderBody rextra rBuilt
  have remaining := checkedBudgetRaw_exact children.budget cfg form build (by omega)
  rw [timeout] at remaining
  obtain ⟨middle,prefixPath,unfunded⟩ := binary_unfunded_prefix (buildRefusalBase base img cfg form r enc) img cfg form
    entered start q left right backendReceiver le re (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) lp rp lf rf
    ln rn parse build kept leftSize rightSize leftGraph rightGraph remaining
  have tail := binary_budget_refusal_suffix gate base e3 r enc metadata runtime entered middle owner q left right lp rp lf rf le re
    (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) ln rn parse build width unfunded
  have afterParsed := returns_after_path [31,33,35,37,39,40,41,42,44] prefixPath tail
  obtain ⟨fuel,t,post,exec⟩ := returns_after_path [2,3,9,10,11,14,21,23] reached afterParsed
  have logs := (binaryEntered_preservation (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)).2
  refine ⟨lp,rp,lg,rg,fuel,observe t,lBuilt,rBuilt,post.1.1,?_,?_,post.1.2.2.2.1,?_,?_⟩
  · have cl : entered callerJournal = s callerJournal := logs.1.trans (by rfl)
    exact post.1.2.1.trans (congrArg (fun log => record (record (record (record log 76 (BuilderEntry.encodeNfa rg)) 74 (BuilderEntry.encodeNfa lg)) 34 re) 19 le) cl)
  · exact post.1.2.2.1.trans (logs.2.1.trans (by rfl))
  · exact post.1.2.2.2.2.trans (logs.2.2.2.trans (by rfl))
  · intro k
    rw [runBinaryPublic_exact publicGate]
    exact congrArg (Option.map observe) (exec k)

end RegexRel.OneReader.RelationDispatch
