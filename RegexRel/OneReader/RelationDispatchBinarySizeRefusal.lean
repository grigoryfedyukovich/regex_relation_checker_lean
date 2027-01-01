import RegexRel.OneReader.RelationDispatchEmptyBuildRefusal

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open RustParserRecursive (Parsed)
open RustSearchMachine (ProductQuery)
open SourceMatch.Size (required Refusal)
open SourceMatch.Trust
open RelationFrontend (binaryPlan rightParser OperandFuel operandFuel BinaryParsed)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
open RelationValidatorCaller (TailE3 binaryCode callerJournal validationJournal reportJournal workerJournal record)
open MatchSizeBuilderCalls (requiredRaw returns_after_path)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

inductive BinarySizeArm where
  | left
  | right (leftCount : Nat)

def BinarySizeArm.role : BinarySizeArm → String
  | .left => "left"
  | .right _ => "right"

def BinarySizeArm.count : BinarySizeArm → Nat
  | .left => 0
  | .right n => n

def BinarySizeArm.returns (arm : BinarySizeArm) (left right : Option Val) (kind : BuilderErrorMessage.Kind) : Prop :=
  match arm with
  | .left => left = some (.node "Err" [BuilderErrorMessage.tag kind])
  | .right n => left = some (.node "Ok" [.nat n]) ∧ right = some (.node "Err" [BuilderErrorMessage.tag kind])

/-- Both original size-refusal arms. Left size is checked first; no
right size callback is assumed when that first check refuses. -/
theorem binary_size_refusal_suffix {img cfg form}
    (gate : BuildRefusalGates img) (base : World) (e3 : TailE3 base)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s start : Store) (owner : s backendOwner = backendValue) (q : ProductQuery) (left right : String)
    (lp rp : PublicParserBudget) (lf rf : OperandFuel) (le re : Val)
    (parse build : Nat) (width : parse < 2^128) (arm : BinarySizeArm) (kind : BuilderErrorMessage.Kind)
    (kept : BinaryParsed s start q left right cfg form backendReceiver le re parse)
    (refused : arm.returns (requiredRaw img le cfg.cap.toNat lf.size) (requiredRaw img re cfg.cap.toNat rf.size) kind) :
    Returns (buildRefusalWorld base img cfg form (binaryPlan left right lp rp lf rf) r enc parse build) binaryCode 30 start
      (fun t => BuildRefusalPost s (buildRefusalResult r enc (RelationValidator.queryValue q) arm.role cfg kind arm.count none parse 0)
        (record (record (s callerJournal) 34 re) 19 le) (BuildRefusal.expectedLog r enc) t ∧ t 34 = .released ∧ t 19 = .released) := by
  have keep := kept.toBinaryKeep
  have configAt : start 994 = form.packet cfg := keep.config
  have backendAt : start 995 = .node "AutomataBackend" [] := keep.backendOwner.trans owner
  have backendRefAt : start 5 = .dynRef "analysis::RelationBackend" 995 [] := keep.backend
  have configRefAt : start 4 = .ref 994 [] := keep.configRef
  have queryAt := keep.query
  have timeAt := kept.parseTime
  have leftAt := kept.exprLeft
  have rightAt := kept.exprRight
  have ownerDrop := e3.dropOwner
  simp only [callerJournal] at ownerDrop
  have cl : start 990 = s 990 := keep.callerLog
  have vl : start 991 = s 991 := keep.validationLog
  have wl : start 993 = s 993 := keep.workerLog
  cases arm with
  | left =>
    have sl : requiredRaw img le cfg.cap.toNat lf.size = some (.node "Err" [BuilderErrorMessage.tag kind]) := refused
    have reportCall (u : Store) := checkedRelationBuildRefusal_exact (form:=form) gate metadata runtime (RelationValidator.queryValue q)
      "left" kind 0 none parse 0 (by simpa using width) (binary_query_tag q) (binary_left_role q) u
    simp only [backendReceiver,backendOwner,backendValue,refusalCount,BaseReport.optionValue,refusalTimes] at reportCall
    buildRefusalGo [configAt,configRefAt,leftAt,RelationFrontend.config_cap,sl]
    buildRefusalGo []
    buildRefusalGo [configAt,configRefAt,backendAt,backendRefAt,queryAt,timeAt,reportCall]
    buildRefusalGo []
    buildRefusalGo [ownerDrop,rightAt]
    buildRefusalGo [ownerDrop,leftAt]
    buildRefusalStop [buildRefusalResult,BinarySizeArm.role,BinarySizeArm.count,cl,vl,wl]
  | right n =>
    obtain ⟨sl,sr⟩ := refused
    have reportCall (u : Store) := checkedRelationBuildRefusal_exact (form:=form) gate metadata runtime (RelationValidator.queryValue q)
      "right" kind n none parse 0 (by simpa using width) (binary_query_tag q) (binary_right_role q) u
    simp only [backendReceiver,backendOwner,backendValue,refusalCount,BaseReport.optionValue,refusalTimes] at reportCall
    buildRefusalGo [configAt,configRefAt,leftAt,RelationFrontend.config_cap,sl]
    buildRefusalGo []
    buildRefusalGo [configAt,configRefAt,rightAt,RelationFrontend.config_cap,sr]
    buildRefusalGo []
    buildRefusalGo [configAt,configRefAt,backendAt,backendRefAt,queryAt,timeAt,reportCall]
    buildRefusalGo []
    buildRefusalGo [ownerDrop,rightAt]
    buildRefusalGo [ownerDrop,leftAt]
    buildRefusalStop [buildRefusalResult,BinarySizeArm.role,BinarySizeArm.count,cl,vl,wl]

def BinarySizeArm.source (arm : BinarySizeArm) (cfg : NativeConfig) (lt rt : Parsed) (why : Refusal) : Prop :=
  match arm with
  | .left => required lt.expr cfg.cap.toNat = .error why
  | .right n => required lt.expr cfg.cap.toNat = .ok n ∧ required rt.expr cfg.cap.toNat = .error why

/-- The actual public product size-refusal path, after both guarded source
parses, for the first rejected size. Neither a built graph nor a worker
answer is supplied. -/
theorem canonical_binary_size_refusal {img cfg}
    (publicGate : binaryPublicGate img = true) (parseGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (gate : BuildRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (lt rt : Parsed) (pl : SourceMatch.Guarded.parse cfg left = .ok lt) (pr : SourceMatch.Guarded.parse cfg right = .ok rt)
    (arm : BinarySizeArm) (why : Refusal) (first : arm.source cfg lt rt why)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (lextra rextra parse build : Nat) (width : parse < 2^128) :
    ∃ lp rp fuel obs,
      obs.result = .node "Ok" [buildRefusalResult r enc (RelationValidator.queryValue q) arm.role cfg (MatchSizeRefusal.kindOf why) arm.count none parse 0] ∧
      obs.callerDrops = record (record (s callerJournal) 34 (ParserGroup.modelValue rt.expr)) 19 (ParserGroup.modelValue lt.expr) ∧
      obs.validationDrops = s validationJournal ∧ obs.reportDrops = BuildRefusal.expectedLog r enc ∧ obs.worker = s workerJournal ∧
      ∀ k, runBinaryPublic img (buildRefusalWorld base img cfg form (binaryPlan left right lp rp (operandFuel lt lextra) (operandFuel rt rextra)) r enc parse build)
        (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg) (fuel+k) = some obs := by
  obtain ⟨lp,ranL⟩ := checkedReportParse_accepts parseGate cfg form texts scope left lm lt pl
  obtain ⟨rp,ranR⟩ := checkedReportParse_accepts parseGate cfg form texts scope right rm rt pr
  have ranRight := RelationFrontend.rightParser_accepts form pl pr ranL ranR
  let lf := operandFuel lt lextra
  let rf := operandFuel rt rextra
  let entered := binaryEntered (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)
  let le := ParserGroup.modelValue lt.expr
  let re := ParserGroup.modelValue rt.expr
  have owner : entered backendOwner = backendValue :=
    (binaryEntered_preservation (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)).1
  obtain ⟨start,reached,kept⟩ := binary_build_parsed (buildRefusalBase base img cfg form r enc) img cfg form entered
    q left right backendReceiver le re lp rp lf rf parse build ranL ranRight
  have refused : arm.returns (requiredRaw img le cfg.cap.toNat lf.size) (requiredRaw img re cfg.cap.toNat rf.size) (MatchSizeRefusal.kindOf why) := by
    cases arm with
    | left => exact operand_required_refused sizeGate cfg lt lextra why first
    | right n =>
      exact ⟨RelationFrontend.operand_required sizeGate cfg lt lextra n first.1,
        operand_required_refused sizeGate cfg rt rextra why first.2⟩
  have tail := binary_size_refusal_suffix gate base e3 r enc metadata runtime entered start owner q left right lp rp lf rf le re
    parse build width arm (MatchSizeRefusal.kindOf why) kept refused
  obtain ⟨fuel,t,post,exec⟩ := returns_after_path [2,3,9,10,11,14,21,23] reached tail
  have logs := (binaryEntered_preservation (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)).2
  refine ⟨lp,rp,fuel,observe t,post.1.1,?_,?_,post.1.2.2.2.1,?_,?_⟩
  · have cl : entered callerJournal = s callerJournal := logs.1.trans (by rfl)
    exact post.1.2.1.trans (congrArg (fun log => record (record log 34 re) 19 le) cl)
  · exact post.1.2.2.1.trans (logs.2.1.trans (by rfl))
  · exact post.1.2.2.2.2.trans (logs.2.2.2.trans (by rfl))
  · intro k
    rw [runBinaryPublic_exact publicGate]
    exact congrArg (Option.map observe) (exec k)

end RegexRel.OneReader.RelationDispatch
