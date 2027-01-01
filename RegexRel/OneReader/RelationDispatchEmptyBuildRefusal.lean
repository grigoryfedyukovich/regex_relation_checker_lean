import RegexRel.OneReader.RelationDispatchRefusalFrontend

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open RustParserRecursive (Parsed)
open SourceMatch.Size (required Refusal)
open SourceMatch.Trust
open RelationFrontend (emptyPlan OperandFuel operandFuel)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
open RelationValidatorCaller (TailE3 emptyCode callerJournal validationJournal reportJournal workerJournal record)
open MatchSizeBuilderCalls (requiredRaw returns_after_path)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

macro "buildRefusalGo" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,buildRefusalWorld,RelationFrontend.world,RelationFrontend.tagNumber,
      RelationFrontend.emptyPlan,RelationFrontend.binaryPlan,RelationFrontend.configOwner,
      RelationFrontend.binaryOperandLeft,RelationFrontend.binaryOperandRight,RelationFrontend.binaryParseTimer,RelationFrontend.binaryBuildTimer,
      buildRefusalBase,parseRefusalBase,backendOwner,backendReceiver,backendValue,
      callerJournal,validationJournal,reportJournal,workerJournal,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))
macro "buildRefusalStop" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.done rfl rfl (by simp [assignAll] <;> rfl) ?_
   simp [BuildRefusalPost,backendOwner,backendReceiver,backendValue,
      callerJournal,validationJournal,reportJournal,workerJournal,$h,*]))

def buildRefusalResult (r : Runtime) (enc : Value → Val) (q : Val) (role : String)
    (cfg : NativeConfig) (kind : BuilderErrorMessage.Kind) (left : Nat) (right : Option Nat) (parse build : Nat) : Val :=
  relationRefusalShaped r enc q ⟨kind,role,left,right,cfg.settings,parse,build⟩
    (.node "Some" [.str role]) (.node "None" [])

theorem empty_size_refusal_suffix {img cfg form}
    (gate : BuildRefusalGates img) (base : World) (e3 : TailE3 base)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s start : Store) (owner : s backendOwner = backendValue) (pattern : String) (pb : PublicParserBudget)
    (f : OperandFuel) (expr : Val) (parse build : Nat) (width : parse < 2^128)
    (kind : BuilderErrorMessage.Kind)
    (kept : EmptyParsed s start pattern cfg form backendReceiver expr parse)
    (refused : requiredRaw img expr cfg.cap.toNat f.size = some (.node "Err" [BuilderErrorMessage.tag kind])) :
    Returns (buildRefusalWorld base img cfg form (emptyPlan pattern pb f) r enc parse build) emptyCode 12 start
      (fun t => BuildRefusalPost s (buildRefusalResult r enc (.node "Empty" []) "regex" cfg kind 0 none parse 0)
        (record (s callerJournal) 5 expr) (BuildRefusal.expectedLog r enc) t ∧ t 5 = .released) := by
  have configAt : start 994 = form.packet cfg := kept.config
  have backendAt : start 995 = .node "AutomataBackend" [] := kept.backendOwner.trans owner
  have backendRefAt : start 3 = .dynRef "analysis::RelationBackend" 995 [] := kept.backend
  have configRefAt : start 2 = .ref 994 [] := kept.configRef
  have timeAt := kept.parseTime
  have exprAt := kept.expr
  have ownerDrop := e3.dropOwner
  simp only [callerJournal] at ownerDrop
  have reportCall (u : Store) := checkedRelationBuildRefusal_exact (form:=form) gate metadata runtime
    (.node "Empty" []) "regex" kind 0 none parse 0 (by simpa using width) rfl rfl u
  simp only [backendReceiver,backendOwner,backendValue,refusalCount,BaseReport.optionValue,refusalTimes] at reportCall
  buildRefusalGo [configAt,configRefAt,exprAt,RelationFrontend.config_cap,refused]
  buildRefusalGo []
  buildRefusalGo [configAt,configRefAt,backendAt,backendRefAt,timeAt,reportCall]
  buildRefusalGo []
  buildRefusalGo [ownerDrop,exprAt]
  have cl : start 990 = s 990 := kept.callerLog
  have vl : start 991 = s 991 := kept.validatorLog
  have wl : start 993 = s 993 := kept.workerLog
  buildRefusalStop [buildRefusalResult,cl,vl,wl]

/-- Empty public route: an actual source size refusal creates the exact
construction-refusal report and retires only the already owned AST. -/
theorem canonical_empty_size_refusal {img cfg}
    (publicGate : emptyPublicGate img = true) (parseGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (gate : BuildRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts) (tree : Parsed)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree) (why : Refusal)
    (refusal : required tree.expr cfg.cap.toNat = .error why)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val) (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (extra parse build : Nat) (width : parse < 2^128) :
    ∃ pb fuel obs,
      obs.result = .node "Ok" [buildRefusalResult r enc (.node "Empty" []) "regex" cfg (MatchSizeRefusal.kindOf why) 0 none parse 0] ∧
      obs.callerDrops = record (s callerJournal) 5 (ParserGroup.modelValue tree.expr) ∧
      obs.validationDrops = s validationJournal ∧ obs.reportDrops = BuildRefusal.expectedLog r enc ∧ obs.worker = s workerJournal ∧
      ∀ k, runEmptyPublic img (buildRefusalWorld base img cfg form (emptyPlan pattern pb (operandFuel tree extra)) r enc parse build)
        (refusalSeed s) (.str pattern) (form.packet cfg) (fuel+k) = some obs := by
  obtain ⟨pb,ran⟩ := checkedReportParse_accepts parseGate cfg form texts scope pattern member tree parsed
  let f := operandFuel tree extra
  let entered := emptyEntered (refusalSeed s) (.str pattern) (form.packet cfg)
  let w := buildRefusalWorld base img cfg form (emptyPlan pattern pb f) r enc parse build
  let expr := ParserGroup.modelValue tree.expr
  have owner : entered backendOwner = backendValue :=
    (emptyEntered_preservation (refusalSeed s) (.str pattern) (form.packet cfg)).1
  obtain ⟨start,reached,kept⟩ := empty_build_parsed (buildRefusalBase base img cfg form r enc) img cfg form
    entered pattern backendReceiver expr pb f parse build ran
  have tail := empty_size_refusal_suffix gate base e3 r enc metadata runtime entered start owner pattern pb f expr parse build width
    (MatchSizeRefusal.kindOf why) kept (operand_required_refused sizeGate cfg tree extra why refusal)
  have full := returns_after_path [1,2,5] reached tail
  obtain ⟨fuel,t,post,exec⟩ := full
  have logs := (emptyEntered_preservation (refusalSeed s) (.str pattern) (form.packet cfg)).2
  refine ⟨pb,fuel,observe t,post.1.1,?_,?_,post.1.2.2.2.1,?_,?_⟩
  · have cl : entered callerJournal = s callerJournal := logs.1.trans (by rfl)
    exact post.1.2.1.trans (congrArg (fun log => record log 5 expr) cl)
  · exact post.1.2.2.1.trans (logs.2.1.trans (by rfl))
  · exact post.1.2.2.2.2.trans (logs.2.2.2.trans (by rfl))
  · intro k
    rw [runEmptyPublic_exact publicGate]
    exact congrArg (Option.map observe) (exec k)

end RegexRel.OneReader.RelationDispatch
