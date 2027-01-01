import RegexRel.OneReader.RelationDispatchParserRefusalServices
import RegexRel.OneReader.RelationFrontendEmptyPath

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open RelationFrontend (emptyPlan OperandFuel)
open RelationValidatorCaller (emptyCode callerJournal validationJournal reportJournal workerJournal)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

def ParserRefusalPost (s : Store) (result drops : Val) (t : Store) : Prop :=
  t 0 = result ∧ t callerJournal = drops ∧ t validationJournal = s validationJournal ∧
    t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal

def noOperandFuel : OperandFuel := ⟨0,0,0,0,0⟩

macro "parseRefusalGo" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,parseRefusalWorld,RelationFrontend.world,RelationFrontend.tagNumber,
      emptyPlan,RelationFrontend.binaryPlan,RelationFrontend.configOwner,
      emptyCoreInitial,emptyRawInitial,emptyEntered,emptyEntryFrame,
      binaryCoreInitial,binaryRawInitial,binaryEntered,binaryEntryFrame,
      backendOwner,backendReceiver,backendValue,refusalSeed,refusalStaticRoot,refusalStaticRef,
      refusalStatic,callerJournal,validationJournal,reportJournal,workerJournal,
      parseRefusalBase,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))
macro "parseRefusalStop" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.done rfl rfl (by simp [assignAll] <;> rfl) ?_
   simp [ParserRefusalPost,parseRefusalExpected,emptyCoreInitial,emptyRawInitial,emptyEntered,emptyEntryFrame,
      binaryCoreInitial,binaryRawInitial,binaryEntered,binaryEntryFrame,backendOwner,backendReceiver,backendValue,
      refusalSeed,refusalStaticRoot,refusalStatic,callerJournal,validationJournal,reportJournal,workerJournal,$h,*]))

/-- Entire actual Empty caller parser-refusal path, both error kinds.
The parser result comes from its checked interpreter and the final
report/diagnostic is the independently expected structured result. -/
theorem empty_parse_refusal_returns {img cfg form}
    (gate : ParserRefusalGates img)
    (base : World) (r : Runtime) (enc : Value → Val)
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s : Store) (pattern : String) (pb : PublicParserBudget)
    (parse build : Nat) (width : parse < 2^128)
    (e : FrontendError)
    (ran : checkedReportParse img pb cfg form (.str pattern) (form.packet cfg) =
      some (.node "Err" [FrontendErrors.encoded e])) :
    Returns (parseRefusalWorld base img cfg form (emptyPlan pattern pb noOperandFuel) r enc parse build)
      emptyCode 0 (emptyCoreInitial (refusalSeed s) (.str pattern) (form.packet cfg))
      (ParserRefusalPost s (parseRefusalExpected r enc (.node "Empty" []) "regex" cfg parse e) (s callerJournal)) := by
  have eqGate := (Bool.and_eq_true_iff.mp gate.leaves).1
  have intoGate := (Bool.and_eq_true_iff.mp gate.leaves).2
  have promoted := gate.promotions
  have kindCall (t : Store) :
      checkedErrorKindEq img (FrontendErrors.kindVal e.kind) (.node "Unsupported" []) t =
        some (.bool (decide (e.kind = .unsupported))) := checkedErrorKindEq_model eqGate e.kind .unsupported t
  have kindField : sub (.node "Err" [FrontendErrors.encoded e]) [0,0] = some (FrontendErrors.kindVal e.kind) := rfl
  have reportCall := checkedRelationUnsupported_exact (form:=form) gate metadata runtime (.node "Empty" []) "regex" e parse width rfl rfl
  simp only [backendReceiver,backendOwner,backendValue] at reportCall
  parseRefusalGo []
  parseRefusalGo [ran]
  parseRefusalGo []
  parseRefusalGo [kindField,kindCall,promoted]
  by_cases k : e.kind = .unsupported
  · parseRefusalGo [k]
    parseRefusalGo []
    parseRefusalGo [reportCall]
    parseRefusalGo []
    parseRefusalStop [k]
  · parseRefusalGo [k]
    parseRefusalGo [checkedErrorInto_model intoGate]
    parseRefusalGo []
    parseRefusalStop [k]

/-- The actual public wrapper, including promotion + backend coercion. -/
theorem canonical_empty_parse_refusal {img cfg}
    (publicGate : emptyPublicGate img = true) (parseGate : parserPublicGate img = true)
    (gate : ParserRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts) (e : FrontendError)
    (refusal : SourceMatch.Guarded.parse cfg pattern = .error e)
    (base : World) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val)
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build : Nat) (width : parse < 2^128) :
    ∃ pb fuel obs,
      obs.result = parseRefusalExpected r enc (.node "Empty" []) "regex" cfg parse e ∧
      obs.callerDrops = s callerJournal ∧ obs.validationDrops = s validationJournal ∧
      obs.reportDrops = s reportJournal ∧ obs.worker = s workerJournal ∧
      ∀ k, runEmptyPublic img (parseRefusalWorld base img cfg form (emptyPlan pattern pb noOperandFuel) r enc parse build)
        (refusalSeed s) (.str pattern) (form.packet cfg) (fuel+k) = some obs := by
  obtain ⟨pb,ran⟩ := checkedReportParse_rejects parseGate cfg form texts scope pattern member e refusal
  rw [← reportError_full] at ran
  obtain ⟨fuel,t,post,exec⟩ := empty_parse_refusal_returns gate base r enc metadata runtime s pattern pb parse build width e ran
  refine ⟨pb,fuel,observe t,post.1,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2,?_⟩
  intro k
  rw [runEmptyPublic_exact publicGate,exec k]
  rfl

end RegexRel.OneReader.RelationDispatch
