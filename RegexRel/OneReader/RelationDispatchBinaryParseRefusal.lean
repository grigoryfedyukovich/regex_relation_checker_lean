import RegexRel.OneReader.RelationDispatchEmptyParseRefusal
import RegexRel.OneReader.RelationFrontendBinaryBase

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open RustSearchMachine (ProductQuery)
open RelationFrontend (binaryPlan rightParser)
open RelationValidatorCaller (binaryCode callerJournal validationJournal reportJournal workerJournal TailE3)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

def binaryRefusalInit (s : Store) (q : ProductQuery) (left right : String) (cfg : NativeConfig) (form : ConfigForm) :=
  binaryCoreInitial (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg)

def binaryRefusalStarted (s : Store) (q : ProductQuery) (left right : String) (cfg : NativeConfig) (form : ConfigForm) :=
  ((binaryRefusalInit s q left right cfg form).set 7 (.nat (RelationFrontend.tagNumber (RelationClassifier.queryTag q)))).set 6 (.bool true)

theorem binary_query_tag (q : ProductQuery) : relationQueryTag (RelationValidator.queryValue q) = true := by cases q <;> rfl
theorem binary_left_role (q : ProductQuery) : refusalRole (RelationValidator.queryValue q) "left" = true := by cases q <;> rfl
theorem binary_right_role (q : ProductQuery) : refusalRole (RelationValidator.queryValue q) "right" = true := by cases q <;> rfl

/-- Both parser-error arms share the actual query gate bb0→2→3→9. -/
theorem binary_refusal_start {w : World} (tags : w.tagNumber = RelationFrontend.tagNumber)
    (s : Store) (q : ProductQuery) (l r : String) (cfg : NativeConfig) (form : ConfigForm)
    (P : Store → Prop)
    (tail : Returns w binaryCode 9 (binaryRefusalStarted s q l r cfg form) P) :
    Returns w binaryCode 0 (binaryRefusalInit s q l r cfg form) P := by
  let init := binaryRefusalInit s q l r cfg form
  let started := init.set 7 (.nat (RelationFrontend.tagNumber (RelationClassifier.queryTag q)))
  have h0 : advance w binaryCode[0] init = some (2,started) := by
    cases q <;> simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      binaryCode,init,started,binaryRefusalInit,binaryCoreInitial,binaryEntered,binaryEntryFrame,binaryRawInitial,
      RelationValidator.queryValue,RelationClassifier.queryTag,tags,RelationFrontend.tagNumber] <;> rfl
  have h2 : advance w binaryCode[2] started = some (3,binaryRefusalStarted s q l r cfg form) := rfl
  have h3 : advance w binaryCode[3] (binaryRefusalStarted s q l r cfg form) =
      some (9,binaryRefusalStarted s q l r cfg form) := rfl
  exact Returns.back rfl (by decide) h0 (Returns.back rfl (by decide) h2 (Returns.back rfl (by decide) h3 tail))

theorem binary_left_parse_refusal_returns {img cfg form}
    (gate : ParserRefusalGates img)
    (base : World) (r : Runtime) (enc : Value → Val)
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s : Store) (q : ProductQuery) (left right : String) (lp rp : PublicParserBudget)
    (parse build : Nat) (width : parse < 2^128)
    (e : FrontendError)
    (ran : checkedReportParse img lp cfg form (.str left) (form.packet cfg) =
      some (.node "Err" [FrontendErrors.encoded e])) :
    Returns (parseRefusalWorld base img cfg form (binaryPlan left right lp rp noOperandFuel noOperandFuel) r enc parse build)
      binaryCode 0 (binaryRefusalInit s q left right cfg form)
      (ParserRefusalPost s (parseRefusalExpected r enc (RelationValidator.queryValue q) "left" cfg parse e) (s callerJournal)) := by
  apply binary_refusal_start rfl
  have eqGate := (Bool.and_eq_true_iff.mp gate.leaves).1
  have intoGate := (Bool.and_eq_true_iff.mp gate.leaves).2
  have promoted := gate.promotions
  have kindCall (t : Store) :
      checkedErrorKindEq img (FrontendErrors.kindVal e.kind) (.node "Unsupported" []) t =
        some (.bool (decide (e.kind = .unsupported))) := checkedErrorKindEq_model eqGate e.kind .unsupported t
  have kindField : sub (.node "Err" [FrontendErrors.encoded e]) [0,0] = some (FrontendErrors.kindVal e.kind) := rfl
  have reportCall := checkedRelationUnsupported_exact (form:=form) gate metadata runtime (RelationValidator.queryValue q) "left" e parse width
    (binary_query_tag q) (binary_left_role q)
  simp only [backendReceiver,backendOwner,backendValue] at reportCall
  parseRefusalGo [binaryRefusalStarted,binaryRefusalInit]
  parseRefusalGo [binaryRefusalStarted,binaryRefusalInit,ran]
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

theorem canonical_binary_left_parse_refusal {img cfg}
    (publicGate : binaryPublicGate img = true) (parseGate : parserPublicGate img = true)
    (gate : ParserRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (member : left ∈ texts) (e : FrontendError)
    (refusal : SourceMatch.Guarded.parse cfg left = .error e)
    (base : World) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val)
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build : Nat) (width : parse < 2^128) :
    ∃ lp fuel obs,
      obs.result = parseRefusalExpected r enc (RelationValidator.queryValue q) "left" cfg parse e ∧
      obs.callerDrops = s callerJournal ∧ obs.validationDrops = s validationJournal ∧
      obs.reportDrops = s reportJournal ∧ obs.worker = s workerJournal ∧
      ∀ k, runBinaryPublic img (parseRefusalWorld base img cfg form (binaryPlan left right lp lp noOperandFuel noOperandFuel) r enc parse build)
        (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg) (fuel+k) = some obs := by
  obtain ⟨pb,ran⟩ := checkedReportParse_rejects parseGate cfg form texts scope left member e refusal
  rw [← reportError_full] at ran
  obtain ⟨fuel,t,post,exec⟩ := binary_left_parse_refusal_returns gate base r enc metadata runtime s q left right pb pb parse build width e ran
  refine ⟨pb,fuel,observe t,post.1,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2,?_⟩
  intro k
  rw [runBinaryPublic_exact publicGate]
  exact congrArg (Option.map observe) (exec k)

end RegexRel.OneReader.RelationDispatch
