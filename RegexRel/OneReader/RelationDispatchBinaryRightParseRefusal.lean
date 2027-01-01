import RegexRel.OneReader.RelationDispatchBinaryParseRefusal

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open RustParserRecursive (Parsed)
open RustSearchMachine (ProductQuery)
open RelationFrontend (binaryPlan)
open RelationValidatorCaller (binaryCode callerJournal validationJournal reportJournal workerJournal TailE3 record)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

/-- Actual right operand parser error follows successful left parse.
The original left expression is retired before either the error or
unsupported report returns. No subsequent size/build/worker call occurs. -/
theorem binary_right_parse_refusal_returns {img cfg form}
    (gate : ParserRefusalGates img)
    (base : World) (e3 : TailE3 base) (r : Runtime) (enc : Value → Val)
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (s : Store) (q : ProductQuery) (left right : String) (lp rp : PublicParserBudget)
    (parse build : Nat) (width : parse < 2^128)
    (leftExpr : Val) (e : FrontendError) (different : right ≠ left)
    (ranLeft : checkedReportParse img lp cfg form (.str left) (form.packet cfg) = some (.node "Ok" [leftExpr]))
    (ranRight : checkedReportParse img rp cfg form (.str right) (form.packet cfg) =
      some (.node "Err" [FrontendErrors.encoded e])) :
    Returns (parseRefusalWorld base img cfg form (binaryPlan left right lp rp noOperandFuel noOperandFuel) r enc parse build)
      binaryCode 0 (binaryRefusalInit s q left right cfg form)
      (fun t => ParserRefusalPost s (parseRefusalExpected r enc (RelationValidator.queryValue q) "right" cfg parse e)
        (record (s callerJournal) 19 leftExpr) t ∧ t 19 = .released) := by
  apply binary_refusal_start rfl
  have eqGate := (Bool.and_eq_true_iff.mp gate.leaves).1
  have intoGate := (Bool.and_eq_true_iff.mp gate.leaves).2
  have promoted := gate.promotions
  have kindCall (t : Store) :
      checkedErrorKindEq img (FrontendErrors.kindVal e.kind) (.node "Unsupported" []) t =
        some (.bool (decide (e.kind = .unsupported))) := checkedErrorKindEq_model eqGate e.kind .unsupported t
  have kindField : sub (.node "Err" [FrontendErrors.encoded e]) [0,0] = some (FrontendErrors.kindVal e.kind) := rfl
  have reportCall := checkedRelationUnsupported_exact (form:=form) gate metadata runtime (RelationValidator.queryValue q) "right" e parse width
    (binary_query_tag q) (binary_right_role q)
  simp only [backendReceiver,backendOwner,backendValue] at reportCall
  have dropCall := e3.dropOwner
  simp only [callerJournal] at dropCall
  parseRefusalGo [binaryRefusalStarted,binaryRefusalInit]
  parseRefusalGo [binaryRefusalStarted,binaryRefusalInit,ranLeft]
  parseRefusalGo []
  parseRefusalGo [different,ranRight]
  parseRefusalGo []
  parseRefusalGo [kindField,kindCall,promoted]
  by_cases k : e.kind = .unsupported
  · parseRefusalGo [k]
    parseRefusalGo []
    parseRefusalGo [reportCall]
    parseRefusalGo []
    parseRefusalGo [dropCall]
    parseRefusalStop [k]
  · parseRefusalGo [k]
    parseRefusalGo [checkedErrorInto_model intoGate]
    parseRefusalGo []
    parseRefusalGo [dropCall]
    parseRefusalStop [k]

theorem canonical_binary_right_parse_refusal {img cfg}
    (publicGate : binaryPublicGate img = true) (parseGate : parserPublicGate img = true)
    (gate : ParserRefusalGates img)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (lt : Parsed) (e : FrontendError)
    (parsed : SourceMatch.Guarded.parse cfg left = .ok lt)
    (refusal : SourceMatch.Guarded.parse cfg right = .error e)
    (base : World) (e3 : TailE3 base) (form : ConfigForm) (s : Store)
    (r : Runtime) (enc : Value → Val)
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build : Nat) (width : parse < 2^128) :
    ∃ lp rp fuel obs,
      obs.result = parseRefusalExpected r enc (RelationValidator.queryValue q) "right" cfg parse e ∧
      obs.callerDrops = record (s callerJournal) 19 (ParserGroup.modelValue lt.expr) ∧
      obs.validationDrops = s validationJournal ∧ obs.reportDrops = s reportJournal ∧ obs.worker = s workerJournal ∧
      ∀ k, runBinaryPublic img (parseRefusalWorld base img cfg form (binaryPlan left right lp rp noOperandFuel noOperandFuel) r enc parse build)
        (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg) (fuel+k) = some obs := by
  have diff : right ≠ left := by
    intro same
    rw [same,parsed] at refusal
    contradiction
  obtain ⟨lp,ranL⟩ := checkedReportParse_accepts parseGate cfg form texts scope left lm lt parsed
  obtain ⟨rp,ranR⟩ := checkedReportParse_rejects parseGate cfg form texts scope right rm e refusal
  rw [← reportError_full] at ranR
  obtain ⟨fuel,t,post,exec⟩ := binary_right_parse_refusal_returns gate base e3 r enc metadata runtime s q left right lp rp parse build width
    (ParserGroup.modelValue lt.expr) e diff ranL ranR
  refine ⟨lp,rp,fuel,observe t,post.1.1,post.1.2.1,post.1.2.2.1,post.1.2.2.2.1,post.1.2.2.2.2,?_⟩
  intro k
  rw [runBinaryPublic_exact publicGate]
  exact congrArg (Option.map observe) (exec k)

end RegexRel.OneReader.RelationDispatch
