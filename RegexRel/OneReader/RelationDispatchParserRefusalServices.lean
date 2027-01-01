import RegexRel.OneReader.RelationDispatchProductCanonicalPublic
import RegexRel.OneReader.ReportBackendMetadataCallers
import RegexRel.OneReader.ParserAtomNextUnsupportedCall

/-! Actual relation parser refusal adapters, including the three external
promoted Unsupported discriminant references. Syntax and unsupported
errors use the captured derived PartialEq/From bodies and nested report;
no first-party error value is supplied. -/
namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open RelationValidatorCaller (TailE3)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 2300000

def refusalPromotionLines (name : String) : List String :=
  ["const "++name++": &FrontendErrorKind = {",
   "    let mut _0: &parser::FrontendErrorKind;",
   "    let mut _1: parser::FrontendErrorKind;",
   "",
   "    bb0: {",
   "        _1 = FrontendErrorKind::Unsupported;",
   "        _0 = &_1;",
   "        return;",
   "    }",
   "}"]

def parseRefusalPromotions (img : Array String) : Bool :=
  (img.extract 11134 11144).toList == refusalPromotionLines "analyze_binary_with_backend::promoted[0]" &&
  (img.extract 11145 11155).toList == refusalPromotionLines "analyze_binary_with_backend::promoted[1]" &&
  (img.extract 11409 11419).toList == refusalPromotionLines "analyze_empty_with_backend::promoted[0]"

def refusalStaticRoot : Nat := 996
def refusalStatic : Val := .node "Unsupported" []
def refusalStaticRef : Val := .ref refusalStaticRoot []
def refusalSeed (s : Store) : Store := s.set refusalStaticRoot refusalStatic

def relationQueryTag : Val → Bool
  | .node "Empty" [] | .node "Overlap" [] | .node "Includes" [] | .node "Equivalent" [] => true
  | _ => false

def refusalRole (query : Val) (role : String) : Bool :=
  match query with
  | .node "Empty" [] => role == "regex"
  | .node "Overlap" [] | .node "Includes" [] | .node "Equivalent" [] => role == "left" || role == "right"
  | _ => false

def checkedRelationUnsupported (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query role error config elapsed receiver owner : Val) : Option Val := do
  guard (relationQueryTag query)
  let .str label := role | none
  guard (refusalRole query label)
  let e ← decodeFrontendError error
  guard (ValueEquality.same config (form.packet cfg))
  let .nat parse := elapsed | none
  guard (decide (parse < 2^128))
  guard (ValueEquality.same receiver backendReceiver && ValueEquality.same owner backendValue)
  ReportBackendMetadata.unsupportedInvoke img r enc (UnsupportedReport.frame query label e cfg.settings parse)

structure ParserRefusalGates (img : Array String) : Prop where
  promotions : parseRefusalPromotions img = true
  leaves : errorLeafGate img = true
  report : UnsupportedReport.check img = true
  assumptions : ReportAssumptions.gate img = true
  metadata : ReportBackendMetadata.Gates img

theorem checkedRelationUnsupported_exact {img r enc cfg form}
    (gate : ParserRefusalGates img) (fits : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (q : Val) (role : String) (e : FrontendError) (parse : Nat) (width : parse < 2^128)
    (qOK : relationQueryTag q = true) (roleOK : refusalRole q role = true) :
    checkedRelationUnsupported img r enc cfg form q (.str role) (FrontendErrors.encoded e)
      (form.packet cfg) (.nat parse) backendReceiver backendValue =
      some (UnsupportedReport.expected r enc q role e cfg.settings parse) := by
  have same := ReportBackendMetadata.unsupportedInvoke_same gate.metadata fits
    (UnsupportedReport.frame q role e cfg.settings parse)
  have nested := ReportAssumptionsAdapter.unsupportedInvoke_same gate.report gate.assumptions
    (ReportAssumptionsAdapter.native_word_fit cfg) runtime
    (ReportAssumptionsAdapter.unsupported_kept q role e cfg.settings parse)
  have width' : parse < 340282366920938463463374607431768211456 := width
  simp [checkedRelationUnsupported,guard,qOK,roleOK,decodeFrontendError_exact,width',same,nested,
    UnsupportedReport.exact img gate.report r enc q role e cfg.settings parse width,backendReceiver,backendValue]

/-- These are the actual three comparison call shapes of the two captured
relation bodies. The promoted read has an explicit static owner. -/
def parseRefusalBase (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) : World where
  tagNumber := base.tagNumber
  const name :=
    if name = "analysis::analyze_binary_with_backend::promoted[0]" ||
       name = "analysis::analyze_binary_with_backend::promoted[1]" ||
       name = "analysis::analyze_empty_with_backend::promoted[0]" then
      if parseRefusalPromotions img then some refusalStaticRef else none
    else if name = "std::time::Duration::ZERO" then some (.nat 0) else base.const name
  call name args s :=
    match name,args with
    | "<FrontendErrorKind as PartialEq>::eq",[.ref root [0,0],.ref 996 []] =>
      if root = 20 || root = 35 || root = 6 then do
        let kind ← sub (s root) [0,0]
        let result ← checkedErrorKindEq img kind (s refusalStaticRoot) s
        return (result,s)
      else none
    | "<FrontendError as Into<AnalyzeError>>::into",[err] =>
      (checkedErrorInto img err s).map (·,s)
    | "unsupported_report",[q,role,err,.ref 994 [],elapsed,receiver] =>
      (checkedRelationUnsupported img r enc cfg form q role err (s 994) elapsed receiver (s backendOwner)).map (·,s)
    | "<FrontendErrorKind as PartialEq>::eq",_ |
      "<FrontendError as Into<AnalyzeError>>::into",_ | "unsupported_report",_ => none
    | _,_ => base.call name args s

def parseRefusalWorld (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : RelationFrontend.FrontendPlan) (r : Runtime) (enc : Value → Val) (parse build : Nat) : World :=
  RelationFrontend.world (parseRefusalBase base img cfg form r enc) img cfg form plan parse build

def parseRefusalExpected (r : Runtime) (enc : Value → Val) (q : Val) (role : String)
    (cfg : NativeConfig) (parse : Nat) (e : FrontendError) : Val :=
  if e.kind = .unsupported then .node "Ok" [UnsupportedReport.expected r enc q role e cfg.settings parse]
  else .node "Err" [.node "Input" [FrontendErrors.encoded e]]

theorem parse_refusal_kind_exact {base img cfg form r enc s root e}
    (gate : ParserRefusalGates img)
    (which : root = 20 ∨ root = 35 ∨ root = 6)
    (fromParse : s root = .node "Err" [FrontendErrors.encoded e])
    (promoted : s refusalStaticRoot = refusalStatic) :
    (parseRefusalBase base img cfg form r enc).call "<FrontendErrorKind as PartialEq>::eq"
      [.ref root [0,0],refusalStaticRef] s = some (.bool (decide (e.kind = .unsupported)),s) := by
  have leaf := (Bool.and_eq_true_iff.mp gate.leaves).1
  have kind := checkedErrorKindEq_model leaf e.kind .unsupported s
  have part : sub (.node "Err" [FrontendErrors.encoded e]) [0,0] = some (FrontendErrors.kindVal e.kind) := rfl
  have held : s 996 = FrontendErrors.kindVal .unsupported := promoted
  rcases which with h|h|h <;> subst root <;>
    simp [parseRefusalBase,refusalStaticRef,refusalStaticRoot,fromParse,held,part,kind]

theorem parse_refusal_into_exact {base img cfg form r enc s e} (gate : ParserRefusalGates img) :
    (parseRefusalBase base img cfg form r enc).call "<FrontendError as Into<AnalyzeError>>::into"
      [FrontendErrors.encoded e] s = some (.node "Input" [FrontendErrors.encoded e],s) := by
  have leaf := (Bool.and_eq_true_iff.mp gate.leaves).2
  simp [parseRefusalBase,checkedErrorInto_model leaf]

theorem parse_refusal_report_exact {base img cfg form r enc s q role e parse}
    (gate : ParserRefusalGates img) (fits : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (width : parse < 2^128) (qOK : relationQueryTag q = true) (roleOK : refusalRole q role = true)
    (conf : s 994 = form.packet cfg) (owner : s backendOwner = backendValue) :
    (parseRefusalBase base img cfg form r enc).call "unsupported_report"
      [q,.str role,FrontendErrors.encoded e,.ref 994 [],.nat parse,backendReceiver] s =
      some (UnsupportedReport.expected r enc q role e cfg.settings parse,s) := by
  simp [parseRefusalBase,conf,owner,checkedRelationUnsupported_exact gate fits runtime q role e parse width qOK roleOK]

end RegexRel.OneReader.RelationDispatch
