import RegexRel.OneReader.ReportBackendMetadataCallers
import RegexRel.OneReader.MatchNestedRefusalCalls

/-! Carry the checked concrete metadata services through the actual
unsupported-report and build-refusal caller edges. The original input,
error, config, elapsed words, dynamic receiver and owner guards are
unchanged; the report and its nested checked calls are actually run. -/
namespace RegexRel.OneReader.MatchMetadataRefusalCalls
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open ParserOuter MatchSizeRefusal MatchNestedRefusalCalls
open ReportBackendMetadata (Gates Fits)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def checkedUnsupportedCall (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query input error config elapsed receiver owner : Val) : Option Val := do
  guard (ValueEquality.same query (.node "Match" []))
  let .str subject := input | none
  guard (subject == "regex")
  let e ← decodeFrontendError error
  guard (ValueEquality.same config (form.packet cfg))
  let .nat parse := elapsed | none
  guard (decide (parse < 2^128))
  guard (ValueEquality.same receiver matchReceiver && ValueEquality.same owner (.node "AutomataBackend" []))
  ReportBackendMetadata.unsupportedInvoke img rt enc (UnsupportedReport.frame query subject e cfg.settings parse)

theorem checkedUnsupported_same {img rt enc} (gate : Gates img) (fits : Fits rt enc)
    (cfg : NativeConfig) (form : ConfigForm)
    (query input error config elapsed receiver owner : Val) :
    checkedUnsupportedCall img rt enc cfg form query input error config elapsed receiver owner =
      checkedNestedUnsupportedCall img rt enc cfg form query input error config elapsed receiver owner := by
  simp only [checkedUnsupportedCall,checkedNestedUnsupportedCall,ReportBackendMetadata.unsupportedInvoke_same gate fits]
  rfl

def installUnsupported (base : World) (img : Array String) (rt : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "unsupported_report" then
      match args with
      | [query,input,error,.ref 70 [],elapsed,receiver] => do
        let value ← checkedUnsupportedCall img rt enc cfg form query input error (s 70) elapsed receiver (s 71)
        return (value,s)
      | _ => none
    else base.call name args s

theorem installUnsupported_same {img rt enc} (gate : Gates img) (fits : Fits rt enc)
    (base : World) (cfg : NativeConfig) (form : ConfigForm) :
    installUnsupported base img rt enc cfg form = installNestedUnsupportedCall base img rt enc cfg form := by
  simp only [installUnsupported,installNestedUnsupportedCall,checkedUnsupported_same gate fits]
  rfl

def checkedBuildRefusal (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query role kind count config elapsed receiver owner : Val)
    (s : Store) : Option (Val × Val) := do
  guard (ValueEquality.same query (.node "Match" []))
  guard (ValueEquality.same role (.str "regex"))
  let k ← decodeKind kind
  let .node "" [.nat left,.node "None" []] := count | none
  let .node "" [.nat parse,.nat build] := elapsed | none
  guard (ValueEquality.same config (form.packet cfg))
  guard (ValueEquality.same receiver matchReceiver && ValueEquality.same owner (.node "AutomataBackend" []))
  guard (decide (parse + build < 2^128))
  ReportBackendMetadata.refusalInvoke img r enc s (MatchSizeRefusal.input cfg k left parse build)

theorem checkedBuildRefusal_same {img r enc} (gate : Gates img) (fits : Fits r enc)
    (cfg : NativeConfig) (form : ConfigForm)
    (query role kind count config elapsed receiver owner : Val) (s : Store) :
    checkedBuildRefusal img r enc cfg form query role kind count config elapsed receiver owner s =
      checkedNestedBuildRefusal img r enc cfg form query role kind count config elapsed receiver owner s := by
  simp only [checkedBuildRefusal,checkedNestedBuildRefusal,ReportBackendMetadata.refusalInvoke_same gate fits]
  rfl

def installRefusal (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "build_refusal_report" then
      match args with
      | [q,role,k,c,.ref 70 [],t,receiver] => do
        let (report,log) ← checkedBuildRefusal img r enc cfg form q role k c (s 70) t receiver (s 71) s
        return (report,s.set 74 log)
      | _ => none
    else if name = "@drop" then
      match args with
      | [.ref 6 [],expr] => some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 6 expr))
      | _ => base.call name args s
    else base.call name args s

theorem installRefusal_same {img r enc} (gate : Gates img) (fits : Fits r enc)
    (base : World) (cfg : NativeConfig) (form : ConfigForm) :
    installRefusal base img r enc cfg form = installNestedRefusal base img r enc cfg form := by
  simp only [installRefusal,installNestedRefusal,checkedBuildRefusal_same gate fits]
  rfl

end RegexRel.OneReader.MatchMetadataRefusalCalls
