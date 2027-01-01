import RegexRel.OneReader.RelationDispatchBuildRefusalReport
import RegexRel.OneReader.MatchSizeRefusalCall

/-! The actual relation construction-refusal call uses the original query,
role, checked size counts, elapsed pair, caller configuration and backend.
The nested report result and drop journal come from its own checked body. -/
namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open BuilderErrorMessage (Kind)
open RelationOutcomeCaller (backendOwner backendValue backendReceiver)
open RelationValidatorCaller (TailE3 reportJournal)
open MatchSizeRefusal (decodeKind decodeKind_exact)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def readRefusalCount : Val → Option (Nat × Option Nat)
  | .node "" [.nat l,.node "None" []] => some (l,none)
  | .node "" [.nat l,.node "Some" [.nat r]] => some (l,some r)
  | _ => none

def refusalCount (l : Nat) (r : Option Nat) : Val := .node "" [.nat l,BaseReport.optionValue .nat r]
def refusalTimes (parse build : Nat) : Val := .node "" [.nat parse,.nat build]

theorem readRefusalCount_exact (l : Nat) (r : Option Nat) :
    readRefusalCount (refusalCount l r) = some (l,r) := by cases r <;> rfl

def checkedRelationBuildRefusal (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (query role kind count config elapsed receiver owner : Val)
    (s : Store) : Option (Val × Val) := do
  guard (relationQueryTag query)
  let .str label := role | none
  guard (refusalRole query label)
  let k ← decodeKind kind
  let (left,right) ← readRefusalCount count
  let .node "" [.nat parse,.nat build] := elapsed | none
  guard (ValueEquality.same config (form.packet cfg))
  guard (ValueEquality.same receiver backendReceiver && ValueEquality.same owner backendValue)
  guard (decide (parse+build < 2^128))
  relationBuildRefusal img r enc s query ⟨k,label,left,right,cfg.settings,parse,build⟩

theorem checkedRelationBuildRefusal_exact {img r enc cfg form}
    (gate : BuildRefusalGates img) (fits : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (q : Val) (role : String) (kind : Kind) (left : Nat) (right : Option Nat) (parse build : Nat)
    (width : parse+build < 2^128)
    (qOK : relationQueryTag q = true) (roleOK : refusalRole q role = true) (s : Store) :
    checkedRelationBuildRefusal img r enc cfg form q (.str role) (BuilderErrorMessage.tag kind) (refusalCount left right)
      (form.packet cfg) (refusalTimes parse build) backendReceiver backendValue s =
      some (relationRefusalShaped r enc q ⟨kind,role,left,right,cfg.settings,parse,build⟩
        (.node "Some" [.str role]) (.node "None" []),BuildRefusal.expectedLog r enc) := by
  have nested := relation_build_refusal_exact gate r enc s q ⟨kind,role,left,right,cfg.settings,parse,build⟩
    fits (ReportAssumptionsAdapter.native_word_fit cfg) runtime width
  have width' : parse+build < 340282366920938463463374607431768211456 := width
  simp [checkedRelationBuildRefusal,guard,qOK,roleOK,decodeKind_exact,readRefusalCount_exact,refusalTimes,
    width',backendReceiver,backendValue,nested]

def buildRefusalBase (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) : World :=
  let w := parseRefusalBase base img cfg form r enc
  {w with call := fun name args s =>
    match name,args with
    | "build_refusal_report",[q,role,kind,count,.ref 994 [],elapsed,receiver] => do
      let (report,log) ← checkedRelationBuildRefusal img r enc cfg form q role kind count
        (s 994) elapsed receiver (s backendOwner) s
      return (report,s.set reportJournal log)
    | "build_refusal_report",_ => none
    | _,_ => w.call name args s}

def buildRefusalWorld (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : RelationFrontend.FrontendPlan) (r : Runtime) (enc : Value → Val) (parse build : Nat) : World :=
  RelationFrontend.world (buildRefusalBase base img cfg form r enc) img cfg form plan parse build

theorem build_refusal_report_call {base img cfg form r enc s q role kind left right parse build}
    (gate : BuildRefusalGates img) (fits : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (width : parse+build < 2^128) (qOK : relationQueryTag q = true) (roleOK : refusalRole q role = true)
    (conf : s 994 = form.packet cfg) (owner : s backendOwner = backendValue) :
    (buildRefusalBase base img cfg form r enc).call "build_refusal_report"
      [q,.str role,BuilderErrorMessage.tag kind,refusalCount left right,.ref 994 [],refusalTimes parse build,backendReceiver] s =
      some (relationRefusalShaped r enc q ⟨kind,role,left,right,cfg.settings,parse,build⟩
        (.node "Some" [.str role]) (.node "None" []),s.set reportJournal (BuildRefusal.expectedLog r enc)) := by
  simp [buildRefusalBase,conf,owner,checkedRelationBuildRefusal_exact gate fits runtime q role kind left right parse build width qOK roleOK]

theorem buildRefusalBase_e3 {base : World} (e3 : TailE3 base) (img : Array String) (cfg : NativeConfig)
    (form : ConfigForm) (r : Runtime) (enc : Value → Val) : TailE3 (buildRefusalBase base img cfg form r enc) := by
  constructor
  · exact e3.continueTag
  · exact e3.breakTag
  · exact e3.tryOk
  · exact e3.tryErr
  · exact e3.fromResidual
  · exact e3.dropOwner

end RegexRel.OneReader.RelationDispatch
