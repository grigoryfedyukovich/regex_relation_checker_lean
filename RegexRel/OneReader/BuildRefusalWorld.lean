import RegexRel.OneReader.BuildRefusalLowered
import RegexRel.OneReader.BuilderErrorMessage
import RegexRel.OneReader.BaseReport

/-! Construction-refusal report on the checked value-memory route. The
message and base report call their existing actual-body interpreters; only
string ownership and Option destructors are external E3 services. Drops
record the resolved path and old value before the shared interpreter marks
the field released. -/
namespace RegexRel.OneReader.BuildRefusal
open BuildRefusalCapture
open BuilderErrorMessage (Kind tag message)
open MatchRelA4BaseReport (Runtime)
open MatchRelA4MatchReport (modelBase)
open MatchJSON (Settings)
open BaseReport (OpaqueValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Input where
  kind : Kind
  label : String
  left : Nat
  right : Option Nat
  config : Settings
  parseElapsed : Nat
  buildElapsed : Nat

def idOf : Kind → String
  | .stateLimit => "RR_BUILD_STATE_LIMIT"
  | .timeout => "RR_BUILD_TIMEOUT"
  | .depthLimit => "RR_BUILD_DEPTH_LIMIT"
def statusOf : Kind → MatchReport.Code
  | .stateLimit | .depthLimit => .limit
  | .timeout => .timeout

def baseArgs (a : Input) : BaseReport.Input Unit :=
  ⟨.match,.unknown,none,idOf a.kind,message a.kind,a.left,a.right,
    ⟨statusOf a.kind,none,none,0,0,0,0⟩,a.config,a.parseElapsed,a.buildElapsed,()⟩

def record (a : Input) : MatchReport.Record :=
  {modelBase (baseArgs a) with input := some a.label}

def baseValue (r : Runtime) (encode : OpaqueValue) (a : Input) : Val :=
  BaseReport.encodeRecord r encode .match a.right (modelBase (baseArgs a))

def expectedValue (r : Runtime) (encode : OpaqueValue) (a : Input) : Option Val := do
  let withLabel ← put (.node "Some" [.str a.label]) (baseValue r encode a) [6,2]
  put (.node "None" []) withLabel [2,3]

def dropSlot := 74
def dropItem (path : List Nat) (value : Val) : Val := .node "Drop" [.ref 18 path,value]
def dropLog (xs : List Val) := Val.node "Drops" xs
def expectedLog (r : Runtime) (encode : OpaqueValue) :=
  dropLog [dropItem [6,2] (.node "None" []),dropItem [2,3] (encode r.selection)]

def appendDrop (s : Store) (path : List Nat) (value : Val) : Option (Val × Store) := do
  let .node "Drops" xs := s dropSlot | none
  return (.node "()" [],s.set dropSlot (dropLog (xs++[dropItem path value])))

def world (img : Array String) (r : Runtime) (encode : OpaqueValue) : World where
  tagNumber := BuilderErrorMessage.world.tagNumber
  const _ := none
  call name args s := do
    match name,args with
    | "NfaBuildError::message",[k] => return (← BuilderErrorMessage.runMessage img k,s)
    | "base_report",args => return (← BaseReport.invokeArgs img r encode s args,s)
    | "<str as ToOwned>::to_owned",[.str label] => some (.str label,s)
    | "@drop",[.ref 18 [6,2],.node "None" []] => appendDrop s [6,2] (.node "None" [])
    | "@drop",[.ref 18 [2,3],old] => appendDrop s [2,3] old
    | _,_ => none

def configOwner := 70
def configRef := Val.ref configOwner []
def frame (s : Store) (a : Input) : Store :=
  let t := (((s.set 1 (.node "Match" [])).set 2 (.str a.label)).set 3 (BuilderErrorMessage.tag a.kind)).set 4
    (.node "" [.nat a.left,BaseReport.optionValue .nat a.right])
  let u := ((t.set 5 configRef).set 6 (.node "" [.nat a.parseElapsed,.nat a.buildElapsed])).set 7 BaseReport.backendToken
  (u.set configOwner (BaseReport.configValue a.config)).set dropSlot (dropLog [])

def gate (img : Array String) := refusalCheck img && BuilderErrorMessage.check img && BaseReport.admitted img

def runRefusal (img : Array String) (r : Runtime) (encode : OpaqueValue) (s : Store) (a : Input) (fuel : Nat := 8) :
    Option (Val × Val) := do
  guard (gate img)
  let g ← refusalRead
  let t ← run (world img r encode) g fuel 0 (frame s a)
  return (t 0,t dropSlot)

end RegexRel.OneReader.BuildRefusal
