import RegexRel.OneReader.RelationCliStartupCode
import RegexRel.OneReader.RelationCliCell
import RegexRel.OneReader.ForwardCliDispatch

/-! Checked startup operations for an ordinary CLI with no overrides or
local configuration file. These adapters use the existing captures;
their caller passes the actual operands, including the live Config loan. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup
open RelationCliStartup (loadBody defaultBody validateBody rangeBody overrideBody abstractBody promotedBody
  overrideCapture overrideCode)
open RelationCli (orientationArgBody)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def initial : Store := fun _ => .released

def nonePacket : Val := .node "None" []
def ok (v : Val) : Val := .node "Ok" [v]
def unit : Val := .node "()" []
def config : Val := .node "Config" [.node "Ascii" [],.nat 100000,.nat 5000,.nat 1000,.bool false,.int 10]
def backend : Val := .node "AutomataBackend" []
def promotionOwner := 980
def inner : Val := .dynRef "regexrel::RelationBackend" promotionOwner []
def forward : Val := RelationCli.Direction.forward.packet
def owner : Val := Cell.backendValue inner forward .free none

def tags (tag : String) : Nat :=
  match tag with
  | "None" | "Continue" | "Automata" => 0
  | "Some" | "Break" => 1
  | _ => Dispatch.tags tag

def noCalls : World := ⟨tags,fun _ => none,fun _ _ _ => none⟩

def loadWorld (img : Array String) : World :=
  {noCalls with call := fun name args s =>
    match name,args with
    | "Path::new::<str>",[.str p] => some (.node "Path" [.str p],s)
    | "Path::is_file",[.node "Path" [.str "regexrel.toml"]] => some (.bool false,s)
    | "<Config as Default>::default",[] => (defaultBody.invoke img noCalls initial).map (·,s)
    | _,_ => none}

def load (cli img : Array String) (value : Val) : Option Val :=
  loadBody.invoke cli (loadWorld img) (initial.set 1 value)

def rangeWorld : World :=
  {noCalls with call := fun name args s =>
    match name,args with
    | "std::ops::RangeInclusive::<i32>::new",[.int lo,.int hi] => some (.node "RangeInclusive" [.int lo,.int hi],s)
    | _,_ => none}

def referenceResult (body : CheckedBody) (img : Array String) (w : World) (fuel : Nat) : Option Val := do
  guard (body.check img)
  let code ← compile body.capture.text
  let out ← run w code fuel 0 initial
  let .ref root path := out 0 | none
  sub (out root) path

def range (img : Array String) : Option Val := referenceResult rangeBody img rangeWorld 2
def promote (cli : Array String) : Option Val := referenceResult promotedBody cli noCalls 1

def validateWorld (bounds : Val) : World :=
  {noCalls with
    const := fun name => if name == "config::Config::validate::promoted[0]" then some bounds else none
    call := fun name args s => match name,args with
      | "std::ops::RangeInclusive::<i32>::contains::<i32>",[.node "RangeInclusive" [.int l,.int h],r] => do
        let (none,.int v) ← receiver s r | none
        return (.bool (decide (l ≤ v ∧ v ≤ h)),s)
      | _,_ => none}

def validate (img : Array String) (value : Val) : Option Val := do
  let bounds ← range img
  validateBody.invoke img (validateWorld bounds) (initial.set 1 value)

def override (cli : Array String) (packet value : Val) : Option (Val × Val) := do
  guard (overrideBody.check cli)
  let code ← compile overrideCapture.text
  let frame := initial |>.set 80 packet |>.set 81 value |>.set 1 (.ref 80 []) |>.set 2 (.ref 81 []) |>.set 0 unit
  let out ← run noCalls code 15 0 frame
  return (out 0,out 81)

def makeAbstraction (img : Array String) (value : Val) : Option Val :=
  abstractBody.invoke img noCalls (initial.set 1 value)

structure Gates (cli img : Array String) : Prop where
  runner : RelationCli.runnerBody.check cli = true
  loader : loadBody.check cli = true
  defaultBody : RelationCliStartup.defaultBody.check img = true
  range : rangeBody.check img = true
  validate : validateBody.check img = true
  override : overrideBody.check cli = true
  abstract : abstractBody.check img = true
  promote : promotedBody.check cli = true
  orientation : orientationArgBody.check cli = true
  owner : Cell.newCapture.check img = true

theorem load_exact {cli img} (g : Gates cli img) : load cli img nonePacket = some (ok config) := by
  rw [load,CheckedBody.invoke_eq g.loader]
  have defaulted : defaultBody.invoke img noCalls initial = some config := by
    rw [CheckedBody.invoke_eq g.defaultBody]
    rfl
  change (run (loadWorld img) RelationCliStartup.loadCode 10 0 (initial.set 1 nonePacket)).map (· 0) = _
  unfold loadWorld
  simp only [defaulted]
  rfl

theorem range_exact {cli img} (g : Gates cli img) : range img = some (.node "RangeInclusive" [.int 1,.int 255]) := by
  have code : compile rangeBody.capture.text = some rangeBody.code := CheckedBody.compiled g.range
  simp only [range,referenceResult,g.range,guard,ite_true,code,Bind.bind,Option.bind_some]
  rfl

theorem validate_exact {cli img} (g : Gates cli img) : validate img config = some (ok config) := by
  simp only [validate,range_exact g,Bind.bind,Option.bind_some,CheckedBody.invoke_eq g.validate]
  rfl

theorem promote_exact {cli img} (g : Gates cli img) : promote cli = some backend := by
  have code : compile promotedBody.capture.text = some promotedBody.code := CheckedBody.compiled g.promote
  simp only [promote,referenceResult,g.promote,guard,ite_true,code,Bind.bind,Option.bind_some]
  rfl

theorem abstract_exact {cli img} (g : Gates cli img) (value : Val) :
    makeAbstraction img value = some (.node "AbstractionBackend" [value,.nat 8]) := by
  rw [makeAbstraction,CheckedBody.invoke_eq g.abstract]
  rfl

def header (json verbose : Bool) (rule : Val) (i : Fin 17) : Val :=
  match i.val with
  | 6 => .bool json
  | 7 => .bool verbose
  | 8 => .bool false
  | 9 => rule
  | 11 | 13 => .node "Automata" []
  | 12 => forward
  | _ => nonePacket

theorem override_exact {cli img} (g : Gates cli img) (cmd : Dispatch.Command) (j v : Bool) (rule : Val) :
    override cli (Dispatch.argument (header j v rule) cmd) config = some (unit,config) := by
  have code : compile overrideCapture.text = some overrideCode := CheckedBody.compiled g.override
  simp only [override,g.override,guard,ite_true,code,Bind.bind,Option.bind_some]
  rfl

end RegexRel.OneReader.ForwardCli.DefaultStartup
