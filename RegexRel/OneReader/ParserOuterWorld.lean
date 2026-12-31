import RegexRel.OneReader.ParserOuterCode

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def blank : Store := fun _ => .released

def tags : String → Nat
  | "Some" | "Err" | "Break" => 1
  | _ => 0

def defaultFn : Val := .node "FrontendError::with_default_hint" []

def defaultConstant (name : String) : Option Val :=
  if name = "FrontendError::with_default_hint" then some defaultFn else none

def mapDefault (img : Array String) : Val → Option (Val × Option Val)
  | v@(.node "Ok" [_]) => some (v,none)
  | .node "Err" [err] => (FrontendErrors.withDefault img err).map
    fun (result,dropped) => (.node "Err" [result],some dropped)
  | _ => none

def defaultLog : Nat := 90

def afterDefault (s : Store) : Option Val → Store
  | none => s
  | some v => s.set defaultLog v

def branch : Val → Option Val
  | .node "Ok" [v] => some (.node "Continue" [v])
  | v@(.node "Err" [_]) => some (.node "Break" [v])
  | _ => none

abbrev InnerCall := String → Val → Option Val

/-- No parser success is manufactured by the wrapper. The guard is the actual
checked scanner. The other first-party call is supplied by the caller, so
the wrapper theorem can be used once parse_inner is proved. -/
def parseCall (img : Array String) (guardFuel : Nat) (inner : InnerCall)
    (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  match name,args with
  | "check_group_depth", [.str text] =>
    (GroupDepth.runChecked img guardFuel text).map (·,s)
  | "parse_inner", [.str text,cfg] =>
    (inner text cfg).map (·,s)
  | "Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>",
      [r,.node "FrontendError::with_default_hint" []]
  | "Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>",
      [r,.node "FrontendError::with_default_hint" []] =>
    (mapDefault img r).map fun (v,dropped) => (v,afterDefault s dropped)
  | "<Result<(), FrontendError> as Try>::branch", [r] =>
    (branch r).map (·,s)
  | "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
      [r@(.node "Err" [_])] => some (r,s)
  | _,_ => none

def parseWorld (img : Array String) (guardFuel : Nat) (inner : InnerCall) : World :=
  ⟨tags,defaultConstant,parseCall img guardFuel inner⟩

def frame (text : String) (cfg : Val) : Store := (blank.set 1 (.str text)).set 2 cfg

def parseGate (img : Array String) : Bool :=
  parseCheck img && GroupDepth.check img && FrontendErrors.defaultHintCheck img

def runParse (img : Array String) (guardFuel blocks : Nat) (inner : InnerCall) (text : String) (cfg : Val) :
    Option Val :=
  if parseGate img then (run (parseWorld img guardFuel inner) parseCode blocks 0 (frame text cfg)).map (· 0)
  else none

end RegexRel.OneReader.ParserOuter
