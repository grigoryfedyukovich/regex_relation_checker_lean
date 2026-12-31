import RegexRel.OneReader.ParserOuterProof
import RegexRel.OneReader.ParserSteps
import RegexRel.MatchCLI

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

abbrev AltCall := Val → Option (Val × Val)
abbrev AnchorCall := Val → Option Val

def parserDrop : Nat := 90
def exprDrop : Nat := 91
def unit : Val := .node "()" []
def okVal (v : Val) : Val := .node "Ok" [v]
def errVal (v : Val) : Val := .node "Err" [v]
def peekValue (img : Array String) (owner : Val) : Option Val :=
  (LinkedBodies.runPeek img (blank.set 6 owner)).map Prod.fst

def unexpectedMessage (ch : Char) : String :=
  "unexpected character " ++ MatchCLI.showChar ch

def unexpectedFormat : String := "b\"\\x15unexpected character \\xc0\\x00"

def spanCall (img : Array String) (a b : Nat) : Option Val :=
  Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
    ((blank.set 1 (.nat a)).set 2 (.nat b))

/-- Each parser owner is an actual constructor result. The parse_alt call
returns that owner's updated value, and the peek body reads this value.
The anchor call receives the actual expression from parse_alt, not a new
or model-generated expression. Drops log the exact retired values. -/
def innerCall (img : Array String) (alt : AltCall) (anchor : AnchorCall)
    (name : String) (argv : List Val) (s : Store) : Option (Val × Store) :=
  match name,argv with
  | "Parser::<'_>::new", [.str text,cfg] => ParserSteps.runNew img s text cfg
  | "Parser::<'_>::parse_alt", [.ref 3 []] =>
    (alt (s 3)).map fun (v,p) => (v,s.set 3 p)
  | "Parser::<'_>::peek", [.ref 3 []] =>
    (peekValue img (s 3)).map (·,s)
  | "validate_anchors", [.ref 4 []] =>
    (anchor (s 4)).map (·,s)
  | "<Result<Expr, FrontendError> as Try>::branch", [v]
  | "<Result<(), FrontendError> as Try>::branch", [v] => (branch v).map (·,s)
  | "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
      [v@(.node "Err" [_])] => some (v,s)
  | "core::fmt::rt::Argument::<'_>::new_debug::<char>", [.ref r path] =>
    match sub (s r) path with
    | some (.char c) => some (.node "debug" [.char c],s)
    | _ => none
  | "Arguments::<'_>::new::<24, 1>", [.str fmt,.ref r path] =>
    if fmt = unexpectedFormat then
      match sub (s r) path with
      | some (.node "[]" [.node "debug" [.char c]]) =>
        some (.node "format" [.char c],s)
      | _ => none
    else none
  | "format", [.node "format" [.char c]] => some (.str (unexpectedMessage c),s)
  | "must_use::<std::string::String>", [v@(.str _)] => some (v,s)
  | "char::methods::<impl char>::len_utf8", [.char c] => some (.nat c.utf8Size,s)
  | "Span::new", [.nat a,.nat b] => (spanCall img a b).map (·,s)
  | "FrontendError::syntax::<std::string::String>", [.str msg,sp] =>
    (FrontendErrors.syntaxError img msg sp).map (·,s)
  | "@drop", [.ref 3 [],v] => some (unit,s.set parserDrop v)
  | "@drop", [.ref 4 [],v] => some (unit,s.set exprDrop v)
  | _,_ => none

def innerWorld (img : Array String) (alt : AltCall) (anchor : AnchorCall) : World :=
  ⟨tags,fun _ => none,innerCall img alt anchor⟩

def innerGate (img : Array String) : Bool :=
  innerCheck img && ParserSteps.checkNew img && LinkedBodies.check img &&
    Leaves.Id.spanNew.capture.check img && FrontendErrors.newCheck img && FrontendErrors.syntaxCheck img

def observed (s : Store) : Val × Val × Val × Val :=
  (s 0,s parserDrop,s exprDrop,s 3)

def runInner (img : Array String) (blocks : Nat) (alt : AltCall) (anchor : AnchorCall)
    (text : String) (cfg : Val) : Option (Val × Val × Val × Val) :=
  if innerGate img then
    (run (innerWorld img alt anchor) innerCode blocks 0 (frame text cfg)).map observed
  else none

def innerValue (img : Array String) (blocks : Nat) (alt : AltCall) (anchor : AnchorCall) : InnerCall :=
  fun text cfg => (runInner img blocks alt anchor text cfg).map Prod.fst

theorem peekValue_exact {img : Array String} (had : LinkedBodies.check img = true)
    (text : String) (pos : Nat) (cfg : Val)
    (len : (RustParserStream.charIndices text).length < 2^64) (fits : pos < 2^64) :
    peekValue img (Cursor.parser text pos cfg).encoded =
      some (Cursor.result (RustParserStream.peek text pos)) := by
  unfold peekValue
  rw [Cursor.peek_linked had text pos cfg (blank.set 6 (Cursor.parser text pos cfg).encoded)
    (by simp [Store.set]) len fits]
  rfl

theorem spanCall_exact {img : Array String} (ok : Leaves.Id.spanNew.capture.check img = true)
    (a b : Nat) : spanCall img a b = some (FrontendErrors.span a b) := by
  unfold spanCall
  rw [Leaves.runChecked_eq _ _ _ _ ok]
  exact Leaves.spanNew_exact blank a b

end RegexRel.OneReader.ParserOuter
