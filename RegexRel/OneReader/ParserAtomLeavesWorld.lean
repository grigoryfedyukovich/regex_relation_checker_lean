import RegexRel.OneReader.ParserAtomLeavesCode
import RegexRel.OneReader.ClassParserInvokeFinal
import RegexRel.OneReader.EscapeLiteralAdjacent

/-! Capture-checked non-group atom service. All first-party children execute
their pinned body. The recursive group branch intentionally has no service
here; it remains the separate ParserGroup SCC obligation. -/
namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def leafCheck (img : Array String) : Bool :=
  ParserGroupCode.atomBody.check img && decide (ParserGroupCode.atomBody.lower = some code56131)

def quantifierMessage (c : Char) : String := "quantifier " ++ MatchCLI.showChar c ++ " has no preceding atom"

def qTemplate : String := "b\"\\x0bquantifier \\xc0\\x16 has no preceding atom\\x00"

def anyCall (img : Array String) (mode : Val) (newlines : Bool) : Option Val := do
  let (out,.released) ← EscapeLiteral.Adjacent.runAny img (←decodeMode mode) newlines | none
  return out

def escapeCall (img : Array String) (s : Store) (r : Val) (inside : Bool) : Option (Val × Store) := do
  let parser ← readRef s r
  let (out,next) ← EscapeLiteral.invokeEscape img parser (s configSlot) inside
  return (out,←putRef s r next)

def classCall (img : Array String) (clipFuel classFuel : Nat) (s : Store) (r : Val) (start : Nat) : Option (Val × Store) := do
  let parser ← readRef s r
  let (out,next) ← invokeClass img clipFuel classFuel parser (s configSlot) start
  return (out,←putRef s r next)

def literalCall (img : Array String) (s : Store) (r : Val) (c : Char) (sp : Val) : Option Val := do
  EscapeLiteral.invokeLiteral img (←readRef s r) (s configSlot) c sp

def leafWorld (img : Array String) (clipFuel classFuel : Nat) : World := ⟨tags,fun _ => none,fun name args s =>
  match name,args with
  | "Parser::<'_>::bump",[r] => transfer s r (invokeBump img)
  | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>",
      [.node "Some" [v],_] => some (ok v,s)
  | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>",
      [.node "None" [],.node "{closure@src/parser.rs:295:50: 295:52}" [.str input]] =>
      (EscapeLiteral.runAtomEof img input).map (fun v => (err v,s))
  | "<Result<(usize, char), FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
  | "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",[v] => (residual v).map (·,s)
  | "char::methods::<impl char>::len_utf8",[.char c] => some (.nat c.utf8Size,s)
  | "Span::new",[.nat a,.nat b] => (invokeSpan img a b).map (·,s)
  | "Expr::new",[kind,sp] => (invokeExpr img kind sp).map (·,s)
  | "Parser::<'_>::parse_escape",[r,.bool inside] => escapeCall img s r inside
  | "Parser::<'_>::parse_class",[r,.nat start] => classCall img clipFuel classFuel s r start
  | "Parser::<'_>::literal_expr",[r,.char c,sp] => (literalCall img s r c sp).map (·,s)
  | "CharSet::any",[mode,.bool newline] => (anyCall img mode newline).map (·,s)
  | "core::fmt::rt::Argument::<'_>::new_debug::<char>",[r] => do
    let .char c ← readRef s r | none
    return (.node "debug" [.char c],s)
  | "Arguments::<'_>::new::<37, 1>",[.str bytes,r] => do
    guard (bytes == qTemplate)
    let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
    return (.node "FmtArgs" [.str (quantifierMessage c)],s)
  | "format",[.node "FmtArgs" [.str msg]]
  | "must_use::<std::string::String>",[.str msg] => some (.str msg,s)
  | "FrontendError::syntax::<&str>",[.str msg,sp]
  | "FrontendError::syntax::<std::string::String>",[.str msg,sp] => (FrontendErrors.syntaxError img msg sp).map (·,s)
  | _,_ => none⟩

def leafFrame (owner cfg : Val) : Store :=
  (((blank.set ownerSlot owner).set configSlot cfg).set 1 parserRef).set dropSlot dropLogStart

def runLeafAtom (img : Array String) (clipFuel classFuel fuel : Nat) (owner cfg : Val) : Option (Val × Val) :=
  if !leafCheck img then none else
    (run (leafWorld img clipFuel classFuel) code56131 fuel 0 (leafFrame owner cfg)).map
      (fun t => (t 0,t ownerSlot))

def leafCfg (mode : Alphabet) (a b c : Val) (newline : Bool) (rest : List Val) : Val :=
  cfgValue mode (a::b::c::.bool newline::rest)

theorem anyCall_exact {img : Array String} (g : EscapeLiteral.Adjacent.anyGate img = true) (mode : Alphabet) (newlines : Bool) :
    anyCall img (ScalarIntervals.tag mode) newlines = some (EscapeLiteral.Adjacent.anyOut mode newlines) := by
  simp [anyCall,decodeMode_exact,EscapeLiteral.Adjacent.any_exact g]

end RegexRel.OneReader.ParserAtomLeaves
