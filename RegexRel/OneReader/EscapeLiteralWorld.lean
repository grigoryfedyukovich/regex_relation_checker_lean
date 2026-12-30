import RegexRel.OneReader.EscapeLiteralLowered
import RegexRel.OneReader.NumberWorld
import RegexRel.RustUnicodeSearchClassifier
import RegexRel.OneReader.ScalarIntervals

/-! Explicit value frames for the literal expression and EOF closures.
The promoted constant, alphabet equality, AST constructors, and error
constructors are all checked source bodies, not delegated external results.
The sole formatting service here follows the exact E3 argument template. -/
namespace RegexRel.OneReader.EscapeLiteral

open EscapeLiteralCode
open Decimal (blank bound readRef errVal okVal syntaxValue)
open RustParserStream
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def parserOwner : Nat := 180
def configOwner : Nat := 181
def promotedOwner : Nat := 182
def privateStart : Nat := 183

def config (mode : Alphabet) : Val :=
  .node "Config" [ScalarIntervals.tag mode,.released,.released,.released]

def parserRef : Val := .ref parserOwner []
def configRef : Val := .ref configOwner []
def promotedRef : Val := .ref promotedOwner []
def parserFrame (owner cfg : Val) : Store :=
  ((blank.set 1 parserRef).set parserOwner owner).set configOwner cfg

def rebaseOwner (owner : Val) : Option (Val × Val) := do
  let .node "Parser" [inp,entries,pos,cfg] := owner | none
  return (.node "Parser" [inp,entries,pos,configRef],cfg)

def restoreOwner (owner origConfig : Val) : Option Val := do
  let .node "Parser" [inp,entries,pos,_] := owner | none
  return .node "Parser" [inp,entries,pos,origConfig]

def promotedAsciiName := "parser::Parser::<'_>::literal_expr::promoted[0]"
-- These are the same E3 renderers as MatchCLI.outside and
-- MatchCLI.unsupportedEscape; the model-link theorem records equality.
def literalMessage (c : Char) : String :=
  let v := RustDebugChar.ofChar c
  "non-ASCII literal " ++ String.ofList (RustDebugChar.encode (RustUnicodeSearchClassifier.binaryPolicy v) v) ++
    " is outside the configured ASCII alphabet"
def escapeMessage (c : Char) : String := "escape \\" ++ String.singleton c ++ " is not supported"
def unicodeHint := "use --alphabet unicode to analyze this literal"
def escapeHint := "use a literal character, an escaped metacharacter, or a documented shorthand class"
def literalFmt := "b\"\\x12non-ASCII literal \\xc0) is outside the configured ASCII alphabet\\x00"
def escapeFmt := "b\"\\x08escape \\\\\\xc0\\x11 is not supported\\x00"

def tags (s : String) : Nat :=
  if s == "Ascii" || s == "Unicode" then Leaves.alphabetTag s else Decimal.tags s

def inert : World := ⟨tags,fun _ => none,fun _ _ _ => none⟩

def runPromoted (img : Array String) : Option Val := do
  guard (promotedAsciiCheck img)
  let g ← promotedAsciiRead
  let t ← run inert g 1 0 blank
  readRef t (t 0)

theorem promoted_exact {img : Array String} (ok : promotedAsciiCheck img = true) :
    runPromoted img = some (.node "Ascii" []) := by
  unfold runPromoted
  rw [ok,promotedAsciiLowered ok]
  rfl

def exprService (img : Array String) (kind sp : Val) : Option Val :=
  Leaves.runChecked Leaves.Id.exprNew.capture img Leaves.world ((blank.set 1 kind).set 2 sp)

def eqService (img : Array String) (s : Store) (a b : Val) : Option Val := do
  let .node aa [] ← readRef s a | none
  let .node bb [] ← readRef s b | none
  guard ((aa == "Ascii" || aa == "Unicode") && (bb == "Ascii" || bb == "Unicode"))
  Leaves.runChecked Leaves.Id.alphabetEq.capture img (Leaves.world Leaves.alphabetTag)
    (Leaves.pairFrame blank (.node aa []) (.node bb []))

def formatCalls (n : String) (args : List Val) (s : Store) : Option (Val × Store) := do
  match n,args with
  | "core::fmt::rt::Argument::<'_>::new_debug::<char>", [r] =>
    let .char c ← readRef s r | none
    return (.node "debug" [.char c],s)
  | "core::fmt::rt::Argument::<'_>::new_display::<char>", [r] =>
    let .char c ← readRef s r | none
    return (.node "display" [.char c],s)
  | "Arguments::<'_>::new::<63, 1>", [.str bytes,r] =>
    guard (bytes == literalFmt)
    let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
    return (.node "FmtArgs" [.str (literalMessage c)],s)
  | "Arguments::<'_>::new::<29, 1>", [.str bytes,r] =>
    guard (bytes == escapeFmt)
    let .node "[]" [.node "display" [.char c]] ← readRef s r | none
    return (.node "FmtArgs" [.str (escapeMessage c)],s)
  | "format",[.node "FmtArgs" [.str msg]] | "must_use::<std::string::String>",[.str msg] =>
    return (.str msg,s)
  | _,_ => none

def commonWorld (img : Array String) : World where
  tagNumber := tags
  const n :=
    if n == promotedAsciiName then some promotedRef
    else if n == "ZeroSized: {closure@src/parser.rs:359:18: 359:31}" then some (.node "ZeroSized" [])
    else none
  call n args s :=
    match n,args with
    | "<Alphabet as PartialEq>::eq",[a,b] => (eqService img s a b).map (·,s)
    | "Expr::new",[kind,sp] => (exprService img kind sp).map (·,s)
    | "core::str::<impl str>::len",[.str t] => some (.nat t.utf8ByteSize,s)
    | "FrontendError::unsupported::<std::string::String>",[.str msg,sp]
    | "FrontendError::unsupported::<&str>",[.str msg,sp] =>
      (FrontendErrors.unsupported img msg sp).map (·,s)
    | "core::fmt::rt::Argument::<'_>::new_debug::<char>",_
    | "core::fmt::rt::Argument::<'_>::new_display::<char>",_
    | "Arguments::<'_>::new::<63, 1>",_
    | "Arguments::<'_>::new::<29, 1>",_
    | "format",_
    | "must_use::<std::string::String>",_ => formatCalls n args s
    | _,_ => (Decimal.leafWorld img).call n args s

def errorCheck (img : Array String) : Bool := Decimal.errorsCheck img && FrontendErrors.unsupportedCheck img

def literalGate (img : Array String) : Bool :=
  literalCheck img && promotedAsciiCheck img && errorCheck img &&
    Leaves.Id.exprNew.capture.check img && Leaves.Id.alphabetEq.capture.check img

def literalFrame (owner cfg prom : Val) (c : Char) (sp : Val) : Store :=
  (((parserFrame owner cfg).set promotedOwner prom).set 2 (.char c)).set 3 sp

def invokeLiteral (img : Array String) (owner cfg : Val) (c : Char) (sp : Val) : Option Val := do
  guard (literalGate img)
  let (rebase,_) ← rebaseOwner owner
  let prom ← runPromoted img
  let g ← literalRead
  let t ← run (commonWorld img) g 13 0 (literalFrame rebase cfg prom c sp)
  return t 0

def runLiteral (img : Array String) (mode : Alphabet) (input : String) (pos : Nat)
    (c : Char) (lo hi : Nat) : Option Val :=
  invokeLiteral img (Cursor.parser input pos configRef).encoded (config mode) c (FrontendErrors.span lo hi)

def atomEofFrame (input : String) : Store :=
  blank.set 1 (.node "{closure@src/parser.rs:295:50: 295:52}" [.str input])

def classEofFrame (input : String) (start : Nat) : Store :=
  (blank.set 1 (.node "{closure@src/parser.rs:504:50: 504:52}" [.ref privateStart [],.str input])).set privateStart (.nat start)

def runAtomEof (img : Array String) (input : String) : Option Val := do
  guard (atomEofCheck img && Decimal.errorsCheck img)
  let g ← atomEofRead
  let t ← run (commonWorld img) g 5 0 (atomEofFrame input)
  return t 0

def runClassEof (img : Array String) (input : String) (start : Nat) : Option Val := do
  guard (classEofCheck img && Decimal.errorsCheck img)
  let g ← classEofRead
  let t ← run (commonWorld img) g 4 0 (classEofFrame input start)
  return t 0

def literalValue (c : Char) (lo hi : Nat) : Val :=
  okVal (.node "Expr" [.node "Literal" [.char c], FrontendErrors.span lo hi])

def unsupportedValue (msg : String) (lo hi : Nat) (hint : Val := FrontendErrors.absent) : Val :=
  errVal (FrontendErrors.error (.node "Unsupported" []) msg lo hi hint)

def rejectedLiteral (c : Char) (lo hi : Nat) : Val :=
  unsupportedValue (literalMessage c) lo hi (FrontendErrors.present unicodeHint)

end RegexRel.OneReader.EscapeLiteral
