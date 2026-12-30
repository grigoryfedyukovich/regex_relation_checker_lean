import RegexRel.OneReader.EscapeLiteralWorld
import RegexRel.OneReader.EscapeLiteralConstructors
import RegexRel.OneReader.CharsetViews
import RegexRel.RustParserLeaves
import RegexRel.RustCharsetAlphabet

/-! Complete checked parse_escape invocation. Every first-party call follows
its separately captured body. This includes the slash offset closure,
read-only and complementary shorthand constructors, literal_expr, cursor
bump, span creation and diagnostics. The negative shorthand paths execute
the actual MIR drops before returning the expression. -/
namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open Decimal (blank readRef bound errVal okVal syntaxValue)
open RustParserStream
open RustAstAdapter (Span)
open RegexSourceLanguage
open RustParserLeaves
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

def optionValue : Option Val → Val
  | none => .node "None" []
  | some v => .node "Some" [v]

def slashMapName := "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>"

def offsetClosure (img : Array String) (s : Store) (r : Val) : Option Val := do
  let v ← readRef s r
  Leaves.runChecked Leaves.Id.escapeOffset.capture img Leaves.world
    (Leaves.refFrame blank 2 v)

def slashMap (img : Array String) (s : Store) (v : Val) : Option Val :=
  match v with
  | .node "None" [] => some (optionValue none)
  | .node "Some" [r] => (offsetClosure img s r).map (fun o => optionValue (some o))
  | _ => none

def bumpInternal (img : Array String) (s : Store) : Option (Val × Store) :=
  (LinkedBodies.runBump img (blank.set 6 (s parserOwner))).map fun (v,t) =>
    (v,s.set parserOwner (t 6))

def decodeInterval : Val → Option Interval
  | .node "Interval" [.nat lo,.nat hi] => some ⟨lo,hi⟩
  | _ => none

def decodeCharset : Val → Option (List Interval)
  | .node "CharSet" [.node "slice" xs] => xs.mapM decodeInterval
  | _ => none

def decodeMode : Val → Option Alphabet
  | .node "Ascii" [] => some .ascii
  | .node "Unicode" [] => some .unicode
  | _ => none

def complementService (img : Array String) (s : Store) (ref mode : Val) : Option Val := do
  let a ← decodeMode mode
  let xs ← decodeCharset (← readRef s ref)
  let (out,.released,_,none) ← CharsetViews.runChecked .complement img blank xs a | none
  return out

def literalInternal (img : Array String) (s : Store) (ref : Val) (c : Char) (sp : Val) : Option Val := do
  let v@(.node "Parser" [_,_,_,cfg]) ← readRef s ref | none
  let config ← readRef s cfg
  invokeLiteral img v config c sp

def escapeWorld (img : Array String) : World :=
  { commonWorld img with call := fun n args s => do
    match n,args with
    | "<Vec<(usize, char)> as Deref>::deref",[v@(.ref ..)] =>
      let .node "slice" _ ← readRef s v | none
      return (v,s)
    | "core::num::<impl usize>::saturating_sub",[.nat a,.nat b] => return (.nat (a-b),s)
    | "core::slice::<impl [(usize, char)]>::get::<usize>",[v@(.ref r path),.nat i] =>
      let .node "slice" xs ← readRef s v | none
      return (optionValue (xs[i]?.map (fun _ => .ref r (path ++ [i]))),s)
    | "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>",
      [v,.node "ZeroSized" []] => return (← slashMap img s v,s)
    | "std::option::Option::<usize>::unwrap_or",[.node "Some" [v],_] => return (v,s)
    | "std::option::Option::<usize>::unwrap_or",[.node "None" [],v] => return (v,s)
    | "Parser::<'_>::bump",[.ref r []] =>
      guard (r == parserOwner)
      bumpInternal img s
    | "CharSet::ascii_digits",[] => return (← ConstructorWorld.runDigits img,s)
    | "CharSet::ascii_word",[] => return (← ConstructorWorld.runWord img,s)
    | "CharSet::ascii_space",[] => return (← ConstructorWorld.runSpace img,s)
    | "CharSet::complement",[ref,mode] => return (← complementService img s ref mode,s)
    | "Parser::<'_>::literal_expr",[ref,.char c,sp] => return (← literalInternal img s ref c sp,s)
    | "@drop",[r,.node "CharSet" [.node "slice" _]] =>
      let .ref _ _ := r | none
      return (.node "()" [],s)
    | _,_ => (commonWorld img).call n args s }

def shorthandGate (img : Array String) : Bool :=
  asciiDigitsCheck img && fromIntervalCheck img && asciiWordCheck img && asciiSpaceCheck img &&
  intervalNewCheck img && AlphabetUniverse.check img && CharsetViews.check .complement img

def escapeGate (img : Array String) : Bool :=
  escapeCheck img && literalGate img && LinkedBodies.check img &&
    Leaves.Id.escapeOffset.capture.check img && shorthandGate img

def escapeFrame (owner cfg : Val) (inClass : Bool) : Store :=
    (parserFrame owner cfg).set 2 (.bool inClass)

def executeEscape (img : Array String) (owner cfg : Val) (inClass : Bool) : Option (Val × Val × List Val) := do
  guard (escapeGate img)
  let (rebase,orig) ← rebaseOwner owner
  let g ← escapeRead
  let t ← run (escapeWorld img) g 65 0 (escapeFrame rebase cfg inClass)
  let returned ← restoreOwner (t parserOwner) orig
  return (t 0,returned,[t 25,t 30,t 35])

def invokeEscape (img : Array String) (owner cfg : Val) (inClass : Bool) : Option (Val × Val) :=
  (executeEscape img owner cfg inClass).map (fun (out,next,_) => (out,next))

def runEscape (img : Array String) (mode : Alphabet) (input : String) (pos : Nat) (inClass : Bool) :
    Option (Val × Val) :=
  invokeEscape img (Cursor.parser input pos configRef).encoded (config mode) inClass

def setValue (xs : List Interval) (lo hi : Nat) : Val :=
  okVal (.node "Expr" [.node "CharSet" [CharSets.charset xs],FrontendErrors.span lo hi])

def refusedEscape (d : Diagnostic) (c : Char) (lo hi : Nat) : Val :=
  match d with
  | .unknownEscape => unsupportedValue (escapeMessage c) lo hi (FrontendErrors.present escapeHint)
  | .backreference => unsupportedValue "backreferences are not regular and are not supported" lo hi
  | .assertion => unsupportedValue (if c = 'b' then "word-boundary assertions are not supported"
      else "this zero-width assertion is not supported") lo hi
  | .nonAlphabetLiteral => rejectedLiteral c lo hi
  | _ => errVal (syntaxValue "trailing backslash" lo hi)

def escapeOutput (mode : Alphabet) (inClass : Bool) (c : Char) (lo hi : Nat) : Val :=
  match RegexSourceLanguage.escape inClass c with
  | .error d => refusedEscape d c lo hi
  | .ok (.literal v) => if mode == .ascii && decide (127 < v.toNat) then rejectedLiteral v lo hi else literalValue v lo hi
  | .ok (.charSet set) => setValue (RustCharsetAlphabet.encodeClass mode set) lo hi

end RegexRel.OneReader.EscapeLiteral
