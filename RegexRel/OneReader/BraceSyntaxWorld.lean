import RegexRel.OneReader.BraceSyntaxCode
import RegexRel.MatchCLI

/-! Executable service composition for the braced-quantifier capture.
Private child frames retain only the resolved arguments and return the
updated unique parser owner. Formatting uses the existing MatchCLI E3 model. -/
namespace RegexRel.OneReader.Brace
open RustParserStream
open Decimal (blank bound optionVal okVal errVal syntaxValue readRef)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def parserOwner : Nat := 180
def configOwner : Nat := 181
def configValue (maximum : Nat) : Val :=
  .node "Config" [.released,.released,.released,.nat maximum]
def configRef : Val := .ref configOwner []
def frame (input : String) (pos maximum : Nat) : Store :=
  (((blank.set 1 (.ref parserOwner [])).set parserOwner
      (Cursor.parser input pos configRef).encoded).set configOwner (configValue maximum))

def privateParser (s : Store) : Store := blank.set 40 (s parserOwner)

def peekService (img : Array String) (s : Store) : Option (Val × Store) :=
  (Decimal.peekService img (privateParser s)).map fun (v,_) => (v,s)

def bumpService (img : Array String) (s : Store) : Option (Val × Store) :=
  (Decimal.bumpService img (privateParser s)).map fun (v,t) => (v,s.set parserOwner (t 40))

def numberService (img : Array String) (fuel : Nat) (s : Store) : Option (Val × Store) :=
  (Decimal.runNumber img (privateParser s) fuel).map fun (v,p) => (v,s.set parserOwner p)

-- Rebase references from the caller into each closure's exact private frame.
def missingService (img : Array String) (s : Store) (c : Val) : Option Val := do
  guard (missingCheck img && Cursor.check img && Decimal.errorsCheck img)
  let .node tag [a,b] := c | none
  guard (tag == "{closure@src/parser.rs:200:51: 200:53}")
  let .nat start ← readRef s a | none
  let parser ← readRef s b
  let g ← missingRead
  let f : Store := ((blank.set 1 (.node "{closure@src/parser.rs:200:51: 200:53}" [.ref 41 [],.ref 40 []])).set 41 (.nat start)).set 40 parser
  let t ← run (closureWorld img) g 5 0 f
  return t 0

def unterminatedService (img : Array String) (s : Store) (c : Val) : Option Val := do
  let .node tag [a,.str input] := c | none
  guard (tag == "{closure@src/parser.rs:228:58: 228:60}")
  let .nat start ← readRef s a | none
  runUnterminated img input start

-- Individual literal templates and formatting arguments are checked. There
-- is no first-party result oracle here.
def fmtArguments (name bytes : String) (args : List Val) : Option Val :=
  match args with
  | [.node "debug" [.char c]] =>
    if name == "Arguments::<'_>::new::<30, 1>" && bytes == "b\"\\x1bexpected \\',\\' or \\'}\\', found \\xc0\\x00" then some (.node "FmtArgs" [.str (MatchCLI.wrongClose false c)])
    else if name == "Arguments::<'_>::new::<23, 1>" && bytes == "b\"\\x14expected \\'}\\', found \\xc0\\x00" then some (.node "FmtArgs" [.str (MatchCLI.wrongClose true c)])
    else none
  | [.node "display" [.nat v], .node "display" [.nat m]] =>
    if name == "Arguments::<'_>::new::<59, 2>" && bytes == "b\"\\x17repetition upper bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00" then some (.node "FmtArgs" [.str (MatchCLI.limitText m 0 (some v))])
    else if name == "Arguments::<'_>::new::<59, 2>" && bytes == "b\"\\x17repetition lower bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00" then some (.node "FmtArgs" [.str (MatchCLI.limitText m v none)])
    else none
  | _ => none

def tryBranch (v : Val) : Option Val := match v with
  | .node "Ok" [a] => some (.node "Continue" [a])
  | .node "Err" [a] => some (.node "Break" [errVal a])
  | _ => none

def parserCalls (img : Array String) (numberFuel : Nat) (n : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  match n,args with
    | "Parser::<'_>::peek",[.ref 180 []] => peekService img s
    | "Parser::<'_>::bump",[.ref 180 []] => bumpService img s
    | "Parser::<'_>::parse_number",[.ref 180 []] => numberService img numberFuel s
    | "std::option::Option::<(usize, char)>::expect",[.node "Some" [v],.str "opening brace"] => some (v,s)
    | "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>",
      [.node "Some" [v],_] => some (okVal v,s)
    | "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>",
      [.node "None" [],c] => (missingService img s c).map (fun e => (errVal e,s))
    | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>",
      [.node "Some" [v],_] => some (okVal v,s)
    | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>",
      [.node "None" [],c] => (unterminatedService img s c).map (fun e => (errVal e,s))
    | _,_ => none

def branchCalls (n : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  match n,args with
    | "<Result<std::option::Option<usize>, FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
    | "<Result<usize, FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
    | "<Result<(usize, char), FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
    | "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
      [.node "Err" [v]] => some (errVal v,s)
    | _,_ => none

def formatCalls (n : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  match n,args with
    | "core::fmt::rt::Argument::<'_>::new_debug::<char>", [r] => do
      let .char c ← readRef s r | none
      return (.node "debug" [.char c],s)
    | "core::fmt::rt::Argument::<'_>::new_display::<usize>", [r] => do
      let .nat d ← readRef s r | none
      return (.node "display" [.nat d],s)
    | "Arguments::<'_>::new::<30, 1>", [.str bytes,r] => do
      let .node "[]" vs ← readRef s r | none
      let v ← fmtArguments n bytes vs
      return (v,s)
    | "Arguments::<'_>::new::<23, 1>", [.str bytes,r] => do
      let .node "[]" vs ← readRef s r | none
      let v ← fmtArguments n bytes vs
      return (v,s)
    | "Arguments::<'_>::new::<59, 2>", [.str bytes,r] => do
      let .node "[]" vs ← readRef s r | none
      let v ← fmtArguments n bytes vs
      return (v,s)
    | "format",[.node "FmtArgs" [.str msg]] => some (.str msg,s)
    | "must_use::<std::string::String>",[.str msg] => some (.str msg,s)
    | _,_ => none

def errorCalls (img : Array String) (n : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  match n,args with
    | "FrontendError::syntax::<std::string::String>", [.str msg,sp] =>
      (FrontendErrors.syntaxError img msg sp).map (·,s)
    | "FrontendError::unsupported::<std::string::String>", [.str msg,sp] =>
      (FrontendErrors.unsupported img msg sp).map (·,s)
    | _,_ => none

def syntaxWorld (img : Array String) (numberFuel : Nat) : World where
  const _ := none
  tagNumber := Decimal.tags
  call n args s :=
    if n ∈ ["Parser::<'_>::peek", "Parser::<'_>::bump", "Parser::<'_>::parse_number", "std::option::Option::<(usize, char)>::expect", "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>", "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>"] then parserCalls img numberFuel n args s
    else if n ∈ ["<Result<std::option::Option<usize>, FrontendError> as Try>::branch", "<Result<usize, FrontendError> as Try>::branch", "<Result<(usize, char), FrontendError> as Try>::branch", "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"] then branchCalls n args s
    else if n ∈ ["core::fmt::rt::Argument::<'_>::new_debug::<char>", "core::fmt::rt::Argument::<'_>::new_display::<usize>", "Arguments::<'_>::new::<30, 1>", "Arguments::<'_>::new::<23, 1>", "Arguments::<'_>::new::<59, 2>", "format", "must_use::<std::string::String>"] then formatCalls n args s
    else if n ∈ ["FrontendError::syntax::<std::string::String>", "FrontendError::unsupported::<std::string::String>"] then errorCalls img n args s
    else (closureWorld img).call n args s

def syntaxCheck (img : Array String) : Bool :=
  braceCheck img && Decimal.check img && missingCheck img && unterminatedCheck img &&
    FrontendErrors.unsupportedCheck img

def runBraces (img : Array String) (input : String) (pos maximum numberFuel : Nat) : Option (Val × Val) := do
  guard (syntaxCheck img)
  let g ← braceRead
  let t ← run (syntaxWorld img numberFuel) g 78 0 (frame input pos maximum)
  return (t 0,t parserOwner)

end RegexRel.OneReader.Brace
