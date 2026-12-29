import RegexRel.OneReader.ParserGroupCode
import RegexRel.OneReader.CursorModel
import RegexRel.RustParserRecursive

/-! A bounded value-frame interpreter for the actual four mutually recursive
parser bodies. Every recursive call gets a fresh frame with a copy of the one
parser owner. Only the returned value and the updated owner cross the boundary.
The limited standard-library service below handles successful ordinary groups,
empty/anchor expressions, concatenation and alternation. All unsupported
calls have no result. The Box macro uses an explicit value-memory allocation
contract on a frame-private backing slot; its compiled physical checks still
run. No physical allocation or denial theorem is asserted here. -/
namespace RegexRel.OneReader.ParserGroup
open ParserGroupCode
open LinkedBodies (Capture)
open RustParserRecursive

set_option maxRecDepth 10000

inductive Id where
  | alt | concat | repeat | atom | offset | peek | bump
  deriving DecidableEq, Repr

def Id.body : Id → Body
  | .alt => altBody | .concat => concatBody | .repeat => repeatBody
  | .atom => atomBody | .offset => offsetBody | .peek => peekBody | .bump => bumpBody

def identify (name : String) : Option Id :=
  match name with
  | "Parser::<'_>::parse_alt" => some .alt
  | "Parser::<'_>::parse_concat" => some .concat
  | "Parser::<'_>::parse_repeat" => some .repeat
  | "Parser::<'_>::parse_atom" => some .atom
  | "Parser::<'_>::current_offset" => some .offset
  | "Parser::<'_>::peek" => some .peek
  | "Parser::<'_>::bump" => some .bump
  | _ => none

structure Programs where
  main : Id → List Code
  span : List Code
  expr : List Code
  offsetEnd : List Code
  concatEnd : List Code
  altEnd : List Code

def programs : Programs :=
  ⟨fun i => i.body.lower.getD [], spanBody.lower.getD [], exprBody.lower.getD [],
    offsetEndBody.lower.getD [], concatEndBody.lower.getD [], altEndBody.lower.getD []⟩

structure Layout where
  align : Nat := 8
  size : Nat := 48
  address : Nat := 8
  deriving Repr

def ty := "std::mem::MaybeUninit<[ast::Expr; 1]>"

def tags : String → Nat
  | "Some" | "Err" | "Break" => 1
  | _ => 0

def constants (layout : Layout) (name : String) : Option Val :=
  if name == layoutName ty "ALIGN" then some (.nat layout.align)
  else if name == layoutName ty "SIZE" then some (.nat layout.size)
  else if name == "ZeroSized: {closure@src/parser.rs:112:18: 112:31}" ||
    name == "ZeroSized: {closure@src/parser.rs:123:39: 123:45}" ||
    name == "ZeroSized: {closure@src/parser.rs:140:36: 140:42}" then some (.node "ZeroSized" [])
  else none

def parserOwner : Nat := 100
def allocation : Nat := 101

def fresh : Store := fun _ => .released

def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

def putRef (s : Store) (r : Val) (v : Val) : Option Store := do
  let .ref n path := r | none
  return s.set n (← put v (s n) path)

def option (v : Option Val) : Val :=
  match v with | none => .node "None" [] | some v => .node "Some" [v]

def unit : Val := .node "()" []

def inert : World := ⟨tags, fun _ => none, fun _ _ _ => none⟩

/-- The one-block constructors and map closures are executed as compiled
bodies. The library dispatcher provides their actual arguments; the return
is extracted before discarding their private temporary slots. -/
def executeLeaf (code : List Code) (args : List Val) : Option Val :=
  (run inert code 1 0 ((args.zipIdx).foldl (fun s (a,n) => s.set (n+1) a) fresh)).map (· 0)

def executeReadLeaf (code : List Code) (s : Store) (v : Val) : Option Val := do
  let x ← readRef s v
  let frame := (fresh.set 10 x).set 2 (.ref 10 [])
  (run inert code 1 0 frame).map (· 0)

def optionRead (code : List Code) (s : Store) (v : Val) : Option Val :=
  match v with
  | .node "None" [] => some (option none)
  | .node "Some" [x] => (executeReadLeaf code s x).map (fun a => option (some a))
  | _ => none

def service (p : Programs) (layout : Layout) : Call := fun name args s => do
  match name, args with
  | "Span::new", [a,b] => return (← executeLeaf p.span [a,b], s)
  | "Expr::new", [a,b] => return (← executeLeaf p.expr [a,b], s)
  | "<Vec<(usize, char)> as Deref>::deref", [v@(.ref ..)]
  | "<Vec<Expr> as Deref>::deref", [v@(.ref ..)] =>
    let .node "slice" _ ← readRef s v | none
    return (v,s)
  | "core::slice::<impl [(usize, char)]>::get::<usize>", [v@(.ref r path), .nat i] =>
    let .node "slice" xs ← readRef s v | none
    return (option (xs[i]?.map fun _ => .ref r (path ++ [i])), s)
  | "std::option::Option::<&(usize, char)>::copied", [.node "None" []] =>
    return (option none,s)
  | "std::option::Option::<&(usize, char)>::copied", [.node "Some" [r]] =>
    return (option (some (← readRef s r)),s)
  | "std::option::Option::<(usize, char)>::is_some", [r] =>
    match ← readRef s r with
    | .node "Some" [_] => return (.bool true,s)
    | .node "None" [] => return (.bool false,s)
    | _ => none
  | "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>",
      [v,.node "ZeroSized" []] =>
    match v with
    | .node "None" [] => return (option none,s)
    | .node "Some" [entry] => return (option (some (← executeLeaf p.offsetEnd [unit,entry])),s)
    | _ => none
  | "core::str::<impl str>::len", [.str t] => return (.nat t.utf8ByteSize,s)
  | "std::option::Option::<usize>::unwrap_or", [.node "None" [],d] => return (d,s)
  | "std::option::Option::<usize>::unwrap_or", [.node "Some" [v],_] => return (v,s)
  | "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>",
      [.node "Some" [v],.node _ _] => return (.node "Ok" [v],s)
  | "<Result<(usize, char), FrontendError> as Try>::branch", [.node "Ok" [v]]
  | "<Result<Expr, FrontendError> as Try>::branch", [.node "Ok" [v]] =>
    return (.node "Continue" [v],s)
  | "<Result<(usize, char), FrontendError> as Try>::branch", [.node "Err" [v]]
  | "<Result<Expr, FrontendError> as Try>::branch", [.node "Err" [v]] =>
    return (.node "Break" [.node "Err" [v]],s)
  | "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
      [v@(.node "Err" [_])] => return (v,s)
  | "char::methods::<impl char>::len_utf8", [.char c] =>
    return (.nat c.utf8Size,s)
  | "Box::<[Expr; 1]>::new_uninit", [] =>
    let .released := s allocation | none
    let backing := .node "MaybeUninit" [.released, .node "ManuallyDrop" [.node "[]" [.released]]]
    return (.node "Box" [.boxPointer ty layout.address allocation []], s.set allocation backing)
  | "std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>",
      [.node "Box" [.boxPointer t a r path]] =>
    guard (t == ty && a == layout.address && r == allocation && path.isEmpty)
    let .node "[]" [v@(.node "Expr" [_kind,_span])] ← sub (s r) [1,0] | none
    return (.node "slice" [v],s.set r .released)
  | "Vec::<Expr>::new", [] => return (.node "slice" [],s)
  | "Vec::<Expr>::push", [r,v@(.node "Expr" [_kind,_span])] =>
    let .node "slice" xs ← readRef s r | none
    return (unit,← putRef s r (.node "slice" (xs ++ [v])))
  | "Vec::<Expr>::len", [r] =>
    let .node "slice" xs ← readRef s r | none
    return (.nat xs.length,s)
  | "Vec::<Expr>::pop", [r] =>
    let .node "slice" xs ← readRef s r | none
    return (option xs.getLast?,← putRef s r (.node "slice" (xs.take (xs.length-1))))
  | "core::slice::<impl [Expr]>::last", [v@(.ref r path)] =>
    let .node "slice" xs ← readRef s v | none
    return (option (xs.getLast?.map fun _ => .ref r (path ++ [xs.length-1])),s)
  | "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>",
      [v,.node "ZeroSized" []] => return (← optionRead p.altEnd s v,s)
  | "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>",
      [v,.node "ZeroSized" []] => return (← optionRead p.concatEnd s v,s)
  | "std::option::Option::<Expr>::expect", [.node "Some" [v],_]
  | "std::option::Option::<(usize, char)>::expect", [.node "Some" [v],_] =>
    return (v,s)
  | "@drop", [r,_] =>
    -- End.next supplies the pre-drop value alongside the resolved place.
    match ← readRef s r with
    | .node "slice" _ | .node "Expr" [_,_] => return (unit,s)
    | .node "Box" [.boxPointer t _addr root _path] =>
      guard (t == ty && root == allocation)
      return (unit,s.set root .released)
    | _ => none
  | _,_ => none

def frame (owner : Val) : Store :=
  (fresh.set parserOwner owner).set 1 (.ref parserOwner [])

def transfer (invoke : Id → Val → Option (Val × Val))
    (id : Id) (args : List Val) (s : Store) : Option (Val × Store) := do
  let [r@(.ref ..)] := args | none
  let owner ← readRef s r
  let (v,next) ← invoke id owner
  return (v,← putRef s r next)

def world (p : Programs) (layout : Layout) (invoke : Id → Val → Option (Val × Val)) : World :=
  ⟨tags, constants layout, fun name args s =>
    match identify name with
    | some id => transfer invoke id args s
    | none => service p layout name args s⟩

/-- Depth fuel is independent of local block fuel and is decremented on
all interprocedural parser edges. Each local MIR statement is still
executed by OneReader.run. -/
def execute (p : Programs) (layout : Layout) (blocks : Nat) :
    Nat → Id → Val → Option (Val × Val)
  | 0, _, _ => none
  | depth+1, id, owner => do
    let .node "Parser" [_input,.node "slice" _chars,.nat _,_config] := owner | none
    let out ← run (world p layout (execute p layout blocks depth))
      (p.main id) blocks 0 (frame owner)
    return (out 0,out parserOwner)

def runChecked (img : Array String) (layout : Layout) (depth blocks : Nat)
    (id : Id) (input : String) (cursor : Nat := 0) : Option (Val × Val) :=
  if ParserGroupCode.check img then
    execute programs layout blocks depth id (Cursor.parser input cursor unit).encoded
  else none

def readPos : Val → Option Nat
  | .node "Parser" [_,_,.nat n,_] => some n
  | _ => none

def observe (o : Option (Val × Val)) : Option (Val × Nat) := do
  let (v,owner) ← o
  return (v,← readPos owner)

def span (start stop : Nat) : Val := .node "Span" [.nat start, .nat stop]
def expr (kind : Val) (start stop : Nat) : Val := .node "Expr" [kind,span start stop]
def emptyExpr (start stop : Nat) : Val := expr (.node "Empty" []) start stop

/-- On a recursive parser call, no local or allocation from the callee
escapes as a caller slot. Only the selected parser owner is changed. -/
theorem transfer_other (invoke : Id → Val → Option (Val × Val))
    (id : Id) (s t : Store) (root other : Nat) (path : List Nat)
    (v : Val) (diff : other ≠ root)
    (ran : transfer invoke id [.ref root path] s = some (v,t)) : t other = s other := by
  cases held : sub (s root) path with
  | none => simp [transfer,readRef,held] at ran
  | some owner =>
    cases called : invoke id owner with
    | none => simp [transfer,readRef,held,called] at ran
    | some x =>
      rcases x with ⟨value,next⟩
      cases changed : put next (s root) path with
      | none => simp [transfer,readRef,held,called,putRef,changed] at ran
      | some update =>
        simp [transfer,readRef,held,called,putRef,changed] at ran
        rw [← ran.2]
        simp [Store.set,diff]

theorem no_depth (p : Programs) (layout : Layout) (blocks : Nat) (id : Id) (owner : Val) :
    execute p layout blocks 0 id owner = none := rfl

theorem checked_reject (img : Array String) (layout : Layout) (depth blocks : Nat)
    (id : Id) (input : String) (cursor : Nat) (rejected : ParserGroupCode.check img = false) :
    runChecked img layout depth blocks id input cursor = none := by
  simp [runChecked,rejected]

end RegexRel.OneReader.ParserGroup
