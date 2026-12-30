import RegexRel.OneReader.GroupSccRepeatPlainAny
import RegexRel.OneReader.ClassParserSupport
import RegexRel.OneReader.FrontendErrors
import RegexRel.MatchCLI

/-! Repeat's extended service world. All first-party auxiliary constructor
calls use their checked captured implementations. The atom and cursor
callback and the braced callback are explicit interprocedural interfaces,
not result oracles. Box::new is the E3/E4-V owned-value allocation contract:
the returned box owns exactly its supplied Expr value; no byte-address or
allocation success theorem is claimed. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

abbrev BraceCall := Val → Option (Val × Val)

def repeatGate (img : Array String) : Bool :=
  checkFixed img && ClassParser.spanJoinCheck img && FrontendErrors.newCheck img &&
    FrontendErrors.syntaxCheck img && FrontendErrors.unsupportedCheck img && FrontendErrors.hintCheck img

structure RepeatReady (img : Array String) : Prop where
  group : checkFixed img = true
  joinSpan : ClassParser.spanJoinCheck img = true
  newError : FrontendErrors.newCheck img = true
  syntaxOk : FrontendErrors.syntaxCheck img = true
  unsupported : FrontendErrors.unsupportedCheck img = true
  hint : FrontendErrors.hintCheck img = true

theorem repeatReady {img} (g : repeatGate img = true) : RepeatReady img := by
  simp only [repeatGate,Bool.and_eq_true] at g
  exact ⟨g.1.1.1.1.1,g.1.1.1.1.2,g.1.1.1.2,g.1.1.2,g.1.2,g.2⟩

def suffixMessage (c : Char) : String :=
  "lazy or possessive quantifier suffix " ++ MatchCLI.showChar c ++ " is not supported"
def repeatedMessage (c : Char) : String :=
  "multiple quantifiers are not allowed; found " ++ MatchCLI.showChar c

def suffixHint := "remove the suffix; language relations ignore backtracking preference"

def suffixTemplate := "b\"%lazy or possessive quantifier suffix \\xc0\\x11 is not supported\\x00"
def repeatedTemplate := "b\",multiple quantifiers are not allowed; found \\xc0\\x00"

def repeatTry (v : Val) : Option Val :=
  match v with
  | .node "Ok" [v] => some (.node "Continue" [v])
  | .node "Err" [v] => some (.node "Break" [.node "Err" [v]])
  | _ => none

def braceTransfer (brace : BraceCall) (r : Val) (s : Store) : Option (Val × Store) := do
  let owner ← readRef s r
  let (v,next) ← brace owner
  return (v,← putRef s r next)

def repeatWorld (img : Array String) (invoke : Invoke) (brace : BraceCall) : World :=
  { world fixed {} invoke with call := fun n args s =>
    match n,args with
    | "Parser::<'_>::parse_braced_quantifier",[r] => braceTransfer brace r s
    | "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch",[v] =>
      (repeatTry v).map (·,s)
    | "Span::join",[l,r] => (ClassParser.runSpanJoin img l r).map (·,s)
    | "Box::<Expr>::new",[v@(.node "Expr" [_,_])] => some (.node "Box" [v],s)
    | "core::fmt::rt::Argument::<'_>::new_debug::<char>",[r] => do
      let .char c ← readRef s r | none
      return (.node "debug" [.char c],s)
    | "Arguments::<'_>::new::<58, 1>",[.str b,r] => do
      guard (b == suffixTemplate)
      let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
      return (.node "FmtArgs" [.str (suffixMessage c)],s)
    | "Arguments::<'_>::new::<47, 1>",[.str b,r] => do
      guard (b == repeatedTemplate)
      let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
      return (.node "FmtArgs" [.str (repeatedMessage c)],s)
    | "format",[.node "FmtArgs" [v@(.str _)]] => some (v,s)
    | "must_use::<std::string::String>",[v@(.str _)] => some (v,s)
    | "FrontendError::unsupported::<std::string::String>",[.str m,sp] =>
      (FrontendErrors.unsupported img m sp).map (·,s)
    | "FrontendError::syntax::<std::string::String>",[.str m,sp] =>
      (FrontendErrors.syntaxError img m sp).map (·,s)
    | "FrontendError::with_hint::<&str>",[e,.str msg] => do
      let (out,old) ← FrontendErrors.withHint img e msg
      guard (old == FrontendErrors.absent)
      return (out,s)
    | _,_ => (world fixed {} invoke).call n args s }

def repeatOut (kind : Val) (lo hi minimum : Nat) (maximum : Option Nat) (start stop : Nat) : Val :=
  expr (.node "Repeat" [.node "Box" [expr kind lo hi],.nat minimum,option (maximum.map Val.nat)])
    (min lo start) (max hi stop)

def checkedRepeat (img : Array String) (invoke : Invoke) (brace : BraceCall) (blocks : Nat)
    (owner : Val) : Option (Val × Val) := do
  guard (repeatGate img)
  let g ← ParserGroupCode.repeatBody.lower
  let t ← run (repeatWorld img invoke brace) g blocks 0 (frame owner)
  return (t 0,t parserOwner)

end RegexRel.OneReader.ParserGroup
