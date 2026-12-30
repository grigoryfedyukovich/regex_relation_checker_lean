import RegexRel.OneReader.ClosedCallbackFrame
import RegexRel.OneReader.EscapeLiteralWorld
import RegexRel.OneReader.BraceClosures
import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.ClosedCallbacks
open LinkedBodies (Capture)

inductive ParserChild where
  | current | alt | concat | escape | atomEof | classEof | missing | unterminated | add | overflow | hint

def parserChildren : List (String × ParserChild) := [
  (parserClosure "current_offset", .current),
  (parserClosure "parse_alt", .alt),
  (parserClosure "parse_concat", .concat),
  (parserClosure "parse_escape", .escape),
  (parserClosure "parse_atom", .atomEof),
  (parserClosure "parse_class_atom", .classEof),
  (parserClosure "parse_braced_quantifier", .missing),
  (parserClosure "parse_braced_quantifier" 1, .unterminated),
  (parserClosure "parse_number", .add),
  (parserClosure "parse_number" 1, .overflow),
  (defaultHintName, .hint)]

def parserChild (name : String) : Option ParserChild :=
  (parserChildren.find? (fun p => p.1 == name)).map Prod.snd

def ParserChild.capture : ParserChild → Capture
  | .current => Cursor.clos
  | .alt => ParserGroupCode.altEndCapture
  | .concat => ParserGroupCode.concatEndCapture
  | .escape => Leaves.Id.escapeOffset.capture
  | .atomEof => EscapeLiteralCode.atomEofCapture
  | .classEof => EscapeLiteralCode.classEofCapture
  | .missing => Brace.missingCapture
  | .unterminated => Brace.unterminatedCapture
  | .add => Decimal.addCapture
  | .overflow => Decimal.overflowCapture
  | .hint => FrontendErrors.defaultHintCapture

def ParserChild.initial (kind : ParserChild) (args : List Val) (s : Store) : Option Store :=
  match kind, args with
  | .current, [_,pair] => some (emptyStore.set 2 pair)
  | .escape, [_,r] | .alt, [_,r] | .concat, [_,r] =>
    (readRef s r).map (Leaves.refFrame emptyStore 2)
  | .atomEof, [.node "{closure@src/parser.rs:295:50: 295:52}" [.str input]] =>
    some (EscapeLiteral.atomEofFrame input)
  | .classEof, [.node "{closure@src/parser.rs:504:50: 504:52}" [r,.str input]] => do
    let .nat start ← readRef s r | none
    return EscapeLiteral.classEofFrame input start
  | .missing, [.node "{closure@src/parser.rs:200:51: 200:53}" [startRef,parserRef]] => do
    let .nat start ← readRef s startRef | none
    let owner ← readRef s parserRef
    let rebased := Val.node "{closure@src/parser.rs:200:51: 200:53}" [.ref 41 [],.ref 40 []]
    return ((Decimal.blank.set 1 rebased).set 41 (.nat start)).set 40 owner
  | .unterminated, [.node "{closure@src/parser.rs:228:58: 228:60}" [r,.str input]] => do
    let .nat start ← readRef s r | none
    return Brace.unterminatedFrame input start
  | .add, [.node "{closure@src/parser.rs:281:27: 281:34}" [r],.nat a] => do
    let .nat digit ← readRef s r | none
    return Decimal.addFrame a digit
  | .overflow, [.node "{closure@src/parser.rs:282:29: 282:31}" [a,b,c]] => do
    let .nat lo ← readRef s a | none
    let .nat offset ← readRef s b | none
    let .char ch ← readRef s c | none
    return Decimal.overflowFrame lo offset ch
  | .hint, [.node "FrontendError::with_default_hint" [],err] => some (FrontendErrors.frame [err])
  | _, _ => none

def ParserChild.finish (kind : ParserChild) (caller output : Store) : Option (Val × Store) :=
  match kind with
  | .hint => some (output 0, caller.set 90 (output FrontendErrors.dropLog))
  | _ => some (output 0,caller)

def ParserChild.world (img : Array String) : ParserChild → World
  | .current => inertWorld
  | .alt | .concat | .escape => Leaves.world
  | .atomEof | .classEof => EscapeLiteral.commonWorld img
  | .missing | .unterminated => Brace.closureWorld img
  | .add | .overflow => Decimal.leafWorld img
  | .hint => FrontendErrors.services

def parserInput : Inputs := fun name args s => do
  let kind ← parserChild name
  let initial ← kind.initial args s
  return ⟨kind.capture,initial,kind.finish s⟩

def parserWorldSeed (img : Array String) (name : String) : Option World :=
  (parserChild name).map (ParserChild.world img)

theorem parserInput_exact {name args s input}
    (selected : parserInput name args s = some input) :
    ∃ kind, parserChild name = some kind ∧ kind.initial args s = some input.initial ∧
      input.capture = kind.capture ∧ input.finish = kind.finish s := by
  simp only [parserInput, Bind.bind, Option.bind_eq_some_iff] at selected
  obtain ⟨kind, identified, initial, packet, selected⟩ := selected
  have same := (Option.some.inj selected).symm
  subst input
  exact ⟨kind,identified,packet,rfl,rfl⟩

end RegexRel.OneReader.ClosedCallbacks
