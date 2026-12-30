import RegexRel.OneReader.NumberEntry
import RegexRel.RustParserRepeat

namespace RegexRel.OneReader.Brace
open LinkedBodies (Capture)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def missingCapture : Capture := ⟨55812, 55823, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier::{closure#0}(_1: {closure@src/parser.rs:200:51: 200:53}) -> FrontendError {", [
  (["_6 = no_retag copy (_1.0: &usize);", "_4 = copy (*_6);", "_7 = no_retag copy (_1.1: &parser::Parser<'_>);"], "_5 = Parser::<'_>::current_offset(copy _7) -> [return: bb1, unwind unreachable];"),
  ([], "_3 = Span::new(move _4, move _5) -> [return: bb2, unwind unreachable];"),
  ([], "_2 = FrontendError::syntax::<&str>(const \"expected a decimal lower bound after '{'\", move _3) -> [return: bb3, unwind unreachable];"),
  ([], "_0 = FrontendError::with_hint::<&str>(move _2, const \"use forms such as {2}, {2,}, or {2,5}\") -> [return: bb4, unwind unreachable];"),
  ([], "return;")]⟩

def missingPrefix : List String := [
  "    debug start => (*(_1.0: &usize));",
  "    debug self => (*(_1.1: &parser::Parser<'_>));",
  "    let mut _0: parser::FrontendError;",
  "    let mut _2: parser::FrontendError;",
  "    let mut _3: ast::Span;",
  "    let mut _4: usize;",
  "    let mut _5: usize;",
  "    let mut _6: &usize;",
  "    let mut _7: &parser::Parser<'_>;",
  ""
]

def missingLocals : Nat → Option String
  | 0 => some "parser::FrontendError"
  | 2 => some "parser::FrontendError"
  | 3 => some "ast::Span"
  | 4 => some "usize"
  | 5 => some "usize"
  | 6 => some "&usize"
  | 7 => some "&parser::Parser<'_>"
  | _ => none

def missingRead := compileTyped missingLocals missingCapture.text

def unterminatedCapture : Capture := ⟨55859, 55869, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier::{closure#1}(_1: {closure@src/parser.rs:228:58: 228:60}) -> FrontendError {", [
  (["_5 = no_retag copy (_1.0: &usize);", "_3 = copy (*_5);", "_6 = no_retag copy (_1.1: &str);"], "_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"),
  ([], "_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"),
  ([], "_0 = FrontendError::syntax::<&str>(const \"unterminated repetition\", move _2) -> [return: bb3, unwind unreachable];"),
  ([], "return;")]⟩

def unterminatedPrefix : List String := [
  "    debug start => (*(_1.0: &usize));",
  "    debug self__input => (*(_1.1: &str));",
  "    let mut _0: parser::FrontendError;",
  "    let mut _2: ast::Span;",
  "    let mut _3: usize;",
  "    let mut _4: usize;",
  "    let mut _5: &usize;",
  "    let mut _6: &str;",
  ""
]

def unterminatedLocals : Nat → Option String
  | 0 => some "parser::FrontendError"
  | 2 => some "ast::Span"
  | 3 => some "usize"
  | 4 => some "usize"
  | 5 => some "&usize"
  | 6 => some "&str"
  | _ => none

def unterminatedRead := compileTyped unterminatedLocals unterminatedCapture.text

def missingCode : List Code := [{ body := [(⟨6, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 0]⟩)), (⟨4, []⟩, Rhs.use (Arg.at ⟨6, [Step.deref]⟩)), (⟨7, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 1]⟩))], last := End.call ⟨5, []⟩ "Parser::<'_>::current_offset" [Arg.at ⟨7, []⟩] 1 },
  { body := [], last := End.call ⟨3, []⟩ "Span::new" [Arg.at ⟨4, []⟩, Arg.at ⟨5, []⟩] 2 },
  { body := [], last := End.call ⟨2, []⟩ "FrontendError::syntax::<&str>" [Arg.str "expected a decimal lower bound after '{'", Arg.at ⟨3, []⟩] 3 },
  { body := [], last := End.call ⟨0, []⟩ "FrontendError::with_hint::<&str>" [Arg.at ⟨2, []⟩, Arg.str "use forms such as {2}, {2,}, or {2,5}"] 4 },
  { body := [], last := End.ret }]

def missingCheck (img : Array String) : Bool :=
  Decimal.exactCapture missingCapture missingPrefix img && decide (missingRead = some missingCode)

theorem missingLowered {img} (ok : missingCheck img = true) :
    missingRead = some missingCode := by
  simp only [missingCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

def unterminatedCode : List Code := [{ body := [(⟨5, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 0]⟩)), (⟨3, []⟩, Rhs.use (Arg.at ⟨5, [Step.deref]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 1]⟩))], last := End.call ⟨4, []⟩ "core::str::<impl str>::len" [Arg.at ⟨6, []⟩] 1 },
  { body := [], last := End.call ⟨2, []⟩ "Span::new" [Arg.at ⟨3, []⟩, Arg.at ⟨4, []⟩] 2 },
  { body := [], last := End.call ⟨0, []⟩ "FrontendError::syntax::<&str>" [Arg.str "unterminated repetition", Arg.at ⟨2, []⟩] 3 },
  { body := [], last := End.ret }]

def unterminatedCheck (img : Array String) : Bool :=
  Decimal.exactCapture unterminatedCapture unterminatedPrefix img && decide (unterminatedRead = some unterminatedCode)

theorem unterminatedLowered {img} (ok : unterminatedCheck img = true) :
    unterminatedRead = some unterminatedCode := by
  simp only [unterminatedCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

end RegexRel.OneReader.Brace
