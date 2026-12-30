import RegexRel.OneReader.Cursor
import RegexRel.RustParserNumber
import RegexRel.OneReader.FrontendErrors
import RegexRel.OneReader.Leaves

namespace RegexRel.OneReader.Decimal
open LinkedBodies (Capture)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def numberCapture : Capture := ⟨55894, 55954, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number(_1: &mut Parser<'_>) -> Result<std::option::Option<usize>, FrontendError> {", [
  (["_3 = &(*_1);"], "_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"),
  (["_4 = const 0_usize;", "_5 = const false;"], "goto -> bb2;"),
  (["_7 = &(*_1);"], "_6 = Parser::<'_>::peek(move _7) -> [return: bb3, unwind unreachable];"),
  (["_8 = discriminant(_6);"], "switchInt(move _8) -> [1: bb4, 0: bb14, otherwise: bb11];"),
  (["_9 = copy (((_6 as Some).0: (usize, char)).0: usize);", "_10 = copy (((_6 as Some).0: (usize, char)).1: char);"], "_12 = char::methods::<impl char>::to_digit(copy _10, const 10_u32) -> [return: bb5, unwind unreachable];"),
  (["_13 = discriminant(_12);"], "switchInt(move _13) -> [1: bb6, 0: bb14, otherwise: bb11];"),
  (["_11 = copy ((_12 as Some).0: u32);", "_5 = const true;", "_18 = copy _4;"], "_17 = core::num::<impl usize>::checked_mul(move _18, const 10_usize) -> [return: bb7, unwind unreachable];"),
  (["_20 = &_11;", "_19 = {closure@src/parser.rs:281:27: 281:34} { digit: move _20 };"], "_16 = std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>(move _17, move _19) -> [return: bb8, unwind unreachable];"),
  (["_22 = &_2;", "_23 = &_9;", "_24 = &_10;", "_21 = {closure@src/parser.rs:282:29: 282:31} { start: move _22, offset: move _23, ch: move _24 };"], "_15 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>(move _16, move _21) -> [return: bb9, unwind unreachable];"),
  ([], "_14 = <Result<usize, FrontendError> as Try>::branch(move _15) -> [return: bb10, unwind unreachable];"),
  (["_25 = discriminant(_14);"], "switchInt(move _25) -> [0: bb12, 1: bb13, otherwise: bb11];"),
  ([], "unreachable;"),
  (["_27 = copy ((_14 as Continue).0: usize);", "_4 = copy _27;"], "_28 = Parser::<'_>::bump(copy _1) -> [return: bb2, unwind unreachable];"),
  (["_26 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _26) -> [return: bb16, unwind unreachable];"),
  (["_30 = copy _5;", "_31 = copy _4;"], "_29 = core::bool::<impl bool>::then_some::<usize>(move _30, move _31) -> [return: bb15, unwind unreachable];"),
  (["_0 = Result::<std::option::Option<usize>, FrontendError>::Ok(move _29);"], "goto -> bb16;"),
  ([], "return;")]⟩

def numberPrefix : List String := [
  "    debug self => _1;",
  "    let mut _0: std::result::Result<std::option::Option<usize>, parser::FrontendError>;",
  "    let _2: usize;",
  "    let mut _3: &parser::Parser<'_>;",
  "    let mut _6: std::option::Option<(usize, char)>;",
  "    let mut _7: &parser::Parser<'_>;",
  "    let mut _8: isize;",
  "    let mut _12: std::option::Option<u32>;",
  "    let mut _13: isize;",
  "    let mut _14: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, usize>;",
  "    let mut _15: std::result::Result<usize, parser::FrontendError>;",
  "    let mut _16: std::option::Option<usize>;",
  "    let mut _17: std::option::Option<usize>;",
  "    let mut _18: usize;",
  "    let mut _19: {closure@src/parser.rs:281:27: 281:34};",
  "    let mut _20: &u32;",
  "    let mut _21: {closure@src/parser.rs:282:29: 282:31};",
  "    let mut _22: &usize;",
  "    let mut _23: &usize;",
  "    let mut _24: &char;",
  "    let mut _25: isize;",
  "    let _28: std::option::Option<(usize, char)>;",
  "    let mut _29: std::option::Option<usize>;",
  "    let mut _30: bool;",
  "    let mut _31: usize;",
  "    scope 1 {",
  "        debug start => _2;",
  "        let mut _4: usize;",
  "        scope 2 {",
  "            debug value => _4;",
  "            let mut _5: bool;",
  "            scope 3 {",
  "                debug found => _5;",
  "                scope 4 {",
  "                    debug offset => _9;",
  "                    debug ch => _10;",
  "                    let _9: usize;",
  "                    let _10: char;",
  "                    let _11: u32;",
  "                    scope 5 {",
  "                        debug digit => _11;",
  "                        let _26: std::result::Result<!, parser::FrontendError>;",
  "                        let _27: usize;",
  "                        scope 6 {",
  "                            debug residual => _26;",
  "                            scope 7 {",
  "                            }",
  "                        }",
  "                        scope 8 {",
  "                            debug val => _27;",
  "                            scope 9 {",
  "                            }",
  "                        }",
  "                    }",
  "                }",
  "            }",
  "        }",
  "    }",
  ""
]

def numberLocals : Nat → Option String
  | 0 => some "std::result::Result<std::option::Option<usize>, parser::FrontendError>"
  | 2 => some "usize"
  | 3 => some "&parser::Parser<'_>"
  | 6 => some "std::option::Option<(usize, char)>"
  | 7 => some "&parser::Parser<'_>"
  | 8 => some "isize"
  | 12 => some "std::option::Option<u32>"
  | 13 => some "isize"
  | 14 => some "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, usize>"
  | 15 => some "std::result::Result<usize, parser::FrontendError>"
  | 16 => some "std::option::Option<usize>"
  | 17 => some "std::option::Option<usize>"
  | 18 => some "usize"
  | 19 => some "{closure@src/parser.rs:281:27: 281:34}"
  | 20 => some "&u32"
  | 21 => some "{closure@src/parser.rs:282:29: 282:31}"
  | 22 => some "&usize"
  | 23 => some "&usize"
  | 24 => some "&char"
  | 25 => some "isize"
  | 28 => some "std::option::Option<(usize, char)>"
  | 29 => some "std::option::Option<usize>"
  | 30 => some "bool"
  | 31 => some "usize"
  | 4 => some "usize"
  | 5 => some "bool"
  | 9 => some "usize"
  | 10 => some "char"
  | 11 => some "u32"
  | 26 => some "std::result::Result<!, parser::FrontendError>"
  | 27 => some "usize"
  | _ => none

def numberRead := compileTyped numberLocals numberCapture.text

def addCapture : Capture := ⟨56047, 56055, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#0}(_1: {closure@src/parser.rs:281:27: 281:34}, _2: usize) -> std::option::Option<usize> {", [
  (["_5 = no_retag copy (_1.0: &u32);", "_4 = copy (*_5);", "_3 = move _4 as usize (IntToInt);"], "_0 = core::num::<impl usize>::checked_add(copy _2, move _3) -> [return: bb1, unwind unreachable];"),
  ([], "return;")]⟩

def addPrefix : List String := [
  "    debug value => _2;",
  "    debug digit => (*(_1.0: &u32));",
  "    let mut _0: std::option::Option<usize>;",
  "    let mut _3: usize;",
  "    let mut _4: u32;",
  "    let mut _5: &u32;",
  ""
]

def addLocals : Nat → Option String
  | 0 => some "std::option::Option<usize>"
  | 3 => some "usize"
  | 4 => some "u32"
  | 5 => some "&u32"
  | _ => none

def addRead := compileTyped addLocals addCapture.text

def overflowCapture : Capture := ⟨56067, 56084, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#1}(_1: {closure@src/parser.rs:282:29: 282:31}) -> FrontendError {", [
  (["_10 = no_retag copy (_1.0: &usize);", "_4 = copy (*_10);", "_11 = no_retag copy (_1.1: &usize);", "_6 = copy (*_11);", "_12 = no_retag copy (_1.2: &char);", "_8 = copy (*_12);"], "_7 = char::methods::<impl char>::len_utf8(move _8) -> [return: bb1, unwind unreachable];"),
  (["_9 = AddWithOverflow(copy _6, copy _7);"], "assert(!move (_9.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _6, move _7) -> [success: bb2, unwind unreachable];"),
  (["_5 = move (_9.0: usize);"], "_3 = Span::new(move _4, move _5) -> [return: bb3, unwind unreachable];"),
  ([], "_2 = FrontendError::syntax::<&str>(const \"repetition bound overflows the representable range\", move _3) -> [return: bb4, unwind unreachable];"),
  ([], "_0 = FrontendError::with_hint::<&str>(move _2, const \"use a smaller bound no greater than the platform usize maximum\") -> [return: bb5, unwind unreachable];"),
  ([], "return;")]⟩

def overflowPrefix : List String := [
  "    debug start => (*(_1.0: &usize));",
  "    debug offset => (*(_1.1: &usize));",
  "    debug ch => (*(_1.2: &char));",
  "    let mut _0: parser::FrontendError;",
  "    let mut _2: parser::FrontendError;",
  "    let mut _3: ast::Span;",
  "    let mut _4: usize;",
  "    let mut _5: usize;",
  "    let mut _6: usize;",
  "    let mut _7: usize;",
  "    let mut _8: char;",
  "    let mut _9: (usize, bool);",
  "    let mut _10: &usize;",
  "    let mut _11: &usize;",
  "    let mut _12: &char;",
  ""
]

def overflowLocals : Nat → Option String
  | 0 => some "parser::FrontendError"
  | 2 => some "parser::FrontendError"
  | 3 => some "ast::Span"
  | 4 => some "usize"
  | 5 => some "usize"
  | 6 => some "usize"
  | 7 => some "usize"
  | 8 => some "char"
  | 9 => some "(usize, bool)"
  | 10 => some "&usize"
  | 11 => some "&usize"
  | 12 => some "&char"
  | _ => none

def overflowRead := compileTyped overflowLocals overflowCapture.text

def numberCode : List Code := [{ body := [(⟨3, []⟩, Rhs.ref ⟨1, [Step.deref]⟩)], last := End.call ⟨2, []⟩ "Parser::<'_>::current_offset" [Arg.at ⟨3, []⟩] 1 },
  { body := [(⟨4, []⟩, Rhs.use (Arg.nat 0)), (⟨5, []⟩, Rhs.use (Arg.bool false))], last := End.goto 2 },
  { body := [(⟨7, []⟩, Rhs.ref ⟨1, [Step.deref]⟩)], last := End.call ⟨6, []⟩ "Parser::<'_>::peek" [Arg.at ⟨7, []⟩] 3 },
  { body := [(⟨8, []⟩, Rhs.disc ⟨6, []⟩)], last := End.switch (Arg.at ⟨8, []⟩) [(1, 4), (0, 14)] (some 11) },
  { body := [(⟨9, []⟩, Rhs.use (Arg.at ⟨6, [Step.variant "Some", Step.field 0, Step.field 0]⟩)), (⟨10, []⟩, Rhs.use (Arg.at ⟨6, [Step.variant "Some", Step.field 0, Step.field 1]⟩))], last := End.call ⟨12, []⟩ "char::methods::<impl char>::to_digit" [Arg.at ⟨10, []⟩, Arg.nat 10] 5 },
  { body := [(⟨13, []⟩, Rhs.disc ⟨12, []⟩)], last := End.switch (Arg.at ⟨13, []⟩) [(1, 6), (0, 14)] (some 11) },
  { body := [(⟨11, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Some", Step.field 0]⟩)), (⟨5, []⟩, Rhs.use (Arg.bool true)), (⟨18, []⟩, Rhs.use (Arg.at ⟨4, []⟩))], last := End.call ⟨17, []⟩ "core::num::<impl usize>::checked_mul" [Arg.at ⟨18, []⟩, Arg.nat 10] 7 },
  { body := [(⟨20, []⟩, Rhs.ref ⟨11, []⟩), (⟨19, []⟩, Rhs.make "{closure@src/parser.rs:281:27: 281:34}" [Arg.at ⟨20, []⟩])], last := End.call ⟨16, []⟩ "std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>" [Arg.at ⟨17, []⟩, Arg.at ⟨19, []⟩] 8 },
  { body := [(⟨22, []⟩, Rhs.ref ⟨2, []⟩), (⟨23, []⟩, Rhs.ref ⟨9, []⟩), (⟨24, []⟩, Rhs.ref ⟨10, []⟩), (⟨21, []⟩, Rhs.make "{closure@src/parser.rs:282:29: 282:31}" [Arg.at ⟨22, []⟩, Arg.at ⟨23, []⟩, Arg.at ⟨24, []⟩])], last := End.call ⟨15, []⟩ "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>" [Arg.at ⟨16, []⟩, Arg.at ⟨21, []⟩] 9 },
  { body := [], last := End.call ⟨14, []⟩ "<Result<usize, FrontendError> as Try>::branch" [Arg.at ⟨15, []⟩] 10 },
  { body := [(⟨25, []⟩, Rhs.disc ⟨14, []⟩)], last := End.switch (Arg.at ⟨25, []⟩) [(0, 12), (1, 13)] (some 11) },
  { body := [], last := End.stop },
  { body := [(⟨27, []⟩, Rhs.use (Arg.at ⟨14, [Step.variant "Continue", Step.field 0]⟩)), (⟨4, []⟩, Rhs.use (Arg.at ⟨27, []⟩))], last := End.call ⟨28, []⟩ "Parser::<'_>::bump" [Arg.at ⟨1, []⟩] 2 },
  { body := [(⟨26, []⟩, Rhs.use (Arg.at ⟨14, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at ⟨26, []⟩] 16 },
  { body := [(⟨30, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨31, []⟩, Rhs.use (Arg.at ⟨4, []⟩))], last := End.call ⟨29, []⟩ "core::bool::<impl bool>::then_some::<usize>" [Arg.at ⟨30, []⟩, Arg.at ⟨31, []⟩] 15 },
  { body := [(⟨0, []⟩, Rhs.make "Ok" [Arg.at ⟨29, []⟩])], last := End.goto 16 },
  { body := [], last := End.ret }]


def addCode : List Code := [{ body := [(⟨5, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 0]⟩)), (⟨4, []⟩, Rhs.use (Arg.at ⟨5, [Step.deref]⟩)), (⟨3, []⟩, Rhs.cast (Cast.integer 64 false) (Arg.at ⟨4, []⟩))], last := End.call ⟨0, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 1 },
  { body := [], last := End.ret }]


def overflowCode : List Code := [{ body := [(⟨10, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 0]⟩)), (⟨4, []⟩, Rhs.use (Arg.at ⟨10, [Step.deref]⟩)), (⟨11, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 1]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨11, [Step.deref]⟩)), (⟨12, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 2]⟩)), (⟨8, []⟩, Rhs.use (Arg.at ⟨12, [Step.deref]⟩))], last := End.call ⟨7, []⟩ "char::methods::<impl char>::len_utf8" [Arg.at ⟨8, []⟩] 1 },
  { body := [(⟨9, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨6, []⟩) (Arg.at ⟨7, []⟩))], last := End.check false (Arg.at ⟨9, [Step.field 1]⟩) 2 },
  { body := [(⟨5, []⟩, Rhs.use (Arg.at ⟨9, [Step.field 0]⟩))], last := End.call ⟨3, []⟩ "Span::new" [Arg.at ⟨4, []⟩, Arg.at ⟨5, []⟩] 3 },
  { body := [], last := End.call ⟨2, []⟩ "FrontendError::syntax::<&str>" [Arg.str "repetition bound overflows the representable range", Arg.at ⟨3, []⟩] 4 },
  { body := [], last := End.call ⟨0, []⟩ "FrontendError::with_hint::<&str>" [Arg.at ⟨2, []⟩, Arg.str "use a smaller bound no greater than the platform usize maximum"] 5 },
  { body := [], last := End.ret }]


/-- The header is pinned as well as the instructions, including bare-local types. -/
def exactCapture (c : Capture) (header : List String) (img : Array String) : Bool :=
  c.check img && (img.extract c.first (c.entry - 1)).toList == header

def numberCheck (img : Array String) : Bool :=
  exactCapture numberCapture numberPrefix img && decide (numberRead = some numberCode)
def addCheck (img : Array String) : Bool :=
  exactCapture addCapture addPrefix img && decide (addRead = some addCode)
def overflowCheck (img : Array String) : Bool :=
  exactCapture overflowCapture overflowPrefix img && decide (overflowRead = some overflowCode)
def errorsCheck (img : Array String) : Bool :=
  FrontendErrors.newCheck img && FrontendErrors.syntaxCheck img &&
    FrontendErrors.hintCheck img && Leaves.Id.spanNew.capture.check img

def check (img : Array String) : Bool :=
  Cursor.check img && numberCheck img && addCheck img && overflowCheck img && errorsCheck img

theorem numberLowered {img} (ok : numberCheck img = true) : numberRead = some numberCode := by
  simp only [numberCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2
theorem addLowered {img} (ok : addCheck img = true) : addRead = some addCode := by
  simp only [addCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2
theorem overflowLowered {img} (ok : overflowCheck img = true) : overflowRead = some overflowCode := by
  simp only [overflowCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

end RegexRel.OneReader.Decimal
