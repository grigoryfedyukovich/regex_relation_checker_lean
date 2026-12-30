import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.EscapeLiteralCode
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def atomEofCapture : Capture := ⟨56668, 56677, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_atom::{closure#0}(_1: {closure@src/parser.rs:295:50: 295:52}) -> FrontendError {", [
  (["_5 = no_retag copy (_1.0: &str);"], "_3 = core::str::<impl str>::len(copy _5) -> [return: bb1, unwind unreachable];"),
  (["_6 = no_retag copy (_1.0: &str);"], "_4 = core::str::<impl str>::len(copy _6) -> [return: bb2, unwind unreachable];"),
  ([], "_2 = Span::new(move _3, move _4) -> [return: bb3, unwind unreachable];"),
  ([], "_0 = FrontendError::syntax::<&str>(const \"expected a regex atom\", move _2) -> [return: bb4, unwind unreachable];"),
  ([], "return;")]⟩
def atomEofHeader : Array String := #[
  "    debug self__input => (*(_1.0: &str));",
  "    let mut _0: parser::FrontendError;",
  "    let mut _2: ast::Span;",
  "    let mut _3: usize;",
  "    let mut _4: usize;",
  "    let mut _5: &str;",
  "    let mut _6: &str;",
  ""]
def atomEofTypes : List (Nat × String) := [(0, "parser::FrontendError"), (1, "{closure@src/parser.rs:295:50: 295:52}"), (2, "ast::Span"), (3, "usize"), (4, "usize"), (5, "&str"), (6, "&str")]
def atomEofBody : Body := ⟨atomEofCapture, atomEofHeader, atomEofTypes⟩
def atomEofRead := atomEofBody.lower

def escapeCapture : Capture := ⟨56705, 56797, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_escape(_1: &mut Parser<'_>, _2: bool) -> Result<Expr, FrontendError> {", [
  (["_7 = &((*_1).1: std::vec::Vec<(usize, char)>);"], "_6 = <Vec<(usize, char)> as Deref>::deref(move _7) -> [return: bb1, unwind unreachable];"),
  (["_9 = copy ((*_1).2: usize);"], "_8 = core::num::<impl usize>::saturating_sub(move _9, const 1_usize) -> [return: bb2, unwind unreachable];"),
  ([], "_5 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _6, move _8) -> [return: bb3, unwind unreachable];"),
  ([], "_4 = std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>(move _5, const ZeroSized: {closure@src/parser.rs:359:18: 359:31}) -> [return: bb4, unwind unreachable];"),
  ([], "_3 = std::option::Option::<usize>::unwrap_or(move _4, const 0_usize) -> [return: bb5, unwind unreachable];"),
  ([], "_15 = Parser::<'_>::bump(copy _1) -> [return: bb9, unwind unreachable];"),
  ([], "_11 = Span::new(copy _3, move _12) -> [return: bb7, unwind unreachable];"),
  ([], "_10 = FrontendError::syntax::<&str>(const \"trailing backslash\", move _11) -> [return: bb8, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _10);"], "goto -> bb63;"),
  (["_16 = discriminant(_15);"], "switchInt(move _16) -> [1: bb10, 0: bb11, otherwise: bb64];"),
  (["_13 = copy (((_15 as Some).0: (usize, char)).0: usize);", "_14 = copy (((_15 as Some).0: (usize, char)).1: char);"], "_19 = char::methods::<impl char>::len_utf8(copy _14) -> [return: bb12, unwind unreachable];"),
  (["_60 = no_retag copy ((*_1).0: &str);"], "_12 = core::str::<impl str>::len(copy _60) -> [return: bb6, unwind unreachable];"),
  (["_20 = AddWithOverflow(copy _13, copy _19);"], "assert(!move (_20.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, move _19) -> [success: bb13, unwind unreachable];"),
  (["_18 = move (_20.0: usize);"], "_17 = Span::new(copy _3, move _18) -> [return: bb14, unwind unreachable];"),
  ([], "switchInt(copy _14) -> [100: bb21, 68: bb20, 119: bb19, 87: bb18, 115: bb17, 83: bb16, otherwise: bb15];"),
  (["_21 = std::option::Option::<CharSet>::None;"], "goto -> bb31;"),
  ([], "_35 = CharSet::ascii_space() -> [return: bb29, unwind unreachable];"),
  ([], "_32 = CharSet::ascii_space() -> [return: bb28, unwind unreachable];"),
  ([], "_30 = CharSet::ascii_word() -> [return: bb26, unwind unreachable];"),
  ([], "_27 = CharSet::ascii_word() -> [return: bb25, unwind unreachable];"),
  ([], "_25 = CharSet::ascii_digits() -> [return: bb23, unwind unreachable];"),
  ([], "_22 = CharSet::ascii_digits() -> [return: bb22, unwind unreachable];"),
  (["_21 = std::option::Option::<CharSet>::Some(move _22);"], "goto -> bb31;"),
  (["_24 = &_25;", "_61 = no_retag copy ((*_1).3: &config::Config);", "_26 = copy ((*_61).0: config::Alphabet);"], "_23 = CharSet::complement(move _24, move _26) -> [return: bb24, unwind unreachable];"),
  (["_21 = std::option::Option::<CharSet>::Some(move _23);"], "drop(_25) -> [return: bb31, unwind unreachable];"),
  (["_21 = std::option::Option::<CharSet>::Some(move _27);"], "goto -> bb31;"),
  (["_29 = &_30;", "_62 = no_retag copy ((*_1).3: &config::Config);", "_31 = copy ((*_62).0: config::Alphabet);"], "_28 = CharSet::complement(move _29, move _31) -> [return: bb27, unwind unreachable];"),
  (["_21 = std::option::Option::<CharSet>::Some(move _28);"], "drop(_30) -> [return: bb31, unwind unreachable];"),
  (["_21 = std::option::Option::<CharSet>::Some(move _32);"], "goto -> bb31;"),
  (["_34 = &_35;", "_63 = no_retag copy ((*_1).3: &config::Config);", "_36 = copy ((*_63).0: config::Alphabet);"], "_33 = CharSet::complement(move _34, move _36) -> [return: bb30, unwind unreachable];"),
  (["_21 = std::option::Option::<CharSet>::Some(move _33);"], "drop(_35) -> [return: bb31, unwind unreachable];"),
  (["_37 = discriminant(_21);"], "switchInt(move _37) -> [1: bb32, 0: bb34, otherwise: bb64];"),
  (["_38 = move ((_21 as Some).0: charset::CharSet);", "_40 = ExprKind::CharSet(copy _38);"], "_39 = Expr::new(move _40, copy _17) -> [return: bb33, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Ok(move _39);"], "goto -> bb63;"),
  ([], "switchInt(copy _14) -> [110: bb48, 114: bb47, 116: bb46, 48: bb45, 98: bb44, 65: bb43, 122: bb42, 90: bb41, 71: bb40, 92: bb39, 46: bb39, 43: bb39, 42: bb39, 63: bb39, 40: bb39, 41: bb39, 91: bb39, 93: bb39, 123: bb39, 125: bb39, 124: bb39, 94: bb39, 36: bb39, 45: bb39, 47: bb39, otherwise: bb36];"),
  (["_53 = &_14;", "_52 = (move _53,);", "_64 = no_retag copy (_52.0: &char);"], "_55 = core::fmt::rt::Argument::<'_>::new_display::<char>(copy _64) -> [return: bb56, unwind unreachable];"),
  (["_42 = Le(const '1', copy _14);"], "switchInt(move _42) -> [0: bb35, otherwise: bb38];"),
  ([], "_44 = FrontendError::unsupported::<&str>(const \"backreferences are not regular and are not supported\", copy _17) -> [return: bb49, unwind unreachable];"),
  (["_43 = Le(copy _14, const '9');"], "switchInt(move _43) -> [0: bb35, otherwise: bb37];"),
  (["_41 = copy _14;"], "goto -> bb62;"),
  ([], "switchInt(copy _2) -> [0: bb54, otherwise: bb35];"),
  ([], "switchInt(copy _2) -> [0: bb54, otherwise: bb35];"),
  ([], "switchInt(copy _2) -> [0: bb54, otherwise: bb35];"),
  ([], "switchInt(copy _2) -> [0: bb54, otherwise: bb35];"),
  ([], "switchInt(copy _2) -> [0: bb51, otherwise: bb50];"),
  (["_41 = const '\\0';"], "goto -> bb62;"),
  (["_41 = const '\\t';"], "goto -> bb62;"),
  (["_41 = const '\\r';"], "goto -> bb62;"),
  (["_41 = const '\\n';"], "goto -> bb62;"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _44);"], "goto -> bb63;"),
  (["_41 = const '\\u{8}';"], "goto -> bb62;"),
  ([], "switchInt(copy _2) -> [0: bb52, otherwise: bb35];"),
  ([], "_45 = FrontendError::unsupported::<&str>(const \"word-boundary assertions are not supported\", copy _17) -> [return: bb53, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _45);"], "goto -> bb63;"),
  ([], "_46 = FrontendError::unsupported::<&str>(const \"this zero-width assertion is not supported\", copy _17) -> [return: bb55, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _46);"], "goto -> bb63;"),
  (["_54 = [move _55];", "_56 = const b\"\\x08escape \\\\\\xc0\\x11 is not supported\\x00\";", "_57 = &_54;"], "_51 = Arguments::<'_>::new::<29, 1>(move _56, copy _57) -> [return: bb57, unwind unreachable];"),
  ([], "_50 = format(move _51) -> [return: bb58, unwind unreachable];"),
  ([], "_49 = must_use::<std::string::String>(move _50) -> [return: bb59, unwind unreachable];"),
  ([], "_48 = FrontendError::unsupported::<std::string::String>(move _49, copy _17) -> [return: bb60, unwind unreachable];"),
  ([], "_47 = FrontendError::with_hint::<&str>(move _48, const \"use a literal character, an escaped metacharacter, or a documented shorthand class\") -> [return: bb61, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _47);"], "goto -> bb63;"),
  (["_58 = &(*_1);", "_59 = copy _41;"], "_0 = Parser::<'_>::literal_expr(move _58, move _59, copy _17) -> [return: bb63, unwind unreachable];"),
  ([], "return;"),
  ([], "unreachable;")]⟩
def escapeHeader : Array String := #[
  "    debug self => _1;",
  "    debug in_class => _2;",
  "    let mut _0: std::result::Result<ast::Expr, parser::FrontendError>;",
  "    let _3: usize;",
  "    let mut _4: std::option::Option<usize>;",
  "    let mut _5: std::option::Option<&(usize, char)>;",
  "    let _6: &[(usize, char)];",
  "    let mut _7: &std::vec::Vec<(usize, char)>;",
  "    let mut _8: usize;",
  "    let mut _9: usize;",
  "    let mut _10: parser::FrontendError;",
  "    let mut _11: ast::Span;",
  "    let mut _12: usize;",
  "    let mut _15: std::option::Option<(usize, char)>;",
  "    let mut _16: isize;",
  "    let mut _18: usize;",
  "    let mut _19: usize;",
  "    let mut _20: (usize, bool);",
  "    let mut _22: charset::CharSet;",
  "    let mut _23: charset::CharSet;",
  "    let mut _24: &charset::CharSet;",
  "    let _25: charset::CharSet;",
  "    let mut _26: config::Alphabet;",
  "    let mut _27: charset::CharSet;",
  "    let mut _28: charset::CharSet;",
  "    let mut _29: &charset::CharSet;",
  "    let _30: charset::CharSet;",
  "    let mut _31: config::Alphabet;",
  "    let mut _32: charset::CharSet;",
  "    let mut _33: charset::CharSet;",
  "    let mut _34: &charset::CharSet;",
  "    let _35: charset::CharSet;",
  "    let mut _36: config::Alphabet;",
  "    let mut _37: isize;",
  "    let mut _39: ast::Expr;",
  "    let mut _40: ast::ExprKind;",
  "    let mut _42: bool;",
  "    let mut _43: bool;",
  "    let mut _44: parser::FrontendError;",
  "    let mut _45: parser::FrontendError;",
  "    let mut _46: parser::FrontendError;",
  "    let mut _47: parser::FrontendError;",
  "    let mut _48: parser::FrontendError;",
  "    let mut _49: std::string::String;",
  "    let mut _50: std::string::String;",
  "    let mut _51: std::fmt::Arguments<'_>;",
  "    let mut _53: &char;",
  "    let mut _55: core::fmt::rt::Argument<'_>;",
  "    let mut _56: &[u8; 29];",
  "    let _57: &[core::fmt::rt::Argument<'_>; 1];",
  "    let mut _58: &parser::Parser<'_>;",
  "    let mut _59: char;",
  "    let mut _60: &str;",
  "    let mut _61: &config::Config;",
  "    let mut _62: &config::Config;",
  "    let mut _63: &config::Config;",
  "    let mut _64: &char;",
  "    scope 1 {",
  "        debug slash_start => _3;",
  "        let _13: usize;",
  "        let _14: char;",
  "        scope 2 {",
  "            debug start => _13;",
  "            debug escaped => _14;",
  "            let _17: ast::Span;",
  "            scope 3 {",
  "                debug span => _17;",
  "                let _21: std::option::Option<charset::CharSet>;",
  "                scope 4 {",
  "                    debug charset => _21;",
  "                    let _41: char;",
  "                    let _52: (&char,);",
  "                    scope 5 {",
  "                        debug set => _38;",
  "                        let _38: charset::CharSet;",
  "                    }",
  "                    scope 6 {",
  "                        debug literal => _41;",
  "                    }",
  "                    scope 7 {",
  "                        debug args => _52;",
  "                        let _54: [core::fmt::rt::Argument<'_>; 1];",
  "                        scope 8 {",
  "                            debug args => _54;",
  "                        }",
  "                    }",
  "                }",
  "            }",
  "        }",
  "    }",
  ""]
def escapeTypes : List (Nat × String) := [(0, "std::result::Result<ast::Expr, parser::FrontendError>"), (1, "&mut Parser<'_>"), (2, "bool"), (3, "usize"), (4, "std::option::Option<usize>"), (5, "std::option::Option<&(usize, char)>"), (6, "&[(usize, char)]"), (7, "&std::vec::Vec<(usize, char)>"), (8, "usize"), (9, "usize"), (10, "parser::FrontendError"), (11, "ast::Span"), (12, "usize"), (13, "usize"), (14, "char"), (15, "std::option::Option<(usize, char)>"), (16, "isize"), (17, "ast::Span"), (18, "usize"), (19, "usize"), (20, "(usize, bool)"), (21, "std::option::Option<charset::CharSet>"), (22, "charset::CharSet"), (23, "charset::CharSet"), (24, "&charset::CharSet"), (25, "charset::CharSet"), (26, "config::Alphabet"), (27, "charset::CharSet"), (28, "charset::CharSet"), (29, "&charset::CharSet"), (30, "charset::CharSet"), (31, "config::Alphabet"), (32, "charset::CharSet"), (33, "charset::CharSet"), (34, "&charset::CharSet"), (35, "charset::CharSet"), (36, "config::Alphabet"), (37, "isize"), (38, "charset::CharSet"), (39, "ast::Expr"), (40, "ast::ExprKind"), (41, "char"), (42, "bool"), (43, "bool"), (44, "parser::FrontendError"), (45, "parser::FrontendError"), (46, "parser::FrontendError"), (47, "parser::FrontendError"), (48, "parser::FrontendError"), (49, "std::string::String"), (50, "std::string::String"), (51, "std::fmt::Arguments<'_>"), (52, "(&char,)"), (53, "&char"), (54, "[core::fmt::rt::Argument<'_>; 1]"), (55, "core::fmt::rt::Argument<'_>"), (56, "&[u8; 29]"), (57, "&[core::fmt::rt::Argument<'_>; 1]"), (58, "&parser::Parser<'_>"), (59, "char"), (60, "&str"), (61, "&config::Config"), (62, "&config::Config"), (63, "&config::Config"), (64, "&char")]
def escapeBody : Body := ⟨escapeCapture, escapeHeader, escapeTypes⟩
def escapeRead := escapeBody.lower

def literalCapture : Capture := ⟨57159, 57191, "fn parser::<impl at src/parser.rs:84:1: 84:20>::literal_expr(_1: &Parser<'_>, _2: char, _3: Span) -> Result<Expr, FrontendError> {", [
  (["_22 = no_retag copy ((*_1).3: &config::Config);", "_5 = &((*_22).0: config::Alphabet);", "_6 = const parser::Parser::<'_>::literal_expr::promoted[0];"], "_4 = <Alphabet as PartialEq>::eq(move _5, move _6) -> [return: bb1, unwind unreachable];"),
  ([], "switchInt(move _4) -> [0: bb10, otherwise: bb2];"),
  (["_8 = copy _2 as u32 (IntToInt);", "_7 = Gt(move _8, const 127_u32);"], "switchInt(move _7) -> [0: bb10, otherwise: bb3];"),
  (["_15 = &_2;", "_14 = (move _15,);", "_23 = no_retag copy (_14.0: &char);"], "_17 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _23) -> [return: bb4, unwind unreachable];"),
  (["_16 = [move _17];", "_18 = const b\"\\x12non-ASCII literal \\xc0) is outside the configured ASCII alphabet\\x00\";", "_19 = &_16;"], "_13 = Arguments::<'_>::new::<63, 1>(move _18, copy _19) -> [return: bb5, unwind unreachable];"),
  ([], "_12 = format(move _13) -> [return: bb6, unwind unreachable];"),
  ([], "_11 = must_use::<std::string::String>(move _12) -> [return: bb7, unwind unreachable];"),
  ([], "_10 = FrontendError::unsupported::<std::string::String>(move _11, copy _3) -> [return: bb8, unwind unreachable];"),
  ([], "_9 = FrontendError::with_hint::<&str>(move _10, const \"use --alphabet unicode to analyze this literal\") -> [return: bb9, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _9);"], "goto -> bb12;"),
  (["_21 = ExprKind::Literal(copy _2);"], "_20 = Expr::new(move _21, copy _3) -> [return: bb11, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Ok(move _20);"], "goto -> bb12;"),
  ([], "return;")]⟩
def literalHeader : Array String := #[
  "    debug self => _1;",
  "    debug ch => _2;",
  "    debug span => _3;",
  "    let mut _0: std::result::Result<ast::Expr, parser::FrontendError>;",
  "    let mut _4: bool;",
  "    let mut _5: &config::Alphabet;",
  "    let mut _6: &config::Alphabet;",
  "    let mut _7: bool;",
  "    let mut _8: u32;",
  "    let mut _9: parser::FrontendError;",
  "    let mut _10: parser::FrontendError;",
  "    let mut _11: std::string::String;",
  "    let mut _12: std::string::String;",
  "    let mut _13: std::fmt::Arguments<'_>;",
  "    let _14: (&char,);",
  "    let mut _15: &char;",
  "    let mut _17: core::fmt::rt::Argument<'_>;",
  "    let mut _18: &[u8; 63];",
  "    let _19: &[core::fmt::rt::Argument<'_>; 1];",
  "    let mut _20: ast::Expr;",
  "    let mut _21: ast::ExprKind;",
  "    let mut _22: &config::Config;",
  "    let mut _23: &char;",
  "    scope 1 {",
  "        debug args => _14;",
  "        let _16: [core::fmt::rt::Argument<'_>; 1];",
  "        scope 2 {",
  "            debug args => _16;",
  "        }",
  "    }",
  ""]
def literalTypes : List (Nat × String) := [(0, "std::result::Result<ast::Expr, parser::FrontendError>"), (1, "&Parser<'_>"), (2, "char"), (3, "Span"), (4, "bool"), (5, "&config::Alphabet"), (6, "&config::Alphabet"), (7, "bool"), (8, "u32"), (9, "parser::FrontendError"), (10, "parser::FrontendError"), (11, "std::string::String"), (12, "std::string::String"), (13, "std::fmt::Arguments<'_>"), (14, "(&char,)"), (15, "&char"), (16, "[core::fmt::rt::Argument<'_>; 1]"), (17, "core::fmt::rt::Argument<'_>"), (18, "&[u8; 63]"), (19, "&[core::fmt::rt::Argument<'_>; 1]"), (20, "ast::Expr"), (21, "ast::ExprKind"), (22, "&config::Config"), (23, "&char")]
def literalBody : Body := ⟨literalCapture, literalHeader, literalTypes⟩
def literalRead := literalBody.lower

def promotedAsciiCapture : Capture := ⟨57271, 57275, "const parser::<impl at src/parser.rs:84:1: 84:20>::literal_expr::promoted[0]: &Alphabet = {", [
  (["_1 = Alphabet::Ascii;", "_0 = &_1;"], "return;")]⟩
def promotedAsciiHeader : Array String := #[
  "    let mut _0: &config::Alphabet;",
  "    let mut _1: config::Alphabet;",
  ""]
def promotedAsciiTypes : List (Nat × String) := [(0, "&config::Alphabet"), (1, "config::Alphabet")]
def promotedAsciiBody : Body := ⟨promotedAsciiCapture, promotedAsciiHeader, promotedAsciiTypes⟩
def promotedAsciiRead := promotedAsciiBody.lower

def classEofCapture : Capture := ⟨58128, 58138, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class_atom::{closure#0}(_1: {closure@src/parser.rs:504:50: 504:52}) -> FrontendError {", [
  (["_5 = no_retag copy (_1.0: &usize);", "_3 = copy (*_5);", "_6 = no_retag copy (_1.1: &str);"], "_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"),
  ([], "_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"),
  ([], "_0 = FrontendError::syntax::<&str>(const \"unterminated character class\", move _2) -> [return: bb3, unwind unreachable];"),
  ([], "return;")]⟩
def classEofHeader : Array String := #[
  "    debug class_start => (*(_1.0: &usize));",
  "    debug self__input => (*(_1.1: &str));",
  "    let mut _0: parser::FrontendError;",
  "    let mut _2: ast::Span;",
  "    let mut _3: usize;",
  "    let mut _4: usize;",
  "    let mut _5: &usize;",
  "    let mut _6: &str;",
  ""]
def classEofTypes : List (Nat × String) := [(0, "parser::FrontendError"), (1, "{closure@src/parser.rs:504:50: 504:52}"), (2, "ast::Span"), (3, "usize"), (4, "usize"), (5, "&usize"), (6, "&str")]
def classEofBody : Body := ⟨classEofCapture, classEofHeader, classEofTypes⟩
def classEofRead := classEofBody.lower

def classLiteralCapture : Capture := ⟨58163, 58170, "fn parser::<impl at src/parser.rs:537:1: 537:15>::literal(_1: char, _2: Span) -> ClassAtom {", [
  ([], "_3 = CharSet::singleton(copy _1) -> [return: bb1, unwind unreachable];"),
  (["_4 = std::option::Option::<char>::Some(copy _1);", "_0 = ClassAtom { set: move _3, literal: move _4, span: copy _2 };"], "return;")]⟩
def classLiteralHeader : Array String := #[
  "    debug ch => _1;",
  "    debug span => _2;",
  "    let mut _0: parser::ClassAtom;",
  "    let mut _3: charset::CharSet;",
  "    let mut _4: std::option::Option<char>;",
  ""]
def classLiteralTypes : List (Nat × String) := [(0, "parser::ClassAtom"), (1, "char"), (2, "Span"), (3, "charset::CharSet"), (4, "std::option::Option<char>")]
def classLiteralBody : Body := ⟨classLiteralCapture, classLiteralHeader, classLiteralTypes⟩
def classLiteralRead := classLiteralBody.lower

def intervalNewCapture : Capture := ⟨29140, 29147, "fn charset::<impl at src/charset.rs:10:1: 10:14>::new(_1: u32, _2: u32) -> Interval {", [
  (["_3 = Le(copy _1, copy _2);"], "switchInt(move _3) -> [0: bb1, otherwise: bb2];"),
  ([], "_4 = panic(const \"assertion failed: start <= end\") -> unwind unreachable;"),
  (["_0 = Interval { start: copy _1, end: copy _2 };"], "return;")]⟩
def intervalNewHeader : Array String := #[
  "    debug start => _1;",
  "    debug end => _2;",
  "    let mut _0: charset::Interval;",
  "    let mut _3: bool;",
  "    let mut _4: !;",
  ""]
def intervalNewTypes : List (Nat × String) := [(0, "charset::Interval"), (1, "u32"), (2, "u32"), (3, "bool"), (4, "!")]
def intervalNewBody : Body := ⟨intervalNewCapture, intervalNewHeader, intervalNewTypes⟩
def intervalNewRead := intervalNewBody.lower

def singletonCapture : Capture := ⟨29421, 29444, "fn charset::<impl at src/charset.rs:26:1: 26:13>::singleton(_1: char) -> CharSet {", [
  (["_2 = copy _1 as u32 (IntToInt);"], "_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"),
  ([], "_5 = Interval::new(copy _2, copy _2) -> [return: bb2, unwind unreachable];"),
  (["_6 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);", "_7 = copy _6 as *const () (PtrToPtr);", "_8 = copy _7 as usize (Transmute);", "_9 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_10 = BitAnd(copy _8, copy _9);", "_11 = Eq(copy _10, const 0_usize);"], "assert(copy _11, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _8) -> [success: bb4, unwind unreachable];"),
  (["_0 = CharSet { intervals: move _3 };"], "return;"),
  (["_12 = copy _6 as *const () (PtrToPtr);", "_13 = copy _12 as usize (Transmute);", "_14 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_15 = Eq(copy _13, const 0_usize);", "_16 = BitAnd(copy _15, copy _14);", "_17 = Not(copy _16);"], "assert(copy _17, \"null pointer dereference occurred\") -> [success: bb5, unwind unreachable];"),
  (["(((*_6).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];"], "_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];")]⟩
def singletonHeader : Array String := #[
  "    debug ch => _1;",
  "    let mut _0: charset::CharSet;",
  "    let _2: u32;",
  "    let mut _3: std::vec::Vec<charset::Interval>;",
  "    let mut _4: std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 1]>>;",
  "    let mut _5: charset::Interval;",
  "    let mut _6: *const std::mem::MaybeUninit<[charset::Interval; 1]>;",
  "    scope 1 {",
  "        debug value => _2;",
  "        let mut _7: *const ();",
  "        let mut _8: usize;",
  "        let mut _9: usize;",
  "        let mut _10: usize;",
  "        let mut _11: bool;",
  "        let mut _12: *const ();",
  "        let mut _13: usize;",
  "        let mut _14: bool;",
  "        let mut _15: bool;",
  "        let mut _16: bool;",
  "        let mut _17: bool;",
  "    }",
  ""]
def singletonTypes : List (Nat × String) := [(0, "charset::CharSet"), (1, "char"), (2, "u32"), (3, "std::vec::Vec<charset::Interval>"), (4, "std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 1]>>"), (5, "charset::Interval"), (6, "*const std::mem::MaybeUninit<[charset::Interval; 1]>"), (7, "*const ()"), (8, "usize"), (9, "usize"), (10, "usize"), (11, "bool"), (12, "*const ()"), (13, "usize"), (14, "bool"), (15, "bool"), (16, "bool"), (17, "bool")]
def singletonBody : Body := ⟨singletonCapture, singletonHeader, singletonTypes⟩
def singletonRead := singletonBody.lower

def fromIntervalCapture : Capture := ⟨29484, 29506, "fn charset::<impl at src/charset.rs:26:1: 26:13>::from_interval(_1: char, _2: char) -> CharSet {", [
  ([], "_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"),
  (["_6 = copy _1 as u32 (IntToInt);", "_7 = copy _2 as u32 (IntToInt);"], "_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];"),
  (["_8 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);", "_9 = copy _8 as *const () (PtrToPtr);", "_10 = copy _9 as usize (Transmute);", "_11 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_12 = BitAnd(copy _10, copy _11);", "_13 = Eq(copy _12, const 0_usize);"], "assert(copy _13, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _10) -> [success: bb5, unwind unreachable];"),
  ([], "_0 = CharSet::from_u32_intervals(move _3) -> [return: bb4, unwind unreachable];"),
  ([], "return;"),
  (["_14 = copy _8 as *const () (PtrToPtr);", "_15 = copy _14 as usize (Transmute);", "_16 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_17 = Eq(copy _15, const 0_usize);", "_18 = BitAnd(copy _17, copy _16);", "_19 = Not(copy _18);"], "assert(copy _19, \"null pointer dereference occurred\") -> [success: bb6, unwind unreachable];"),
  (["(((*_8).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];"], "_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];")]⟩
def fromIntervalHeader : Array String := #[
  "    debug start => _1;",
  "    debug end => _2;",
  "    let mut _0: charset::CharSet;",
  "    let mut _3: std::vec::Vec<charset::Interval>;",
  "    let mut _4: std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 1]>>;",
  "    let mut _5: charset::Interval;",
  "    let mut _6: u32;",
  "    let mut _7: u32;",
  "    let mut _8: *const std::mem::MaybeUninit<[charset::Interval; 1]>;",
  "    let mut _9: *const ();",
  "    let mut _10: usize;",
  "    let mut _11: usize;",
  "    let mut _12: usize;",
  "    let mut _13: bool;",
  "    let mut _14: *const ();",
  "    let mut _15: usize;",
  "    let mut _16: bool;",
  "    let mut _17: bool;",
  "    let mut _18: bool;",
  "    let mut _19: bool;",
  ""]
def fromIntervalTypes : List (Nat × String) := [(0, "charset::CharSet"), (1, "char"), (2, "char"), (3, "std::vec::Vec<charset::Interval>"), (4, "std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 1]>>"), (5, "charset::Interval"), (6, "u32"), (7, "u32"), (8, "*const std::mem::MaybeUninit<[charset::Interval; 1]>"), (9, "*const ()"), (10, "usize"), (11, "usize"), (12, "usize"), (13, "bool"), (14, "*const ()"), (15, "usize"), (16, "bool"), (17, "bool"), (18, "bool"), (19, "bool")]
def fromIntervalBody : Body := ⟨fromIntervalCapture, fromIntervalHeader, fromIntervalTypes⟩
def fromIntervalRead := fromIntervalBody.lower

def asciiDigitsCapture : Capture := ⟨29704, 29707, "fn charset::<impl at src/charset.rs:26:1: 26:13>::ascii_digits() -> CharSet {", [
  ([], "_0 = CharSet::from_interval(const '0', const '9') -> [return: bb1, unwind unreachable];"),
  ([], "return;")]⟩
def asciiDigitsHeader : Array String := #[
  "    let mut _0: charset::CharSet;",
  ""]
def asciiDigitsTypes : List (Nat × String) := [(0, "charset::CharSet")]
def asciiDigitsBody : Body := ⟨asciiDigitsCapture, asciiDigitsHeader, asciiDigitsTypes⟩
def asciiDigitsRead := asciiDigitsBody.lower

def asciiWordCapture : Capture := ⟨29716, 29745, "fn charset::<impl at src/charset.rs:26:1: 26:13>::ascii_word() -> CharSet {", [
  ([], "_2 = Box::<[Interval; 4]>::new_uninit() -> [return: bb1, unwind unreachable];"),
  (["_4 = const '0' as u32 (IntToInt);", "_5 = const '9' as u32 (IntToInt);"], "_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"),
  (["_7 = const 'A' as u32 (IntToInt);", "_8 = const 'Z' as u32 (IntToInt);"], "_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"),
  (["_10 = const '_' as u32 (IntToInt);", "_11 = const '_' as u32 (IntToInt);"], "_9 = Interval::new(move _10, move _11) -> [return: bb4, unwind unreachable];"),
  (["_13 = const 'a' as u32 (IntToInt);", "_14 = const 'z' as u32 (IntToInt);"], "_12 = Interval::new(move _13, move _14) -> [return: bb5, unwind unreachable];"),
  (["_15 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 4]>>) as *const std::mem::MaybeUninit<[charset::Interval; 4]> (BoxDerefTransmute);", "_16 = copy _15 as *const () (PtrToPtr);", "_17 = copy _16 as usize (Transmute);", "_18 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_19 = BitAnd(copy _17, copy _18);", "_20 = Eq(copy _19, const 0_usize);"], "assert(copy _20, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, copy _17) -> [success: bb8, unwind unreachable];"),
  ([], "_0 = CharSet::from_u32_intervals(move _1) -> [return: bb7, unwind unreachable];"),
  ([], "return;"),
  (["_21 = copy _15 as *const () (PtrToPtr);", "_22 = copy _21 as usize (Transmute);", "_23 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_24 = Eq(copy _22, const 0_usize);", "_25 = BitAnd(copy _24, copy _23);", "_26 = Not(copy _25);"], "assert(copy _26, \"null pointer dereference occurred\") -> [success: bb9, unwind unreachable];"),
  (["(((*_15).1: std::mem::ManuallyDrop<[charset::Interval; 4]>).0: [charset::Interval; 4]) = [move _3, move _6, move _9, move _12];"], "_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 4>(copy _2) -> [return: bb6, unwind unreachable];")]⟩
def asciiWordHeader : Array String := #[
  "    let mut _0: charset::CharSet;",
  "    let mut _1: std::vec::Vec<charset::Interval>;",
  "    let mut _2: std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 4]>>;",
  "    let mut _3: charset::Interval;",
  "    let mut _4: u32;",
  "    let mut _5: u32;",
  "    let mut _6: charset::Interval;",
  "    let mut _7: u32;",
  "    let mut _8: u32;",
  "    let mut _9: charset::Interval;",
  "    let mut _10: u32;",
  "    let mut _11: u32;",
  "    let mut _12: charset::Interval;",
  "    let mut _13: u32;",
  "    let mut _14: u32;",
  "    let mut _15: *const std::mem::MaybeUninit<[charset::Interval; 4]>;",
  "    let mut _16: *const ();",
  "    let mut _17: usize;",
  "    let mut _18: usize;",
  "    let mut _19: usize;",
  "    let mut _20: bool;",
  "    let mut _21: *const ();",
  "    let mut _22: usize;",
  "    let mut _23: bool;",
  "    let mut _24: bool;",
  "    let mut _25: bool;",
  "    let mut _26: bool;",
  ""]
def asciiWordTypes : List (Nat × String) := [(0, "charset::CharSet"), (1, "std::vec::Vec<charset::Interval>"), (2, "std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 4]>>"), (3, "charset::Interval"), (4, "u32"), (5, "u32"), (6, "charset::Interval"), (7, "u32"), (8, "u32"), (9, "charset::Interval"), (10, "u32"), (11, "u32"), (12, "charset::Interval"), (13, "u32"), (14, "u32"), (15, "*const std::mem::MaybeUninit<[charset::Interval; 4]>"), (16, "*const ()"), (17, "usize"), (18, "usize"), (19, "usize"), (20, "bool"), (21, "*const ()"), (22, "usize"), (23, "bool"), (24, "bool"), (25, "bool"), (26, "bool")]
def asciiWordBody : Body := ⟨asciiWordCapture, asciiWordHeader, asciiWordTypes⟩
def asciiWordRead := asciiWordBody.lower

def asciiSpaceCapture : Capture := ⟨29807, 29830, "fn charset::<impl at src/charset.rs:26:1: 26:13>::ascii_space() -> CharSet {", [
  ([], "_2 = Box::<[Interval; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"),
  (["_4 = const '\\t' as u32 (IntToInt);", "_5 = const '\\r' as u32 (IntToInt);"], "_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"),
  (["_7 = const ' ' as u32 (IntToInt);", "_8 = const ' ' as u32 (IntToInt);"], "_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"),
  (["_9 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 2]>>) as *const std::mem::MaybeUninit<[charset::Interval; 2]> (BoxDerefTransmute);", "_10 = copy _9 as *const () (PtrToPtr);", "_11 = copy _10 as usize (Transmute);", "_12 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_13 = BitAnd(copy _11, copy _12);", "_14 = Eq(copy _13, const 0_usize);"], "assert(copy _14, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _11) -> [success: bb6, unwind unreachable];"),
  ([], "_0 = CharSet::from_u32_intervals(move _1) -> [return: bb5, unwind unreachable];"),
  ([], "return;"),
  (["_15 = copy _9 as *const () (PtrToPtr);", "_16 = copy _15 as usize (Transmute);", "_17 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_18 = Eq(copy _16, const 0_usize);", "_19 = BitAnd(copy _18, copy _17);", "_20 = Not(copy _19);"], "assert(copy _20, \"null pointer dereference occurred\") -> [success: bb7, unwind unreachable];"),
  (["(((*_9).1: std::mem::ManuallyDrop<[charset::Interval; 2]>).0: [charset::Interval; 2]) = [move _3, move _6];"], "_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 2>(copy _2) -> [return: bb4, unwind unreachable];")]⟩
def asciiSpaceHeader : Array String := #[
  "    let mut _0: charset::CharSet;",
  "    let mut _1: std::vec::Vec<charset::Interval>;",
  "    let mut _2: std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 2]>>;",
  "    let mut _3: charset::Interval;",
  "    let mut _4: u32;",
  "    let mut _5: u32;",
  "    let mut _6: charset::Interval;",
  "    let mut _7: u32;",
  "    let mut _8: u32;",
  "    let mut _9: *const std::mem::MaybeUninit<[charset::Interval; 2]>;",
  "    let mut _10: *const ();",
  "    let mut _11: usize;",
  "    let mut _12: usize;",
  "    let mut _13: usize;",
  "    let mut _14: bool;",
  "    let mut _15: *const ();",
  "    let mut _16: usize;",
  "    let mut _17: bool;",
  "    let mut _18: bool;",
  "    let mut _19: bool;",
  "    let mut _20: bool;",
  ""]
def asciiSpaceTypes : List (Nat × String) := [(0, "charset::CharSet"), (1, "std::vec::Vec<charset::Interval>"), (2, "std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 2]>>"), (3, "charset::Interval"), (4, "u32"), (5, "u32"), (6, "charset::Interval"), (7, "u32"), (8, "u32"), (9, "*const std::mem::MaybeUninit<[charset::Interval; 2]>"), (10, "*const ()"), (11, "usize"), (12, "usize"), (13, "usize"), (14, "bool"), (15, "*const ()"), (16, "usize"), (17, "bool"), (18, "bool"), (19, "bool"), (20, "bool")]
def asciiSpaceBody : Body := ⟨asciiSpaceCapture, asciiSpaceHeader, asciiSpaceTypes⟩
def asciiSpaceRead := asciiSpaceBody.lower

end RegexRel.OneReader.EscapeLiteralCode
