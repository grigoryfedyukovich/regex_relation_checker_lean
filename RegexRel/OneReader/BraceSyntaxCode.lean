import RegexRel.OneReader.BraceClosures
import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.Brace
open LinkedBodies (Capture)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def braceCapture : Capture := ⟨55151, 55368, "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier(_1: &mut Parser<'_>) -> Result<(usize, std::option::Option<usize>, usize), FrontendError> {", [
  ([], "_4 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"),
  (["_5 = const \"opening brace\";"], "_3 = std::option::Option::<(usize, char)>::expect(move _4, move _5) -> [return: bb2, unwind unreachable];"),
  (["_2 = copy (_3.0: usize);"], "_10 = Parser::<'_>::parse_number(copy _1) -> [return: bb3, unwind unreachable];"),
  ([], "_9 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _10) -> [return: bb4, unwind unreachable];"),
  (["_11 = discriminant(_9);"], "switchInt(move _11) -> [0: bb6, 1: bb7, otherwise: bb5];"),
  ([], "unreachable;"),
  (["_13 = copy ((_9 as Continue).0: std::option::Option<usize>);", "_15 = &_2;", "_16 = &(*_1);", "_14 = {closure@src/parser.rs:200:51: 200:53} { start: move _15, self: move _16 };"], "_8 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>(copy _13, move _14) -> [return: bb8, unwind unreachable];"),
  (["_12 = move ((_9 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb77, unwind unreachable];"),
  ([], "_7 = <Result<usize, FrontendError> as Try>::branch(move _8) -> [return: bb9, unwind unreachable];"),
  (["_17 = discriminant(_7);"], "switchInt(move _17) -> [0: bb10, 1: bb11, otherwise: bb5];"),
  (["_19 = copy ((_7 as Continue).0: usize);", "_6 = copy _19;", "_22 = &(*_1);"], "_21 = Parser::<'_>::peek(move _22) -> [return: bb12, unwind unreachable];"),
  (["_18 = move ((_7 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _18) -> [return: bb77, unwind unreachable];"),
  (["_23 = discriminant(_21);"], "switchInt(move _23) -> [0: bb14, 1: bb13, otherwise: bb5];"),
  ([], "switchInt(copy (((_21 as Some).0: (usize, char)).1: char)) -> [125: bb17, 44: bb16, otherwise: bb15];"),
  (["_119 = no_retag copy ((*_1).0: &str);"], "_48 = core::str::<impl str>::len(copy _119) -> [return: bb31, unwind unreachable];"),
  (["_30 = copy (((_21 as Some).0: (usize, char)).0: usize);", "_31 = copy (((_21 as Some).0: (usize, char)).1: char);", "_37 = &_31;", "_36 = (move _37,);", "_120 = no_retag copy (_36.0: &char);"], "_39 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _120) -> [return: bb23, unwind unreachable];"),
  ([], "_24 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"),
  (["_20 = std::option::Option::<usize>::Some(copy _6);"], "goto -> bb34;"),
  ([], "_26 = Parser::<'_>::parse_number(copy _1) -> [return: bb19, unwind unreachable];"),
  ([], "_25 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _26) -> [return: bb20, unwind unreachable];"),
  (["_27 = discriminant(_25);"], "switchInt(move _27) -> [0: bb21, 1: bb22, otherwise: bb5];"),
  (["_29 = copy ((_25 as Continue).0: std::option::Option<usize>);", "_20 = copy _29;"], "goto -> bb34;"),
  (["_28 = move ((_25 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _28) -> [return: bb77, unwind unreachable];"),
  (["_38 = [move _39];", "_40 = const b\"\\x1bexpected \\',\\' or \\'}\\', found \\xc0\\x00\";", "_41 = &_38;"], "_35 = Arguments::<'_>::new::<30, 1>(move _40, copy _41) -> [return: bb24, unwind unreachable];"),
  ([], "_34 = format(move _35) -> [return: bb25, unwind unreachable];"),
  ([], "_33 = must_use::<std::string::String>(move _34) -> [return: bb26, unwind unreachable];"),
  ([], "_44 = char::methods::<impl char>::len_utf8(copy _31) -> [return: bb27, unwind unreachable];"),
  (["_45 = AddWithOverflow(copy _30, copy _44);"], "assert(!move (_45.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _30, move _44) -> [success: bb28, unwind unreachable];"),
  (["_43 = move (_45.0: usize);"], "_42 = Span::new(copy _30, move _43) -> [return: bb29, unwind unreachable];"),
  ([], "_32 = FrontendError::syntax::<std::string::String>(move _33, move _42) -> [return: bb30, unwind unreachable];"),
  (["_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _32);"], "goto -> bb77;"),
  ([], "_47 = Span::new(copy _2, move _48) -> [return: bb32, unwind unreachable];"),
  ([], "_46 = FrontendError::syntax::<&str>(const \"unterminated repetition\", move _47) -> [return: bb33, unwind unreachable];"),
  (["_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _46);"], "goto -> bb77;"),
  ([], "_53 = Parser::<'_>::bump(copy _1) -> [return: bb35, unwind unreachable];"),
  (["_55 = &_2;", "_121 = no_retag copy ((*_1).0: &str);", "_54 = {closure@src/parser.rs:228:58: 228:60} { start: move _55, self__input: copy _121 };"], "_52 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>(move _53, move _54) -> [return: bb36, unwind unreachable];"),
  ([], "_51 = <Result<(usize, char), FrontendError> as Try>::branch(move _52) -> [return: bb37, unwind unreachable];"),
  (["_56 = discriminant(_51);"], "switchInt(move _56) -> [0: bb38, 1: bb39, otherwise: bb5];"),
  (["_58 = copy ((_51 as Continue).0: (usize, char));", "_49 = copy (_58.0: usize);", "_50 = copy (_58.1: char);", "_59 = Ne(copy _50, const '}');"], "switchInt(move _59) -> [0: bb49, otherwise: bb40];"),
  (["_57 = move ((_51 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb77, unwind unreachable];"),
  (["_65 = &_50;", "_64 = (move _65,);", "_122 = no_retag copy (_64.0: &char);"], "_67 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _122) -> [return: bb41, unwind unreachable];"),
  (["_66 = [move _67];", "_68 = const b\"\\x14expected \\'}\\', found \\xc0\\x00\";", "_69 = &_66;"], "_63 = Arguments::<'_>::new::<23, 1>(move _68, copy _69) -> [return: bb42, unwind unreachable];"),
  ([], "_62 = format(move _63) -> [return: bb43, unwind unreachable];"),
  ([], "_61 = must_use::<std::string::String>(move _62) -> [return: bb44, unwind unreachable];"),
  ([], "_72 = char::methods::<impl char>::len_utf8(copy _50) -> [return: bb45, unwind unreachable];"),
  (["_73 = AddWithOverflow(copy _49, copy _72);"], "assert(!move (_73.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _49, move _72) -> [success: bb46, unwind unreachable];"),
  (["_71 = move (_73.0: usize);"], "_70 = Span::new(copy _49, move _71) -> [return: bb47, unwind unreachable];"),
  ([], "_60 = FrontendError::syntax::<std::string::String>(move _61, move _70) -> [return: bb48, unwind unreachable];"),
  (["_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _60);"], "goto -> bb77;"),
  (["_74 = discriminant(_20);"], "switchInt(move _74) -> [1: bb51, 0: bb50, otherwise: bb5];"),
  (["_123 = no_retag copy ((*_1).3: &config::Config);", "_99 = copy ((*_123).3: usize);", "_98 = Gt(copy _6, move _99);"], "switchInt(move _98) -> [0: bb75, otherwise: bb66];"),
  (["_75 = copy ((_20 as Some).0: usize);", "_76 = Lt(copy _75, copy _6);"], "switchInt(move _76) -> [0: bb56, otherwise: bb52];"),
  (["_80 = AddWithOverflow(copy _49, const 1_usize);"], "assert(!move (_80.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _49, const 1_usize) -> [success: bb53, unwind unreachable];"),
  (["_79 = move (_80.0: usize);"], "_78 = Span::new(copy _2, move _79) -> [return: bb54, unwind unreachable];"),
  ([], "_77 = FrontendError::syntax::<&str>(const \"repetition upper bound is smaller than lower bound\", move _78) -> [return: bb55, unwind unreachable];"),
  (["_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _77);"], "goto -> bb77;"),
  (["_124 = no_retag copy ((*_1).3: &config::Config);", "_82 = copy ((*_124).3: usize);", "_81 = Gt(copy _75, move _82);"], "switchInt(move _81) -> [0: bb75, otherwise: bb57];"),
  (["_125 = no_retag copy ((*_1).3: &config::Config);", "_88 = &((*_125).3: usize);", "_89 = &_75;", "_87 = (move _88, move _89);", "_126 = no_retag copy (_87.1: &usize);"], "_91 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _126) -> [return: bb58, unwind unreachable];"),
  (["_127 = no_retag copy (_87.0: &usize);"], "_92 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _127) -> [return: bb59, unwind unreachable];"),
  (["_90 = [move _91, move _92];", "_93 = const b\"\\x17repetition upper bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00\";", "_94 = &_90;"], "_86 = Arguments::<'_>::new::<59, 2>(move _93, copy _94) -> [return: bb60, unwind unreachable];"),
  ([], "_85 = format(move _86) -> [return: bb61, unwind unreachable];"),
  ([], "_84 = must_use::<std::string::String>(move _85) -> [return: bb62, unwind unreachable];"),
  (["_97 = AddWithOverflow(copy _49, const 1_usize);"], "assert(!move (_97.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _49, const 1_usize) -> [success: bb63, unwind unreachable];"),
  (["_96 = move (_97.0: usize);"], "_95 = Span::new(copy _2, move _96) -> [return: bb64, unwind unreachable];"),
  ([], "_83 = FrontendError::unsupported::<std::string::String>(move _84, move _95) -> [return: bb65, unwind unreachable];"),
  (["_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _83);"], "goto -> bb77;"),
  (["_128 = no_retag copy ((*_1).3: &config::Config);", "_105 = &((*_128).3: usize);", "_106 = &_6;", "_104 = (move _105, move _106);", "_129 = no_retag copy (_104.1: &usize);"], "_108 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _129) -> [return: bb67, unwind unreachable];"),
  (["_130 = no_retag copy (_104.0: &usize);"], "_109 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _130) -> [return: bb68, unwind unreachable];"),
  (["_107 = [move _108, move _109];", "_110 = const b\"\\x17repetition lower bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00\";", "_111 = &_107;"], "_103 = Arguments::<'_>::new::<59, 2>(move _110, copy _111) -> [return: bb69, unwind unreachable];"),
  ([], "_102 = format(move _103) -> [return: bb70, unwind unreachable];"),
  ([], "_101 = must_use::<std::string::String>(move _102) -> [return: bb71, unwind unreachable];"),
  (["_114 = AddWithOverflow(copy _49, const 1_usize);"], "assert(!move (_114.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _49, const 1_usize) -> [success: bb72, unwind unreachable];"),
  (["_113 = move (_114.0: usize);"], "_112 = Span::new(copy _2, move _113) -> [return: bb73, unwind unreachable];"),
  ([], "_100 = FrontendError::unsupported::<std::string::String>(move _101, move _112) -> [return: bb74, unwind unreachable];"),
  (["_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _100);"], "goto -> bb77;"),
  (["_116 = copy _20;", "_118 = AddWithOverflow(copy _49, const 1_usize);"], "assert(!move (_118.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _49, const 1_usize) -> [success: bb76, unwind unreachable];"),
  (["_117 = move (_118.0: usize);", "_115 = (copy _6, move _116, move _117);", "_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Ok(move _115);"], "goto -> bb77;"),
  ([], "return;")]⟩

def bracePrefix : List String := [
  "    debug self => _1;",
  "    let mut _0: std::result::Result<(usize, std::option::Option<usize>, usize), parser::FrontendError>;",
  "    let _2: usize;",
  "    let mut _3: (usize, char);",
  "    let mut _4: std::option::Option<(usize, char)>;",
  "    let mut _5: &str;",
  "    let mut _7: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, usize>;",
  "    let mut _8: std::result::Result<usize, parser::FrontendError>;",
  "    let mut _9: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, std::option::Option<usize>>;",
  "    let mut _10: std::result::Result<std::option::Option<usize>, parser::FrontendError>;",
  "    let mut _11: isize;",
  "    let mut _14: {closure@src/parser.rs:200:51: 200:53};",
  "    let mut _15: &usize;",
  "    let mut _16: &parser::Parser<'_>;",
  "    let mut _17: isize;",
  "    let mut _21: std::option::Option<(usize, char)>;",
  "    let mut _22: &parser::Parser<'_>;",
  "    let mut _23: isize;",
  "    let _24: std::option::Option<(usize, char)>;",
  "    let mut _25: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, std::option::Option<usize>>;",
  "    let mut _26: std::result::Result<std::option::Option<usize>, parser::FrontendError>;",
  "    let mut _27: isize;",
  "    let mut _32: parser::FrontendError;",
  "    let mut _33: std::string::String;",
  "    let mut _34: std::string::String;",
  "    let mut _35: std::fmt::Arguments<'_>;",
  "    let mut _37: &char;",
  "    let mut _39: core::fmt::rt::Argument<'_>;",
  "    let mut _40: &[u8; 30];",
  "    let _41: &[core::fmt::rt::Argument<'_>; 1];",
  "    let mut _42: ast::Span;",
  "    let mut _43: usize;",
  "    let mut _44: usize;",
  "    let mut _45: (usize, bool);",
  "    let mut _46: parser::FrontendError;",
  "    let mut _47: ast::Span;",
  "    let mut _48: usize;",
  "    let mut _51: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, (usize, char)>;",
  "    let mut _52: std::result::Result<(usize, char), parser::FrontendError>;",
  "    let mut _53: std::option::Option<(usize, char)>;",
  "    let mut _54: {closure@src/parser.rs:228:58: 228:60};",
  "    let mut _55: &usize;",
  "    let mut _56: isize;",
  "    let mut _59: bool;",
  "    let mut _60: parser::FrontendError;",
  "    let mut _61: std::string::String;",
  "    let mut _62: std::string::String;",
  "    let mut _63: std::fmt::Arguments<'_>;",
  "    let mut _65: &char;",
  "    let mut _67: core::fmt::rt::Argument<'_>;",
  "    let mut _68: &[u8; 23];",
  "    let _69: &[core::fmt::rt::Argument<'_>; 1];",
  "    let mut _70: ast::Span;",
  "    let mut _71: usize;",
  "    let mut _72: usize;",
  "    let mut _73: (usize, bool);",
  "    let mut _74: isize;",
  "    let mut _76: bool;",
  "    let mut _77: parser::FrontendError;",
  "    let mut _78: ast::Span;",
  "    let mut _79: usize;",
  "    let mut _80: (usize, bool);",
  "    let mut _81: bool;",
  "    let mut _82: usize;",
  "    let mut _83: parser::FrontendError;",
  "    let mut _84: std::string::String;",
  "    let mut _85: std::string::String;",
  "    let mut _86: std::fmt::Arguments<'_>;",
  "    let mut _88: &usize;",
  "    let mut _89: &usize;",
  "    let mut _91: core::fmt::rt::Argument<'_>;",
  "    let mut _92: core::fmt::rt::Argument<'_>;",
  "    let mut _93: &[u8; 59];",
  "    let _94: &[core::fmt::rt::Argument<'_>; 2];",
  "    let mut _95: ast::Span;",
  "    let mut _96: usize;",
  "    let mut _97: (usize, bool);",
  "    let mut _98: bool;",
  "    let mut _99: usize;",
  "    let mut _100: parser::FrontendError;",
  "    let mut _101: std::string::String;",
  "    let mut _102: std::string::String;",
  "    let mut _103: std::fmt::Arguments<'_>;",
  "    let mut _105: &usize;",
  "    let mut _106: &usize;",
  "    let mut _108: core::fmt::rt::Argument<'_>;",
  "    let mut _109: core::fmt::rt::Argument<'_>;",
  "    let mut _110: &[u8; 59];",
  "    let _111: &[core::fmt::rt::Argument<'_>; 2];",
  "    let mut _112: ast::Span;",
  "    let mut _113: usize;",
  "    let mut _114: (usize, bool);",
  "    let mut _115: (usize, std::option::Option<usize>, usize);",
  "    let mut _116: std::option::Option<usize>;",
  "    let mut _117: usize;",
  "    let mut _118: (usize, bool);",
  "    let mut _119: &str;",
  "    let mut _120: &char;",
  "    let mut _121: &str;",
  "    let mut _122: &char;",
  "    let mut _123: &config::Config;",
  "    let mut _124: &config::Config;",
  "    let mut _125: &config::Config;",
  "    let mut _126: &usize;",
  "    let mut _127: &usize;",
  "    let mut _128: &config::Config;",
  "    let mut _129: &usize;",
  "    let mut _130: &usize;",
  "    scope 1 {",
  "        debug start => _2;",
  "        let _6: usize;",
  "        let _12: std::result::Result<!, parser::FrontendError>;",
  "        let _13: std::option::Option<usize>;",
  "        let _18: std::result::Result<!, parser::FrontendError>;",
  "        let _19: usize;",
  "        scope 2 {",
  "            debug min => _6;",
  "            let _20: std::option::Option<usize>;",
  "            let _28: std::result::Result<!, parser::FrontendError>;",
  "            let _29: std::option::Option<usize>;",
  "            let _30: usize;",
  "            let _31: char;",
  "            scope 11 {",
  "                debug max => _20;",
  "                let _49: usize;",
  "                let _50: char;",
  "                let _57: std::result::Result<!, parser::FrontendError>;",
  "                let _58: (usize, char);",
  "                scope 19 {",
  "                    debug end_start => _49;",
  "                    debug end_ch => _50;",
  "                    let _64: (&char,);",
  "                    let _104: (&usize, &usize);",
  "                    scope 24 {",
  "                        debug args => _64;",
  "                        let _66: [core::fmt::rt::Argument<'_>; 1];",
  "                        scope 25 {",
  "                            debug args => _66;",
  "                        }",
  "                    }",
  "                    scope 26 {",
  "                        debug maximum => _75;",
  "                        let _75: usize;",
  "                        let _87: (&usize, &usize);",
  "                        scope 27 {",
  "                            debug args => _87;",
  "                            let _90: [core::fmt::rt::Argument<'_>; 2];",
  "                            scope 28 {",
  "                                debug args => _90;",
  "                            }",
  "                        }",
  "                    }",
  "                    scope 29 {",
  "                        debug args => _104;",
  "                        let _107: [core::fmt::rt::Argument<'_>; 2];",
  "                        scope 30 {",
  "                            debug args => _107;",
  "                        }",
  "                    }",
  "                }",
  "                scope 20 {",
  "                    debug residual => _57;",
  "                    scope 21 {",
  "                    }",
  "                }",
  "                scope 22 {",
  "                    debug val => _58;",
  "                    scope 23 {",
  "                    }",
  "                }",
  "            }",
  "            scope 12 {",
  "                debug residual => _28;",
  "                scope 13 {",
  "                }",
  "            }",
  "            scope 14 {",
  "                debug val => _29;",
  "                scope 15 {",
  "                }",
  "            }",
  "            scope 16 {",
  "                debug offset => _30;",
  "                debug ch => _31;",
  "                let _36: (&char,);",
  "                scope 17 {",
  "                    debug args => _36;",
  "                    let _38: [core::fmt::rt::Argument<'_>; 1];",
  "                    scope 18 {",
  "                        debug args => _38;",
  "                    }",
  "                }",
  "            }",
  "        }",
  "        scope 3 {",
  "            debug residual => _12;",
  "            scope 4 {",
  "            }",
  "        }",
  "        scope 5 {",
  "            debug val => _13;",
  "            scope 6 {",
  "            }",
  "        }",
  "        scope 7 {",
  "            debug residual => _18;",
  "            scope 8 {",
  "            }",
  "        }",
  "        scope 9 {",
  "            debug val => _19;",
  "            scope 10 {",
  "            }",
  "        }",
  "    }",
  ""
]

def braceLocals : Nat → Option String
  | 0 => some "std::result::Result<(usize, std::option::Option<usize>, usize), parser::FrontendError>"
  | 2 => some "usize"
  | 3 => some "(usize, char)"
  | 4 => some "std::option::Option<(usize, char)>"
  | 5 => some "&str"
  | 7 => some "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, usize>"
  | 8 => some "std::result::Result<usize, parser::FrontendError>"
  | 9 => some "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, std::option::Option<usize>>"
  | 10 => some "std::result::Result<std::option::Option<usize>, parser::FrontendError>"
  | 11 => some "isize"
  | 14 => some "{closure@src/parser.rs:200:51: 200:53}"
  | 15 => some "&usize"
  | 16 => some "&parser::Parser<'_>"
  | 17 => some "isize"
  | 21 => some "std::option::Option<(usize, char)>"
  | 22 => some "&parser::Parser<'_>"
  | 23 => some "isize"
  | 24 => some "std::option::Option<(usize, char)>"
  | 25 => some "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, std::option::Option<usize>>"
  | 26 => some "std::result::Result<std::option::Option<usize>, parser::FrontendError>"
  | 27 => some "isize"
  | 32 => some "parser::FrontendError"
  | 33 => some "std::string::String"
  | 34 => some "std::string::String"
  | 35 => some "std::fmt::Arguments<'_>"
  | 37 => some "&char"
  | 39 => some "core::fmt::rt::Argument<'_>"
  | 40 => some "&[u8; 30]"
  | 41 => some "&[core::fmt::rt::Argument<'_>; 1]"
  | 42 => some "ast::Span"
  | 43 => some "usize"
  | 44 => some "usize"
  | 45 => some "(usize, bool)"
  | 46 => some "parser::FrontendError"
  | 47 => some "ast::Span"
  | 48 => some "usize"
  | 51 => some "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, (usize, char)>"
  | 52 => some "std::result::Result<(usize, char), parser::FrontendError>"
  | 53 => some "std::option::Option<(usize, char)>"
  | 54 => some "{closure@src/parser.rs:228:58: 228:60}"
  | 55 => some "&usize"
  | 56 => some "isize"
  | 59 => some "bool"
  | 60 => some "parser::FrontendError"
  | 61 => some "std::string::String"
  | 62 => some "std::string::String"
  | 63 => some "std::fmt::Arguments<'_>"
  | 65 => some "&char"
  | 67 => some "core::fmt::rt::Argument<'_>"
  | 68 => some "&[u8; 23]"
  | 69 => some "&[core::fmt::rt::Argument<'_>; 1]"
  | 70 => some "ast::Span"
  | 71 => some "usize"
  | 72 => some "usize"
  | 73 => some "(usize, bool)"
  | 74 => some "isize"
  | 76 => some "bool"
  | 77 => some "parser::FrontendError"
  | 78 => some "ast::Span"
  | 79 => some "usize"
  | 80 => some "(usize, bool)"
  | 81 => some "bool"
  | 82 => some "usize"
  | 83 => some "parser::FrontendError"
  | 84 => some "std::string::String"
  | 85 => some "std::string::String"
  | 86 => some "std::fmt::Arguments<'_>"
  | 88 => some "&usize"
  | 89 => some "&usize"
  | 91 => some "core::fmt::rt::Argument<'_>"
  | 92 => some "core::fmt::rt::Argument<'_>"
  | 93 => some "&[u8; 59]"
  | 94 => some "&[core::fmt::rt::Argument<'_>; 2]"
  | 95 => some "ast::Span"
  | 96 => some "usize"
  | 97 => some "(usize, bool)"
  | 98 => some "bool"
  | 99 => some "usize"
  | 100 => some "parser::FrontendError"
  | 101 => some "std::string::String"
  | 102 => some "std::string::String"
  | 103 => some "std::fmt::Arguments<'_>"
  | 105 => some "&usize"
  | 106 => some "&usize"
  | 108 => some "core::fmt::rt::Argument<'_>"
  | 109 => some "core::fmt::rt::Argument<'_>"
  | 110 => some "&[u8; 59]"
  | 111 => some "&[core::fmt::rt::Argument<'_>; 2]"
  | 112 => some "ast::Span"
  | 113 => some "usize"
  | 114 => some "(usize, bool)"
  | 115 => some "(usize, std::option::Option<usize>, usize)"
  | 116 => some "std::option::Option<usize>"
  | 117 => some "usize"
  | 118 => some "(usize, bool)"
  | 119 => some "&str"
  | 120 => some "&char"
  | 121 => some "&str"
  | 122 => some "&char"
  | 123 => some "&config::Config"
  | 124 => some "&config::Config"
  | 125 => some "&config::Config"
  | 126 => some "&usize"
  | 127 => some "&usize"
  | 128 => some "&config::Config"
  | 129 => some "&usize"
  | 130 => some "&usize"
  | 6 => some "usize"
  | 12 => some "std::result::Result<!, parser::FrontendError>"
  | 13 => some "std::option::Option<usize>"
  | 18 => some "std::result::Result<!, parser::FrontendError>"
  | 19 => some "usize"
  | 20 => some "std::option::Option<usize>"
  | 28 => some "std::result::Result<!, parser::FrontendError>"
  | 29 => some "std::option::Option<usize>"
  | 30 => some "usize"
  | 31 => some "char"
  | 49 => some "usize"
  | 50 => some "char"
  | 57 => some "std::result::Result<!, parser::FrontendError>"
  | 58 => some "(usize, char)"
  | 64 => some "(&char,)"
  | 104 => some "(&usize, &usize)"
  | 66 => some "[core::fmt::rt::Argument<'_>; 1]"
  | 75 => some "usize"
  | 87 => some "(&usize, &usize)"
  | 90 => some "[core::fmt::rt::Argument<'_>; 2]"
  | 107 => some "[core::fmt::rt::Argument<'_>; 2]"
  | 36 => some "(&char,)"
  | 38 => some "[core::fmt::rt::Argument<'_>; 1]"
  | _ => none

def braceRead := braceCapture.text.mapM (ParserGroupCode.lowerBlock braceLocals)


def braceCode : List Code := [{ body := [], last := End.call ⟨4, []⟩ "Parser::<'_>::bump" [Arg.at ⟨1, []⟩] 1 },
  { body := [(⟨5, []⟩, Rhs.use (Arg.str "opening brace"))], last := End.call ⟨3, []⟩ "std::option::Option::<(usize, char)>::expect" [Arg.at ⟨4, []⟩, Arg.at ⟨5, []⟩] 2 },
  { body := [(⟨2, []⟩, Rhs.use (Arg.at ⟨3, [Step.field 0]⟩))], last := End.call ⟨10, []⟩ "Parser::<'_>::parse_number" [Arg.at ⟨1, []⟩] 3 },
  { body := [], last := End.call ⟨9, []⟩ "<Result<std::option::Option<usize>, FrontendError> as Try>::branch" [Arg.at ⟨10, []⟩] 4 },
  { body := [(⟨11, []⟩, Rhs.disc ⟨9, []⟩)], last := End.switch (Arg.at ⟨11, []⟩) [(0, 6), (1, 7)] (some 5) },
  { body := [], last := End.stop },
  { body := [(⟨13, []⟩, Rhs.use (Arg.at ⟨9, [Step.variant "Continue", Step.field 0]⟩)), (⟨15, []⟩, Rhs.ref ⟨2, []⟩), (⟨16, []⟩, Rhs.ref ⟨1, [Step.deref]⟩), (⟨14, []⟩, Rhs.make "{closure@src/parser.rs:200:51: 200:53}" [Arg.at ⟨15, []⟩, Arg.at ⟨16, []⟩])], last := End.call ⟨8, []⟩ "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>" [Arg.at ⟨13, []⟩, Arg.at ⟨14, []⟩] 8 },
  { body := [(⟨12, []⟩, Rhs.use (Arg.at ⟨9, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at ⟨12, []⟩] 77 },
  { body := [], last := End.call ⟨7, []⟩ "<Result<usize, FrontendError> as Try>::branch" [Arg.at ⟨8, []⟩] 9 },
  { body := [(⟨17, []⟩, Rhs.disc ⟨7, []⟩)], last := End.switch (Arg.at ⟨17, []⟩) [(0, 10), (1, 11)] (some 5) },
  { body := [(⟨19, []⟩, Rhs.use (Arg.at ⟨7, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨19, []⟩)), (⟨22, []⟩, Rhs.ref ⟨1, [Step.deref]⟩)], last := End.call ⟨21, []⟩ "Parser::<'_>::peek" [Arg.at ⟨22, []⟩] 12 },
  { body := [(⟨18, []⟩, Rhs.use (Arg.at ⟨7, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at ⟨18, []⟩] 77 },
  { body := [(⟨23, []⟩, Rhs.disc ⟨21, []⟩)], last := End.switch (Arg.at ⟨23, []⟩) [(0, 14), (1, 13)] (some 5) },
  { body := [(⟨200, []⟩, Rhs.cast (Cast.integer 32 false) (Arg.at ⟨21, [Step.variant "Some", Step.field 0, Step.field 1]⟩))], last := End.switch (Arg.at ⟨200, []⟩) [(125, 17), (44, 16)] (some 15) },
  { body := [(⟨119, []⟩, Rhs.use (Arg.at ⟨1, [Step.deref, Step.field 0]⟩))], last := End.call ⟨48, []⟩ "core::str::<impl str>::len" [Arg.at ⟨119, []⟩] 31 },
  { body := [(⟨30, []⟩, Rhs.use (Arg.at ⟨21, [Step.variant "Some", Step.field 0, Step.field 0]⟩)), (⟨31, []⟩, Rhs.use (Arg.at ⟨21, [Step.variant "Some", Step.field 0, Step.field 1]⟩)), (⟨37, []⟩, Rhs.ref ⟨31, []⟩), (⟨36, []⟩, Rhs.make "," [Arg.at ⟨37, []⟩]), (⟨120, []⟩, Rhs.use (Arg.at ⟨36, [Step.field 0]⟩))], last := End.call ⟨39, []⟩ "core::fmt::rt::Argument::<'_>::new_debug::<char>" [Arg.at ⟨120, []⟩] 23 },
  { body := [], last := End.call ⟨24, []⟩ "Parser::<'_>::bump" [Arg.at ⟨1, []⟩] 18 },
  { body := [(⟨20, []⟩, Rhs.make "Some" [Arg.at ⟨6, []⟩])], last := End.goto 34 },
  { body := [], last := End.call ⟨26, []⟩ "Parser::<'_>::parse_number" [Arg.at ⟨1, []⟩] 19 },
  { body := [], last := End.call ⟨25, []⟩ "<Result<std::option::Option<usize>, FrontendError> as Try>::branch" [Arg.at ⟨26, []⟩] 20 },
  { body := [(⟨27, []⟩, Rhs.disc ⟨25, []⟩)], last := End.switch (Arg.at ⟨27, []⟩) [(0, 21), (1, 22)] (some 5) },
  { body := [(⟨29, []⟩, Rhs.use (Arg.at ⟨25, [Step.variant "Continue", Step.field 0]⟩)), (⟨20, []⟩, Rhs.use (Arg.at ⟨29, []⟩))], last := End.goto 34 },
  { body := [(⟨28, []⟩, Rhs.use (Arg.at ⟨25, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at ⟨28, []⟩] 77 },
  { body := [(⟨38, []⟩, Rhs.make "[]" [Arg.at ⟨39, []⟩]), (⟨40, []⟩, Rhs.use (Arg.str "b\"\\x1bexpected \\',\\' or \\'}\\', found \\xc0\\x00")), (⟨41, []⟩, Rhs.ref ⟨38, []⟩)], last := End.call ⟨35, []⟩ "Arguments::<'_>::new::<30, 1>" [Arg.at ⟨40, []⟩, Arg.at ⟨41, []⟩] 24 },
  { body := [], last := End.call ⟨34, []⟩ "format" [Arg.at ⟨35, []⟩] 25 },
  { body := [], last := End.call ⟨33, []⟩ "must_use::<std::string::String>" [Arg.at ⟨34, []⟩] 26 },
  { body := [], last := End.call ⟨44, []⟩ "char::methods::<impl char>::len_utf8" [Arg.at ⟨31, []⟩] 27 },
  { body := [(⟨45, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨30, []⟩) (Arg.at ⟨44, []⟩))], last := End.check false (Arg.at ⟨45, [Step.field 1]⟩) 28 },
  { body := [(⟨43, []⟩, Rhs.use (Arg.at ⟨45, [Step.field 0]⟩))], last := End.call ⟨42, []⟩ "Span::new" [Arg.at ⟨30, []⟩, Arg.at ⟨43, []⟩] 29 },
  { body := [], last := End.call ⟨32, []⟩ "FrontendError::syntax::<std::string::String>" [Arg.at ⟨33, []⟩, Arg.at ⟨42, []⟩] 30 },
  { body := [(⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨32, []⟩])], last := End.goto 77 },
  { body := [], last := End.call ⟨47, []⟩ "Span::new" [Arg.at ⟨2, []⟩, Arg.at ⟨48, []⟩] 32 },
  { body := [], last := End.call ⟨46, []⟩ "FrontendError::syntax::<&str>" [Arg.str "unterminated repetition", Arg.at ⟨47, []⟩] 33 },
  { body := [(⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨46, []⟩])], last := End.goto 77 },
  { body := [], last := End.call ⟨53, []⟩ "Parser::<'_>::bump" [Arg.at ⟨1, []⟩] 35 },
  { body := [(⟨55, []⟩, Rhs.ref ⟨2, []⟩), (⟨121, []⟩, Rhs.use (Arg.at ⟨1, [Step.deref, Step.field 0]⟩)), (⟨54, []⟩, Rhs.make "{closure@src/parser.rs:228:58: 228:60}" [Arg.at ⟨55, []⟩, Arg.at ⟨121, []⟩])], last := End.call ⟨52, []⟩ "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>" [Arg.at ⟨53, []⟩, Arg.at ⟨54, []⟩] 36 },
  { body := [], last := End.call ⟨51, []⟩ "<Result<(usize, char), FrontendError> as Try>::branch" [Arg.at ⟨52, []⟩] 37 },
  { body := [(⟨56, []⟩, Rhs.disc ⟨51, []⟩)], last := End.switch (Arg.at ⟨56, []⟩) [(0, 38), (1, 39)] (some 5) },
  { body := [(⟨58, []⟩, Rhs.use (Arg.at ⟨51, [Step.variant "Continue", Step.field 0]⟩)), (⟨49, []⟩, Rhs.use (Arg.at ⟨58, [Step.field 0]⟩)), (⟨50, []⟩, Rhs.use (Arg.at ⟨58, [Step.field 1]⟩)), (⟨59, []⟩, Rhs.op "Ne" [Arg.at ⟨50, []⟩, Arg.char '}'])], last := End.switch (Arg.at ⟨59, []⟩) [(0, 49)] (some 40) },
  { body := [(⟨57, []⟩, Rhs.use (Arg.at ⟨51, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at ⟨57, []⟩] 77 },
  { body := [(⟨65, []⟩, Rhs.ref ⟨50, []⟩), (⟨64, []⟩, Rhs.make "," [Arg.at ⟨65, []⟩]), (⟨122, []⟩, Rhs.use (Arg.at ⟨64, [Step.field 0]⟩))], last := End.call ⟨67, []⟩ "core::fmt::rt::Argument::<'_>::new_debug::<char>" [Arg.at ⟨122, []⟩] 41 },
  { body := [(⟨66, []⟩, Rhs.make "[]" [Arg.at ⟨67, []⟩]), (⟨68, []⟩, Rhs.use (Arg.str "b\"\\x14expected \\'}\\', found \\xc0\\x00")), (⟨69, []⟩, Rhs.ref ⟨66, []⟩)], last := End.call ⟨63, []⟩ "Arguments::<'_>::new::<23, 1>" [Arg.at ⟨68, []⟩, Arg.at ⟨69, []⟩] 42 },
  { body := [], last := End.call ⟨62, []⟩ "format" [Arg.at ⟨63, []⟩] 43 },
  { body := [], last := End.call ⟨61, []⟩ "must_use::<std::string::String>" [Arg.at ⟨62, []⟩] 44 },
  { body := [], last := End.call ⟨72, []⟩ "char::methods::<impl char>::len_utf8" [Arg.at ⟨50, []⟩] 45 },
  { body := [(⟨73, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨49, []⟩) (Arg.at ⟨72, []⟩))], last := End.check false (Arg.at ⟨73, [Step.field 1]⟩) 46 },
  { body := [(⟨71, []⟩, Rhs.use (Arg.at ⟨73, [Step.field 0]⟩))], last := End.call ⟨70, []⟩ "Span::new" [Arg.at ⟨49, []⟩, Arg.at ⟨71, []⟩] 47 },
  { body := [], last := End.call ⟨60, []⟩ "FrontendError::syntax::<std::string::String>" [Arg.at ⟨61, []⟩, Arg.at ⟨70, []⟩] 48 },
  { body := [(⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨60, []⟩])], last := End.goto 77 },
  { body := [(⟨74, []⟩, Rhs.disc ⟨20, []⟩)], last := End.switch (Arg.at ⟨74, []⟩) [(1, 51), (0, 50)] (some 5) },
  { body := [(⟨123, []⟩, Rhs.use (Arg.at ⟨1, [Step.deref, Step.field 3]⟩)), (⟨99, []⟩, Rhs.use (Arg.at ⟨123, [Step.deref, Step.field 3]⟩)), (⟨98, []⟩, Rhs.op "Gt" [Arg.at ⟨6, []⟩, Arg.at ⟨99, []⟩])], last := End.switch (Arg.at ⟨98, []⟩) [(0, 75)] (some 66) },
  { body := [(⟨75, []⟩, Rhs.use (Arg.at ⟨20, [Step.variant "Some", Step.field 0]⟩)), (⟨76, []⟩, Rhs.op "Lt" [Arg.at ⟨75, []⟩, Arg.at ⟨6, []⟩])], last := End.switch (Arg.at ⟨76, []⟩) [(0, 56)] (some 52) },
  { body := [(⟨80, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨49, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨80, [Step.field 1]⟩) 53 },
  { body := [(⟨79, []⟩, Rhs.use (Arg.at ⟨80, [Step.field 0]⟩))], last := End.call ⟨78, []⟩ "Span::new" [Arg.at ⟨2, []⟩, Arg.at ⟨79, []⟩] 54 },
  { body := [], last := End.call ⟨77, []⟩ "FrontendError::syntax::<&str>" [Arg.str "repetition upper bound is smaller than lower bound", Arg.at ⟨78, []⟩] 55 },
  { body := [(⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨77, []⟩])], last := End.goto 77 },
  { body := [(⟨124, []⟩, Rhs.use (Arg.at ⟨1, [Step.deref, Step.field 3]⟩)), (⟨82, []⟩, Rhs.use (Arg.at ⟨124, [Step.deref, Step.field 3]⟩)), (⟨81, []⟩, Rhs.op "Gt" [Arg.at ⟨75, []⟩, Arg.at ⟨82, []⟩])], last := End.switch (Arg.at ⟨81, []⟩) [(0, 75)] (some 57) },
  { body := [(⟨125, []⟩, Rhs.use (Arg.at ⟨1, [Step.deref, Step.field 3]⟩)), (⟨88, []⟩, Rhs.ref ⟨125, [Step.deref, Step.field 3]⟩), (⟨89, []⟩, Rhs.ref ⟨75, []⟩), (⟨87, []⟩, Rhs.make "" [Arg.at ⟨88, []⟩, Arg.at ⟨89, []⟩]), (⟨126, []⟩, Rhs.use (Arg.at ⟨87, [Step.field 1]⟩))], last := End.call ⟨91, []⟩ "core::fmt::rt::Argument::<'_>::new_display::<usize>" [Arg.at ⟨126, []⟩] 58 },
  { body := [(⟨127, []⟩, Rhs.use (Arg.at ⟨87, [Step.field 0]⟩))], last := End.call ⟨92, []⟩ "core::fmt::rt::Argument::<'_>::new_display::<usize>" [Arg.at ⟨127, []⟩] 59 },
  { body := [(⟨90, []⟩, Rhs.make "[]" [Arg.at ⟨91, []⟩, Arg.at ⟨92, []⟩]), (⟨93, []⟩, Rhs.use (Arg.str "b\"\\x17repetition upper bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00")), (⟨94, []⟩, Rhs.ref ⟨90, []⟩)], last := End.call ⟨86, []⟩ "Arguments::<'_>::new::<59, 2>" [Arg.at ⟨93, []⟩, Arg.at ⟨94, []⟩] 60 },
  { body := [], last := End.call ⟨85, []⟩ "format" [Arg.at ⟨86, []⟩] 61 },
  { body := [], last := End.call ⟨84, []⟩ "must_use::<std::string::String>" [Arg.at ⟨85, []⟩] 62 },
  { body := [(⟨97, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨49, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨97, [Step.field 1]⟩) 63 },
  { body := [(⟨96, []⟩, Rhs.use (Arg.at ⟨97, [Step.field 0]⟩))], last := End.call ⟨95, []⟩ "Span::new" [Arg.at ⟨2, []⟩, Arg.at ⟨96, []⟩] 64 },
  { body := [], last := End.call ⟨83, []⟩ "FrontendError::unsupported::<std::string::String>" [Arg.at ⟨84, []⟩, Arg.at ⟨95, []⟩] 65 },
  { body := [(⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨83, []⟩])], last := End.goto 77 },
  { body := [(⟨128, []⟩, Rhs.use (Arg.at ⟨1, [Step.deref, Step.field 3]⟩)), (⟨105, []⟩, Rhs.ref ⟨128, [Step.deref, Step.field 3]⟩), (⟨106, []⟩, Rhs.ref ⟨6, []⟩), (⟨104, []⟩, Rhs.make "" [Arg.at ⟨105, []⟩, Arg.at ⟨106, []⟩]), (⟨129, []⟩, Rhs.use (Arg.at ⟨104, [Step.field 1]⟩))], last := End.call ⟨108, []⟩ "core::fmt::rt::Argument::<'_>::new_display::<usize>" [Arg.at ⟨129, []⟩] 67 },
  { body := [(⟨130, []⟩, Rhs.use (Arg.at ⟨104, [Step.field 0]⟩))], last := End.call ⟨109, []⟩ "core::fmt::rt::Argument::<'_>::new_display::<usize>" [Arg.at ⟨130, []⟩] 68 },
  { body := [(⟨107, []⟩, Rhs.make "[]" [Arg.at ⟨108, []⟩, Arg.at ⟨109, []⟩]), (⟨110, []⟩, Rhs.use (Arg.str "b\"\\x17repetition lower bound \\xc0\\x1f exceeds configured max_repeat \\xc0\\x00")), (⟨111, []⟩, Rhs.ref ⟨107, []⟩)], last := End.call ⟨103, []⟩ "Arguments::<'_>::new::<59, 2>" [Arg.at ⟨110, []⟩, Arg.at ⟨111, []⟩] 69 },
  { body := [], last := End.call ⟨102, []⟩ "format" [Arg.at ⟨103, []⟩] 70 },
  { body := [], last := End.call ⟨101, []⟩ "must_use::<std::string::String>" [Arg.at ⟨102, []⟩] 71 },
  { body := [(⟨114, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨49, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨114, [Step.field 1]⟩) 72 },
  { body := [(⟨113, []⟩, Rhs.use (Arg.at ⟨114, [Step.field 0]⟩))], last := End.call ⟨112, []⟩ "Span::new" [Arg.at ⟨2, []⟩, Arg.at ⟨113, []⟩] 73 },
  { body := [], last := End.call ⟨100, []⟩ "FrontendError::unsupported::<std::string::String>" [Arg.at ⟨101, []⟩, Arg.at ⟨112, []⟩] 74 },
  { body := [(⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨100, []⟩])], last := End.goto 77 },
  { body := [(⟨116, []⟩, Rhs.use (Arg.at ⟨20, []⟩)), (⟨118, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨49, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨118, [Step.field 1]⟩) 76 },
  { body := [(⟨117, []⟩, Rhs.use (Arg.at ⟨118, [Step.field 0]⟩)), (⟨115, []⟩, Rhs.make "" [Arg.at ⟨6, []⟩, Arg.at ⟨116, []⟩, Arg.at ⟨117, []⟩]), (⟨0, []⟩, Rhs.make "Ok" [Arg.at ⟨115, []⟩])], last := End.goto 77 },
  { body := [], last := End.ret }]

def braceCheck (img : Array String) : Bool :=
  Decimal.exactCapture braceCapture bracePrefix img && decide (braceRead = some braceCode)

theorem braceLowered {img} (ok : braceCheck img = true) :
    braceRead = some braceCode := by
  simp only [braceCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

end RegexRel.OneReader.Brace
