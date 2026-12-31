import RegexRel.OneReader.ParserGroupCode
import RegexRel.OneReader.GroupDepthProof

namespace RegexRel.OneReader.ParserOuter
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def parseCapture : Capture := ⟨79011, 79032, "fn parse(_1: &str, _2: &Config) -> Result<Expr, FrontendError> {", [
  ([], "_5 = check_group_depth(copy _1) -> [return: bb1, unwind unreachable];"),
  ([], "_4 = Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>(move _5, FrontendError::with_default_hint) -> [return: bb2, unwind unreachable];"),
  ([], "_3 = <Result<(), FrontendError> as Try>::branch(move _4) -> [return: bb3, unwind unreachable];"),
  (["_6 = discriminant(_3);"], "switchInt(move _6) -> [0: bb5, 1: bb6, otherwise: bb4];"),
  ([], "unreachable;"),
  ([], "_8 = parse_inner(copy _1, copy _2) -> [return: bb7, unwind unreachable];"),
  (["_7 = move ((_3 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _7) -> [return: bb8, unwind unreachable];"),
  ([], "_0 = Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>(move _8, FrontendError::with_default_hint) -> [return: bb8, unwind unreachable];"),
  ([], "return;")]⟩

def parseHeader : Array String := #["    debug pattern => _1;", "    debug config => _2;", "    let mut _0: std::result::Result<ast::Expr, parser::FrontendError>;", "    let mut _3: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>>;", "    let mut _4: std::result::Result<(), parser::FrontendError>;", "    let mut _5: std::result::Result<(), parser::FrontendError>;", "    let mut _6: isize;", "    let _7: std::result::Result<!, parser::FrontendError>;", "    let mut _8: std::result::Result<ast::Expr, parser::FrontendError>;", "    scope 1 {", "        debug residual => _7;", "        scope 2 {", "        }", "    }", "    scope 3 {", "        debug val => const ();", "        scope 4 {", "        }", "    }", ""]

def parseTypes : List (Nat × String) := [(0, "std::result::Result<ast::Expr, parser::FrontendError>"), (3, "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>>"), (4, "std::result::Result<(), parser::FrontendError>"), (5, "std::result::Result<(), parser::FrontendError>"), (6, "isize"), (7, "std::result::Result<!, parser::FrontendError>"), (8, "std::result::Result<ast::Expr, parser::FrontendError>")]

def parseBody : Body := ⟨parseCapture, parseHeader, parseTypes⟩

def parseRead := parseBody.lower

def parse0 : Code := ⟨[],
   End.call
             ⟨5, []⟩
             "check_group_depth"
             [Arg.at ⟨1, []⟩]
             1⟩

def parse1 : Code := ⟨[],
   End.call
             ⟨4, []⟩
             "Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>"
             [Arg.at ⟨5, []⟩,
              Arg.named "FrontendError::with_default_hint"]
             2⟩

def parse2 : Code := ⟨[],
   End.call
             ⟨3, []⟩
             "<Result<(), FrontendError> as Try>::branch"
             [Arg.at ⟨4, []⟩]
             3⟩

def parse3 : Code := ⟨[(⟨6, []⟩, Rhs.disc ⟨3, []⟩)],
   End.switch
             (Arg.at ⟨6, []⟩)
             [(0, 5), (1, 6)]
             (some 4)⟩

def parse4 : Code := ⟨[], End.stop⟩

def parse5 : Code := ⟨[],
   End.call
             ⟨8, []⟩
             "parse_inner"
             [Arg.at ⟨1, []⟩, Arg.at ⟨2, []⟩]
             7⟩

def parse6 : Code := ⟨[(⟨7, []⟩,
             Rhs.use
               (Arg.at
                 ⟨3, [Step.variant "Break", Step.field 0]⟩))],
   End.call
             ⟨0, []⟩
             "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"
             [Arg.at ⟨7, []⟩]
             8⟩

def parse7 : Code := ⟨[],
   End.call
             ⟨0, []⟩
             "Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>"
             [Arg.at ⟨8, []⟩,
              Arg.named "FrontendError::with_default_hint"]
             8⟩

def parse8 : Code := ⟨[], End.ret⟩

def parseCode : List Code := [parse0, parse1, parse2, parse3, parse4, parse5, parse6, parse7, parse8]

#guard parseCode.length == 9
#guard decide (parseRead = some parseCode)

def parseCheck (img : Array String) : Bool :=
  parseBody.check img && decide (parseRead = some parseCode)


def innerCapture : Capture := ⟨53732, 53807, "fn parse_inner(_1: &str, _2: &Config) -> Result<Expr, FrontendError> {", [
  ([], "_3 = Parser::<'_>::new(copy _1, copy _2) -> [return: bb1, unwind unreachable];"),
  (["_7 = &mut _3;"], "_6 = Parser::<'_>::parse_alt(move _7) -> [return: bb2, unwind unreachable];"),
  ([], "_5 = <Result<Expr, FrontendError> as Try>::branch(move _6) -> [return: bb3, unwind unreachable];"),
  (["_8 = discriminant(_5);"], "switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"),
  ([], "unreachable;"),
  (["_10 = move ((_5 as Continue).0: ast::Expr);", "_4 = move _10;", "_12 = &_3;"], "_11 = Parser::<'_>::peek(move _12) -> [return: bb7, unwind unreachable];"),
  (["_9 = move ((_5 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _9) -> [return: bb23, unwind unreachable];"),
  (["_13 = discriminant(_11);"], "switchInt(move _13) -> [1: bb8, 0: bb17, otherwise: bb4];"),
  (["_14 = copy (((_11 as Some).0: (usize, char)).0: usize);", "_15 = copy (((_11 as Some).0: (usize, char)).1: char);", "_21 = &_15;", "_20 = (move _21,);", "_36 = no_retag copy (_20.0: &char);"], "_23 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _36) -> [return: bb9, unwind unreachable];"),
  (["_22 = [move _23];", "_24 = const b\"\\x15unexpected character \\xc0\\x00\";", "_25 = &_22;"], "_19 = Arguments::<'_>::new::<24, 1>(move _24, copy _25) -> [return: bb10, unwind unreachable];"),
  ([], "_18 = format(move _19) -> [return: bb11, unwind unreachable];"),
  ([], "_17 = must_use::<std::string::String>(move _18) -> [return: bb12, unwind unreachable];"),
  ([], "_28 = char::methods::<impl char>::len_utf8(copy _15) -> [return: bb13, unwind unreachable];"),
  (["_29 = AddWithOverflow(copy _14, copy _28);"], "assert(!move (_29.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _14, move _28) -> [success: bb14, unwind unreachable];"),
  (["_27 = move (_29.0: usize);"], "_26 = Span::new(copy _14, move _27) -> [return: bb15, unwind unreachable];"),
  ([], "_16 = FrontendError::syntax::<std::string::String>(move _17, move _26) -> [return: bb16, unwind unreachable];"),
  (["_0 = Result::<Expr, FrontendError>::Err(move _16);"], "goto -> bb22;"),
  (["_32 = &_4;"], "_31 = validate_anchors(copy _32) -> [return: bb18, unwind unreachable];"),
  ([], "_30 = <Result<(), FrontendError> as Try>::branch(move _31) -> [return: bb19, unwind unreachable];"),
  (["_33 = discriminant(_30);"], "switchInt(move _33) -> [0: bb20, 1: bb21, otherwise: bb4];"),
  (["_35 = move _4;", "_0 = Result::<Expr, FrontendError>::Ok(move _35);"], "drop(_3) -> [return: bb24, unwind unreachable];"),
  (["_34 = move ((_30 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _34) -> [return: bb22, unwind unreachable];"),
  ([], "drop(_4) -> [return: bb23, unwind unreachable];"),
  ([], "drop(_3) -> [return: bb24, unwind unreachable];"),
  ([], "return;")]⟩

def innerHeader : Array String := #["    debug pattern => _1;", "    debug config => _2;", "    let mut _0: std::result::Result<ast::Expr, parser::FrontendError>;", "    let mut _3: parser::Parser<'_>;", "    let mut _5: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, ast::Expr>;", "    let mut _6: std::result::Result<ast::Expr, parser::FrontendError>;", "    let mut _7: &mut parser::Parser<'_>;", "    let mut _8: isize;", "    let mut _11: std::option::Option<(usize, char)>;", "    let mut _12: &parser::Parser<'_>;", "    let mut _13: isize;", "    let mut _16: parser::FrontendError;", "    let mut _17: std::string::String;", "    let mut _18: std::string::String;", "    let mut _19: std::fmt::Arguments<'_>;", "    let mut _21: &char;", "    let mut _23: core::fmt::rt::Argument<'_>;", "    let mut _24: &[u8; 24];", "    let _25: &[core::fmt::rt::Argument<'_>; 1];", "    let mut _26: ast::Span;", "    let mut _27: usize;", "    let mut _28: usize;", "    let mut _29: (usize, bool);", "    let mut _30: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>>;", "    let mut _31: std::result::Result<(), parser::FrontendError>;", "    let _32: &ast::Expr;", "    let mut _33: isize;", "    let mut _35: ast::Expr;", "    let mut _36: &char;", "    scope 1 {", "        debug parser => _3;", "        let _4: ast::Expr;", "        let _9: std::result::Result<!, parser::FrontendError>;", "        let _10: ast::Expr;", "        scope 2 {", "            debug expr => _4;", "            let _34: std::result::Result<!, parser::FrontendError>;", "            scope 7 {", "                debug offset => _14;", "                debug ch => _15;", "                let _14: usize;", "                let _15: char;", "                let _20: (&char,);", "                scope 8 {", "                    debug args => _20;", "                    let _22: [core::fmt::rt::Argument<'_>; 1];", "                    scope 9 {", "                        debug args => _22;", "                    }", "                }", "            }", "            scope 10 {", "                debug residual => _34;", "                scope 11 {", "                }", "            }", "            scope 12 {", "                debug val => const ();", "                scope 13 {", "                }", "            }", "        }", "        scope 3 {", "            debug residual => _9;", "            scope 4 {", "            }", "        }", "        scope 5 {", "            debug val => _10;", "            scope 6 {", "            }", "        }", "    }", ""]

def innerTypes : List (Nat × String) := [(0, "std::result::Result<ast::Expr, parser::FrontendError>"), (3, "parser::Parser<'_>"), (5, "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, ast::Expr>"), (6, "std::result::Result<ast::Expr, parser::FrontendError>"), (7, "&mut parser::Parser<'_>"), (8, "isize"), (11, "std::option::Option<(usize, char)>"), (12, "&parser::Parser<'_>"), (13, "isize"), (16, "parser::FrontendError"), (17, "std::string::String"), (18, "std::string::String"), (19, "std::fmt::Arguments<'_>"), (21, "&char"), (23, "core::fmt::rt::Argument<'_>"), (24, "&[u8; 24]"), (25, "&[core::fmt::rt::Argument<'_>; 1]"), (26, "ast::Span"), (27, "usize"), (28, "usize"), (29, "(usize, bool)"), (30, "std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>>"), (31, "std::result::Result<(), parser::FrontendError>"), (32, "&ast::Expr"), (33, "isize"), (35, "ast::Expr"), (36, "&char"), (4, "ast::Expr"), (9, "std::result::Result<!, parser::FrontendError>"), (10, "ast::Expr"), (34, "std::result::Result<!, parser::FrontendError>"), (14, "usize"), (15, "char"), (20, "(&char,)"), (22, "[core::fmt::rt::Argument<'_>; 1]")]

def innerBody : Body := ⟨innerCapture, innerHeader, innerTypes⟩

def innerRead := innerBody.lower

def inner0 : Code := ⟨[],
   End.call
             ⟨3, []⟩
             "Parser::<'_>::new"
             [Arg.at ⟨1, []⟩, Arg.at ⟨2, []⟩]
             1⟩

def inner1 : Code := ⟨[(⟨7, []⟩, Rhs.ref ⟨3, []⟩)],
   End.call
             ⟨6, []⟩
             "Parser::<'_>::parse_alt"
             [Arg.at ⟨7, []⟩]
             2⟩

def inner2 : Code := ⟨[],
   End.call
             ⟨5, []⟩
             "<Result<Expr, FrontendError> as Try>::branch"
             [Arg.at ⟨6, []⟩]
             3⟩

def inner3 : Code := ⟨[(⟨8, []⟩, Rhs.disc ⟨5, []⟩)],
   End.switch
             (Arg.at ⟨8, []⟩)
             [(0, 5), (1, 6)]
             (some 4)⟩

def inner4 : Code := ⟨[], End.stop⟩

def inner5 : Code := ⟨[(⟨10, []⟩,
             Rhs.use
               (Arg.at
                 ⟨5, [Step.variant "Continue", Step.field 0]⟩)),
            (⟨4, []⟩,
             Rhs.use (Arg.at ⟨10, []⟩)),
            (⟨12, []⟩, Rhs.ref ⟨3, []⟩)],
   End.call
             ⟨11, []⟩
             "Parser::<'_>::peek"
             [Arg.at ⟨12, []⟩]
             7⟩

def inner6 : Code := ⟨[(⟨9, []⟩,
             Rhs.use
               (Arg.at
                 ⟨5, [Step.variant "Break", Step.field 0]⟩))],
   End.call
             ⟨0, []⟩
             "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"
             [Arg.at ⟨9, []⟩]
             23⟩

def inner7 : Code := ⟨[(⟨13, []⟩, Rhs.disc ⟨11, []⟩)],
   End.switch
             (Arg.at ⟨13, []⟩)
             [(1, 8), (0, 17)]
             (some 4)⟩

def inner8 : Code := ⟨[(⟨14, []⟩,
             Rhs.use
               (Arg.at
                 ⟨11, [Step.variant "Some",
                            Step.field 0,
                            Step.field 0]⟩)),
            (⟨15, []⟩,
             Rhs.use
               (Arg.at
                 ⟨11, [Step.variant "Some",
                            Step.field 0,
                            Step.field 1]⟩)),
            (⟨21, []⟩, Rhs.ref ⟨15, []⟩),
            (⟨20, []⟩,
             Rhs.make "," [Arg.at ⟨21, []⟩]),
            (⟨36, []⟩,
             Rhs.use
               (Arg.at ⟨20, [Step.field 0]⟩))],
   End.call
             ⟨23, []⟩
             "core::fmt::rt::Argument::<'_>::new_debug::<char>"
             [Arg.at ⟨36, []⟩]
             9⟩

def inner9 : Code := ⟨[(⟨22, []⟩,
             Rhs.make "[]" [Arg.at ⟨23, []⟩]),
            (⟨24, []⟩,
             Rhs.use (Arg.str "b\"\\x15unexpected character \\xc0\\x00")),
            (⟨25, []⟩, Rhs.ref ⟨22, []⟩)],
   End.call
             ⟨19, []⟩
             "Arguments::<'_>::new::<24, 1>"
             [Arg.at ⟨24, []⟩,
              Arg.at ⟨25, []⟩]
             10⟩

def inner10 : Code := ⟨[],
   End.call
             ⟨18, []⟩
             "format"
             [Arg.at ⟨19, []⟩]
             11⟩

def inner11 : Code := ⟨[],
   End.call
             ⟨17, []⟩
             "must_use::<std::string::String>"
             [Arg.at ⟨18, []⟩]
             12⟩

def inner12 : Code := ⟨[],
   End.call
             ⟨28, []⟩
             "char::methods::<impl char>::len_utf8"
             [Arg.at ⟨15, []⟩]
             13⟩

def inner13 : Code := ⟨[(⟨29, []⟩,
             Rhs.wordOp
               "AddWithOverflow"
               64
               (Arg.at ⟨14, []⟩)
               (Arg.at ⟨28, []⟩))],
   End.check
             false
             (Arg.at ⟨29, [Step.field 1]⟩)
             14⟩

def inner14 : Code := ⟨[(⟨27, []⟩,
             Rhs.use
               (Arg.at ⟨29, [Step.field 0]⟩))],
   End.call
             ⟨26, []⟩
             "Span::new"
             [Arg.at ⟨14, []⟩,
              Arg.at ⟨27, []⟩]
             15⟩

def inner15 : Code := ⟨[],
   End.call
             ⟨16, []⟩
             "FrontendError::syntax::<std::string::String>"
             [Arg.at ⟨17, []⟩,
              Arg.at ⟨26, []⟩]
             16⟩

def inner16 : Code := ⟨[(⟨0, []⟩,
             Rhs.make "Err" [Arg.at ⟨16, []⟩])],
   End.goto 22⟩

def inner17 : Code := ⟨[(⟨32, []⟩, Rhs.ref ⟨4, []⟩)],
   End.call
             ⟨31, []⟩
             "validate_anchors"
             [Arg.at ⟨32, []⟩]
             18⟩

def inner18 : Code := ⟨[],
   End.call
             ⟨30, []⟩
             "<Result<(), FrontendError> as Try>::branch"
             [Arg.at ⟨31, []⟩]
             19⟩

def inner19 : Code := ⟨[(⟨33, []⟩, Rhs.disc ⟨30, []⟩)],
   End.switch
             (Arg.at ⟨33, []⟩)
             [(0, 20), (1, 21)]
             (some 4)⟩

def inner20 : Code := ⟨[(⟨35, []⟩,
             Rhs.use (Arg.at ⟨4, []⟩)),
            (⟨0, []⟩,
             Rhs.make "Ok" [Arg.at ⟨35, []⟩])],
   End.drop ⟨3, []⟩ 24⟩

def inner21 : Code := ⟨[(⟨34, []⟩,
             Rhs.use
               (Arg.at
                 ⟨30, [Step.variant "Break", Step.field 0]⟩))],
   End.call
             ⟨0, []⟩
             "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"
             [Arg.at ⟨34, []⟩]
             22⟩

def inner22 : Code := ⟨[], End.drop ⟨4, []⟩ 23⟩

def inner23 : Code := ⟨[], End.drop ⟨3, []⟩ 24⟩

def inner24 : Code := ⟨[], End.ret⟩

def innerCode : List Code := [inner0, inner1, inner2, inner3, inner4, inner5, inner6, inner7, inner8, inner9, inner10, inner11, inner12, inner13, inner14, inner15, inner16, inner17, inner18, inner19, inner20, inner21, inner22, inner23, inner24]

#guard innerCode.length == 25
#guard decide (innerRead = some innerCode)

def innerCheck (img : Array String) : Bool :=
  innerBody.check img && decide (innerRead = some innerCode)


end RegexRel.OneReader.ParserOuter
