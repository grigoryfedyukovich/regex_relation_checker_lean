module

public import RegexRel.SourceMatch.Trust.RepeatGuard10

/-! Instruction schemas for the normal-return repeat caller. Library calls
are interpreted where their operands enter the caller, including the three
number/option residuals. The schemas for diagnostic formatting include the
capture/projection chain and normal return edges. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatCode11

open PublicPin (Body Block)
open RepeatGuard10 (Switch assignment enclosed localNumber readSwitch)

def matchesBlock (b : Body) (pc : Nat) (expected : Block) : Bool :=
  (b.blocks[pc]?).any fun block =>
    block.statements == expected.statements && block.terminator == expected.terminator

def matchesBlocks (b : Body) (blocks : List (Nat × Block)) : Bool :=
  blocks.all fun (pc, spec) => matchesBlock b pc spec

def copyRegister (line : String) (dest : Nat) : Option Nat := do
  let (reg, expression) ← assignment line
  guard (reg == dest)
  let ["copy", source] := expression.splitOn " " | none
  let [source, ""] := source.splitOn ";" | none
  localNumber source

def someRegister (line : String) (dest : Nat) : Option Nat := do
  let (reg, expression) ← assignment line
  guard (reg == dest)
  localNumber (← enclosed expression "std::option::Option::<usize>::Some(copy " ");")

def charSwitch (term operand : String) : Option Switch := do
  let arms ← enclosed term ("switchInt(copy " ++ operand ++ ") -> [") "];"
  readSwitch ("switchInt(move _0) -> [" ++ arms ++ "];") 0

def boolSwitch (term : String) (reg : Nat) : Option Switch := do
  let arms ← enclosed term ("switchInt(move _" ++ toString reg ++ ") -> [") "];"
  let [last, fallback] := arms.splitOn ", otherwise: bb" | none
  let [tag, target] := last.splitOn ": bb" | none
  return ⟨[(← tag.toNat?, ← target.toNat?)], ← fallback.toNat?⟩

def fieldIndex (line : String) (dest tuple : Nat) (ty : String) : Option Nat := do
  let (reg, expression) ← assignment line
  guard (reg == dest)
  let field ← enclosed expression ("copy (_" ++ toString tuple ++ ".") (": " ++ ty ++ ");")
  field.toNat?

inductive CharTest where
  | eq | ne
  deriving DecidableEq, Repr

def CharTest.eval (op : CharTest) (a b : Char) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b

def readCharTest (line : String) : Option (CharTest × Char) := do
  let (dest, expr) ← assignment line
  guard (dest == 59)
  let [op, rest] := expr.splitOn "(" | none
  let op ← match op with | "Eq" => some CharTest.eq | "Ne" => some CharTest.ne | _ => none
  let [ch] := (← enclosed rest "copy _50, const '" "');").toList | none
  return (op, ch)

structure Brace where
  openingField : Nat
  lowerNumber : Switch
  required : Switch
  lowerSource : Nat
  look : Switch
  delimiter : Switch
  exactUpperSource : Nat
  upperNumber : Switch
  upperSource : Nat
  closingEntry : Switch
  closingField : Nat
  closingTest : CharTest
  closingChar : Char
  closing : Switch
  deriving DecidableEq, Repr

def Brace.canonical : Brace :=
  ⟨0, ⟨[(0,6),(1,7)],5⟩, ⟨[(0,10),(1,11)],5⟩, 19, ⟨[(0,14),(1,13)],5⟩,
    ⟨[(125,17),(44,16)],15⟩, 6, ⟨[(0,21),(1,22)],5⟩, 29, ⟨[(0,38),(1,39)],5⟩,
    0, .ne, '}', ⟨[(0,49)],40⟩⟩

/-- Decode the projections, copies, constructors, and control transfers
which produce the inputs of the bb49 guard. Validate the other instructions
of each straight-line operation before assigning it semantics. -/
def readBrace (b : Body) : Option Brace := do
  guard (b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier(_1: &mut Parser<'_>) -> Result<(usize, std::option::Option<usize>, usize), FrontendError> {"###)
  guard (b.blocks.length == 78 && matchesBlocks b [
    (0, ⟨[], r###"_4 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###⟩),
    (1, ⟨[r###"_5 = const "opening brace";"###], r###"_3 = std::option::Option::<(usize, char)>::expect(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩),
    (3, ⟨[], r###"_9 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _10) -> [return: bb4, unwind unreachable];"###⟩),
    (5, ⟨[], r###"unreachable;"###⟩),
    (6, ⟨[r###"_13 = copy ((_9 as Continue).0: std::option::Option<usize>);"###, r###"_15 = &_2;"###, r###"_16 = &(*_1);"###, r###"_14 = {closure@src/parser.rs:200:51: 200:53} { start: move _15, self: move _16 };"###], r###"_8 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>(copy _13, move _14) -> [return: bb8, unwind unreachable];"###⟩),
    (7, ⟨[r###"_12 = move ((_9 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb77, unwind unreachable];"###⟩),
    (8, ⟨[], r###"_7 = <Result<usize, FrontendError> as Try>::branch(move _8) -> [return: bb9, unwind unreachable];"###⟩),
    (11, ⟨[r###"_18 = move ((_7 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _18) -> [return: bb77, unwind unreachable];"###⟩),
    (14, ⟨[r###"_119 = no_retag copy ((*_1).0: &str);"###], r###"_48 = core::str::<impl str>::len(copy _119) -> [return: bb31, unwind unreachable];"###⟩),
    (15, ⟨[r###"_30 = copy (((_21 as Some).0: (usize, char)).0: usize);"###, r###"_31 = copy (((_21 as Some).0: (usize, char)).1: char);"###, r###"_37 = &_31;"###, r###"_36 = (move _37,);"###, r###"_120 = no_retag copy (_36.0: &char);"###], r###"_39 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _120) -> [return: bb23, unwind unreachable];"###⟩),
    (16, ⟨[], r###"_24 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"###⟩),
    (18, ⟨[], r###"_26 = Parser::<'_>::parse_number(copy _1) -> [return: bb19, unwind unreachable];"###⟩),
    (19, ⟨[], r###"_25 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _26) -> [return: bb20, unwind unreachable];"###⟩),
    (22, ⟨[r###"_28 = move ((_25 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _28) -> [return: bb77, unwind unreachable];"###⟩),
    (23, ⟨[r###"_38 = [move _39];"###, r###"_40 = const b"\x1bexpected \',\' or \'}\', found \xc0\x00";"###, r###"_41 = &_38;"###], r###"_35 = Arguments::<'_>::new::<30, 1>(move _40, copy _41) -> [return: bb24, unwind unreachable];"###⟩),
    (24, ⟨[], r###"_34 = format(move _35) -> [return: bb25, unwind unreachable];"###⟩),
    (25, ⟨[], r###"_33 = must_use::<std::string::String>(move _34) -> [return: bb26, unwind unreachable];"###⟩),
    (26, ⟨[], r###"_44 = char::methods::<impl char>::len_utf8(copy _31) -> [return: bb27, unwind unreachable];"###⟩),
    (27, ⟨[r###"_45 = AddWithOverflow(copy _30, copy _44);"###], r###"assert(!move (_45.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _30, move _44) -> [success: bb28, unwind unreachable];"###⟩),
    (28, ⟨[r###"_43 = move (_45.0: usize);"###], r###"_42 = Span::new(copy _30, move _43) -> [return: bb29, unwind unreachable];"###⟩),
    (29, ⟨[], r###"_32 = FrontendError::syntax::<std::string::String>(move _33, move _42) -> [return: bb30, unwind unreachable];"###⟩),
    (30, ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _32);"###], r###"goto -> bb77;"###⟩),
    (31, ⟨[], r###"_47 = Span::new(copy _2, move _48) -> [return: bb32, unwind unreachable];"###⟩),
    (32, ⟨[], r###"_46 = FrontendError::syntax::<&str>(const "unterminated repetition", move _47) -> [return: bb33, unwind unreachable];"###⟩),
    (33, ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _46);"###], r###"goto -> bb77;"###⟩),
    (34, ⟨[], r###"_53 = Parser::<'_>::bump(copy _1) -> [return: bb35, unwind unreachable];"###⟩),
    (35, ⟨[r###"_55 = &_2;"###, r###"_121 = no_retag copy ((*_1).0: &str);"###, r###"_54 = {closure@src/parser.rs:228:58: 228:60} { start: move _55, self__input: copy _121 };"###], r###"_52 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>(move _53, move _54) -> [return: bb36, unwind unreachable];"###⟩),
    (36, ⟨[], r###"_51 = <Result<(usize, char), FrontendError> as Try>::branch(move _52) -> [return: bb37, unwind unreachable];"###⟩),
    (39, ⟨[r###"_57 = move ((_51 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb77, unwind unreachable];"###⟩),
    (40, ⟨[r###"_65 = &_50;"###, r###"_64 = (move _65,);"###, r###"_122 = no_retag copy (_64.0: &char);"###], r###"_67 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _122) -> [return: bb41, unwind unreachable];"###⟩),
    (41, ⟨[r###"_66 = [move _67];"###, r###"_68 = const b"\x14expected \'}\', found \xc0\x00";"###, r###"_69 = &_66;"###], r###"_63 = Arguments::<'_>::new::<23, 1>(move _68, copy _69) -> [return: bb42, unwind unreachable];"###⟩),
    (42, ⟨[], r###"_62 = format(move _63) -> [return: bb43, unwind unreachable];"###⟩),
    (43, ⟨[], r###"_61 = must_use::<std::string::String>(move _62) -> [return: bb44, unwind unreachable];"###⟩),
    (44, ⟨[], r###"_72 = char::methods::<impl char>::len_utf8(copy _50) -> [return: bb45, unwind unreachable];"###⟩),
    (45, ⟨[r###"_73 = AddWithOverflow(copy _49, copy _72);"###], r###"assert(!move (_73.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, move _72) -> [success: bb46, unwind unreachable];"###⟩),
    (46, ⟨[r###"_71 = move (_73.0: usize);"###], r###"_70 = Span::new(copy _49, move _71) -> [return: bb47, unwind unreachable];"###⟩),
    (47, ⟨[], r###"_60 = FrontendError::syntax::<std::string::String>(move _61, move _70) -> [return: bb48, unwind unreachable];"###⟩),
    (48, ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _60);"###], r###"goto -> bb77;"###⟩)])
  let start ← b.blocks[2]?
  let [projectStart] := start.statements | none
  guard (start.terminator == "_10 = Parser::<'_>::parse_number(copy _1) -> [return: bb3, unwind unreachable];")
  let minimum ← b.blocks[4]?
  guard (minimum.statements == ["_11 = discriminant(_9);"])
  let required ← b.blocks[9]?
  guard (required.statements == ["_17 = discriminant(_7);"])
  let lower ← b.blocks[10]?
  let [projectLower, copyLower, self] := lower.statements | none
  guard (projectLower == "_19 = copy ((_7 as Continue).0: usize);" && self == "_22 = &(*_1);" &&
    lower.terminator == "_21 = Parser::<'_>::peek(move _22) -> [return: bb12, unwind unreachable];")
  let look ← b.blocks[12]?
  guard (look.statements == ["_23 = discriminant(_21);"])
  let delim ← b.blocks[13]?
  guard (delim.statements.isEmpty)
  let exactCount ← b.blocks[17]?
  let [upperFromLower] := exactCount.statements | none
  guard (exactCount.terminator == "goto -> bb34;")
  let maximum ← b.blocks[20]?
  guard (maximum.statements == ["_27 = discriminant(_25);"])
  let upper ← b.blocks[21]?
  let [projectUpper, copyUpper] := upper.statements | none
  guard (projectUpper == "_29 = copy ((_25 as Continue).0: std::option::Option<usize>);" &&
    upper.terminator == "goto -> bb34;")
  let popped ← b.blocks[37]?
  guard (popped.statements == ["_56 = discriminant(_51);"])
  let closing ← b.blocks[38]?
  let [projectPair, projectByte, projectChar, compare] := closing.statements | none
  guard (projectPair == "_58 = copy ((_51 as Continue).0: (usize, char));" &&
    projectChar == "_50 = copy (_58.1: char);")
  let (test, character) ← readCharTest compare
  return ⟨← fieldIndex projectStart 2 3 "usize",
    ← readSwitch minimum.terminator 11, ← readSwitch required.terminator 17,
    ← copyRegister copyLower 6, ← readSwitch look.terminator 23,
    ← charSwitch delim.terminator "(((_21 as Some).0: (usize, char)).1: char)",
    ← someRegister upperFromLower 20, ← readSwitch maximum.terminator 27, ← copyRegister copyUpper 20,
    ← readSwitch popped.terminator 56, ← fieldIndex projectByte 49 58 "usize", test, character,
    ← boolSwitch closing.terminator 59⟩

structure Consumer where
  look : Switch
  dispatch : Switch
  returned : Switch
  successTuple : Nat
  lowerField : Nat
  upperField : Nat
  endField : Nat
  deriving DecidableEq, Repr

def Consumer.canonical : Consumer :=
  ⟨⟨[(1,7),(0,8)],3⟩, ⟨[(42,13),(43,12),(63,11),(123,10)],9⟩,
    ⟨[(0,22),(1,23)],3⟩, 34, 0, 1, 2⟩

/-- Match the parse_repeat call, success tuple projections, residual
return and continuation through the suffix checks and repeat constructor. -/
def readConsumer (b : Body) : Option Consumer := do
  guard (b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_repeat(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"###)
  guard (b.blocks.length == 62 && matchesBlocks b [
    (0, ⟨[r###"_88 = const false;"###], r###"_4 = Parser::<'_>::parse_atom(copy _1) -> [return: bb1, unwind unreachable];"###⟩),
    (1, ⟨[], r###"_3 = <Result<Expr, FrontendError> as Try>::branch(move _4) -> [return: bb2, unwind unreachable];"###⟩),
    (2, ⟨[r###"_5 = discriminant(_3);"###], r###"switchInt(move _5) -> [0: bb4, 1: bb5, otherwise: bb3];"###⟩),
    (3, ⟨[], r###"unreachable;"###⟩),
    (4, ⟨[r###"_7 = move ((_3 as Continue).0: ast::Expr);"###, r###"_88 = const true;"###, r###"_2 = move _7;"###, r###"_12 = &(*_1);"###], r###"_11 = Parser::<'_>::peek(move _12) -> [return: bb6, unwind unreachable];"###⟩),
    (5, ⟨[r###"_6 = move ((_3 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _6) -> [return: bb58, unwind unreachable];"###⟩),
    (8, ⟨[r###"_88 = const false;"###, r###"_8 = move _2;"###, r###"_0 = Result::<Expr, FrontendError>::Ok(move _8);"###], r###"goto -> bb61;"###⟩),
    (9, ⟨[r###"_88 = const false;"###, r###"_35 = move _2;"###, r###"_0 = Result::<Expr, FrontendError>::Ok(move _35);"###], r###"goto -> bb61;"###⟩),
    (10, ⟨[], r###"_31 = Parser::<'_>::parse_braced_quantifier(copy _1) -> [return: bb20, unwind unreachable];"###⟩),
    (11, ⟨[], r###"_26 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"###⟩),
    (12, ⟨[], r###"_22 = Parser::<'_>::bump(copy _1) -> [return: bb16, unwind unreachable];"###⟩),
    (13, ⟨[], r###"_18 = Parser::<'_>::bump(copy _1) -> [return: bb14, unwind unreachable];"###⟩),
    (14, ⟨[r###"_19 = std::option::Option::<usize>::None;"###, r###"_21 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb15, unwind unreachable];"###⟩),
    (15, ⟨[r###"_20 = move (_21.0: usize);"###, r###"_17 = (const 0_usize, move _19, move _20);"###], r###"goto -> bb24;"###⟩),
    (16, ⟨[r###"_23 = std::option::Option::<usize>::None;"###, r###"_25 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩),
    (17, ⟨[r###"_24 = move (_25.0: usize);"###, r###"_17 = (const 1_usize, move _23, move _24);"###], r###"goto -> bb24;"###⟩),
    (18, ⟨[r###"_27 = std::option::Option::<usize>::Some(const 1_usize);"###, r###"_29 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_29.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb19, unwind unreachable];"###⟩),
    (19, ⟨[r###"_28 = move (_29.0: usize);"###, r###"_17 = (const 0_usize, move _27, move _28);"###], r###"goto -> bb24;"###⟩),
    (20, ⟨[], r###"_30 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch(move _31) -> [return: bb21, unwind unreachable];"###⟩),
    (23, ⟨[r###"_33 = move ((_30 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _33) -> [return: bb61, unwind unreachable];"###⟩),
    (25, ⟨[r###"_38 = discriminant(_36);"###], r###"switchInt(move _38) -> [1: bb26, 0: bb36, otherwise: bb3];"###⟩),
    (26, ⟨[], r###"switchInt(copy (((_36 as Some).0: (usize, char)).1: char)) -> [63: bb27, 43: bb27, otherwise: bb36];"###⟩),
    (27, ⟨[r###"_39 = copy (((_36 as Some).0: (usize, char)).0: usize);"###, r###"_40 = copy (((_36 as Some).0: (usize, char)).1: char);"###, r###"_47 = &_40;"###, r###"_46 = (move _47,);"###, r###"_86 = no_retag copy (_46.0: &char);"###], r###"_49 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _86) -> [return: bb28, unwind unreachable];"###⟩),
    (28, ⟨[r###"_48 = [move _49];"###, r###"_50 = const b"%lazy or possessive quantifier suffix \xc0\x11 is not supported\x00";"###, r###"_51 = &_48;"###], r###"_45 = Arguments::<'_>::new::<58, 1>(move _50, copy _51) -> [return: bb29, unwind unreachable];"###⟩),
    (29, ⟨[], r###"_44 = format(move _45) -> [return: bb30, unwind unreachable];"###⟩),
    (30, ⟨[], r###"_43 = must_use::<std::string::String>(move _44) -> [return: bb31, unwind unreachable];"###⟩),
    (31, ⟨[r###"_54 = AddWithOverflow(copy _39, const 1_usize);"###], r###"assert(!move (_54.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _39, const 1_usize) -> [success: bb32, unwind unreachable];"###⟩),
    (32, ⟨[r###"_53 = move (_54.0: usize);"###], r###"_52 = Span::new(copy _39, move _53) -> [return: bb33, unwind unreachable];"###⟩),
    (33, ⟨[], r###"_42 = FrontendError::unsupported::<std::string::String>(move _43, move _52) -> [return: bb34, unwind unreachable];"###⟩),
    (34, ⟨[], r###"_41 = FrontendError::with_hint::<&str>(move _42, const "remove the suffix; language relations ignore backtracking preference") -> [return: bb35, unwind unreachable];"###⟩),
    (35, ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _41);"###], r###"goto -> bb61;"###⟩),
    (36, ⟨[r###"_57 = &(*_1);"###], r###"_56 = Parser::<'_>::peek(move _57) -> [return: bb37, unwind unreachable];"###⟩),
    (37, ⟨[r###"_58 = discriminant(_56);"###], r###"switchInt(move _58) -> [1: bb39, 0: bb38, otherwise: bb3];"###⟩),
    (38, ⟨[r###"_55 = const false;"###], r###"goto -> bb41;"###⟩),
    (39, ⟨[], r###"switchInt(copy (((_56 as Some).0: (usize, char)).1: char)) -> [42: bb40, 43: bb40, 63: bb40, 123: bb40, otherwise: bb38];"###⟩),
    (40, ⟨[r###"_55 = const true;"###], r###"goto -> bb41;"###⟩),
    (41, ⟨[], r###"switchInt(move _55) -> [0: bb53, otherwise: bb42];"###⟩),
    (42, ⟨[r###"_63 = &(*_1);"###], r###"_62 = Parser::<'_>::peek(move _63) -> [return: bb43, unwind unreachable];"###⟩),
    (43, ⟨[r###"_64 = const "checked above";"###], r###"_61 = std::option::Option::<(usize, char)>::expect(move _62, move _64) -> [return: bb44, unwind unreachable];"###⟩),
    (44, ⟨[r###"_59 = copy (_61.0: usize);"###, r###"_60 = copy (_61.1: char);"###, r###"_70 = &_60;"###, r###"_69 = (move _70,);"###, r###"_87 = no_retag copy (_69.0: &char);"###], r###"_72 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _87) -> [return: bb45, unwind unreachable];"###⟩),
    (45, ⟨[r###"_71 = [move _72];"###, r###"_73 = const b",multiple quantifiers are not allowed; found \xc0\x00";"###, r###"_74 = &_71;"###], r###"_68 = Arguments::<'_>::new::<47, 1>(move _73, copy _74) -> [return: bb46, unwind unreachable];"###⟩),
    (46, ⟨[], r###"_67 = format(move _68) -> [return: bb47, unwind unreachable];"###⟩),
    (47, ⟨[], r###"_66 = must_use::<std::string::String>(move _67) -> [return: bb48, unwind unreachable];"###⟩),
    (48, ⟨[], r###"_77 = char::methods::<impl char>::len_utf8(copy _60) -> [return: bb49, unwind unreachable];"###⟩),
    (49, ⟨[r###"_78 = AddWithOverflow(copy _59, copy _77);"###], r###"assert(!move (_78.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _59, move _77) -> [success: bb50, unwind unreachable];"###⟩),
    (50, ⟨[r###"_76 = move (_78.0: usize);"###], r###"_75 = Span::new(copy _59, move _76) -> [return: bb51, unwind unreachable];"###⟩),
    (51, ⟨[], r###"_65 = FrontendError::syntax::<std::string::String>(move _66, move _75) -> [return: bb52, unwind unreachable];"###⟩),
    (52, ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _65);"###], r###"goto -> bb61;"###⟩),
    (53, ⟨[r###"_80 = copy (_2.1: ast::Span);"###], r###"_81 = Span::new(copy _9, copy _16) -> [return: bb54, unwind unreachable];"###⟩),
    (54, ⟨[], r###"_79 = Span::join(move _80, move _81) -> [return: bb55, unwind unreachable];"###⟩),
    (55, ⟨[r###"_88 = const false;"###, r###"_85 = move _2;"###], r###"_84 = Box::<Expr>::new(move _85) -> [return: bb56, unwind unreachable];"###⟩),
    (56, ⟨[r###"_83 = ExprKind::Repeat { expr: move _84, min: copy _14, max: copy _15 };"###], r###"_82 = Expr::new(move _83, copy _79) -> [return: bb57, unwind unreachable];"###⟩),
    (57, ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _82);"###, r###"_88 = const false;"###], r###"goto -> bb59;"###⟩),
    (58, ⟨[r###"_88 = const false;"###], r###"goto -> bb59;"###⟩),
    (59, ⟨[], r###"return;"###⟩),
    (60, ⟨[], r###"drop(_2) -> [return: bb58, unwind unreachable];"###⟩),
    (61, ⟨[], r###"switchInt(copy _88) -> [0: bb58, otherwise: bb60];"###⟩)])
  let option ← b.blocks[6]?
  guard (option.statements == ["_13 = discriminant(_11);"])
  let dispatch ← b.blocks[7]?
  guard (dispatch.statements == [
    "_9 = copy (((_11 as Some).0: (usize, char)).0: usize);",
    "_10 = copy (((_11 as Some).0: (usize, char)).1: char);"])
  let branch ← b.blocks[21]?
  guard (branch.statements == ["_32 = discriminant(_30);"])
  let ok ← b.blocks[22]?
  let [projectTuple, copyTuple] := ok.statements | none
  guard (projectTuple == "_34 = copy ((_30 as Continue).0: (usize, std::option::Option<usize>, usize));" &&
    ok.terminator == "goto -> bb24;")
  let resume ← b.blocks[24]?
  let [lower, upper, stop, parserRef] := resume.statements | none
  guard (parserRef == "_37 = &(*_1);" &&
    resume.terminator == "_36 = Parser::<'_>::peek(move _37) -> [return: bb25, unwind unreachable];")
  return ⟨← readSwitch option.terminator 13, ← charSwitch dispatch.terminator "_10",
    ← readSwitch branch.terminator 32, ← copyRegister copyTuple 17,
    ← fieldIndex lower 14 17 "usize", ← fieldIndex upper 15 17 "std::option::Option<usize>",
    ← fieldIndex stop 16 17 "usize"⟩

structure Decimal where
  initial : Nat
  factor : Nat
  deriving DecidableEq, Repr

def Decimal.canonical : Decimal := ⟨0,10⟩

def Decimal.plan (d : Decimal) : MatchRelB2MirCount.CountPlan := ⟨d.initial,d.factor,','⟩

/-- Read the accumulator initialization and the factor in the
checked-multiplication call. The caller schemas check the digit radix,
branch targets, callback captures and the accumulator write. -/
def readDecimal (b : Body) : Option Decimal := do
  let init ← b.blocks[1]?
  let [zero, flag] := init.statements | none
  guard (flag == "_5 = const false;" && init.terminator == "goto -> bb2;")
  let multiply ← b.blocks[6]?
  guard (multiply.statements == ["_11 = copy ((_12 as Some).0: u32);", "_5 = const true;", "_18 = copy _4;"])
  let initial ← enclosed zero "_4 = const " "_usize;"
  let factor ← enclosed multiply.terminator
    "_17 = core::num::<impl usize>::checked_mul(move _18, const "
    "_usize) -> [return: bb7, unwind unreachable];"
  return ⟨← initial.toNat?, ← factor.toNat?⟩

/-- The projected diagnostic callbacks and decimal callee are the same
instruction sequences used by the established number semantics. -/
def checkCallee (first : Nat) (b : Body) : Bool :=
  match first with
  | 27974 =>
    b.signature == r###"fn ast::<impl at src/ast.rs:10:1: 10:10>::new(_1: usize, _2: usize) -> Span {"### &&
    b.blocks.length == 1 && matchesBlocks b [(0, ⟨[r###"_0 = Span { start: copy _1, end: copy _2 };"###], r###"return;"###⟩)]
  | 27985 =>
    b.signature == r###"fn ast::<impl at src/ast.rs:10:1: 10:10>::join(_1: Span, _2: Span) -> Span {"### &&
    b.blocks.length == 3 && matchesBlocks b [
      (0, ⟨[r###"_4 = copy (_1.0: usize);"###, r###"_5 = copy (_2.0: usize);"###], r###"_3 = <usize as Ord>::min(move _4, move _5) -> [return: bb1, unwind unreachable];"###⟩),
      (1, ⟨[r###"_7 = copy (_1.1: usize);"###, r###"_8 = copy (_2.1: usize);"###], r###"_6 = <usize as Ord>::max(move _7, move _8) -> [return: bb2, unwind unreachable];"###⟩),
      (2, ⟨[r###"_0 = Span { start: move _3, end: move _6 };"###], r###"return;"###⟩)]
  | 28317 =>
    b.signature == r###"fn ast::<impl at src/ast.rs:34:1: 34:10>::new(_1: ExprKind, _2: Span) -> Expr {"### &&
    b.blocks.length == 1 && matchesBlocks b [
      (0, ⟨[r###"_0 = Expr { kind: copy _1, span: copy _2 };"###], r###"return;"###⟩)]
  | 55812 =>
    b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier::{closure#0}(_1: {closure@src/parser.rs:200:51: 200:53}) -> FrontendError {"### &&
    b.blocks.length == 5 && matchesBlocks b [
      (0, ⟨[r###"_6 = no_retag copy (_1.0: &usize);"###, r###"_4 = copy (*_6);"###, r###"_7 = no_retag copy (_1.1: &parser::Parser<'_>);"###], r###"_5 = Parser::<'_>::current_offset(copy _7) -> [return: bb1, unwind unreachable];"###⟩),
      (1, ⟨[], r###"_3 = Span::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩),
      (2, ⟨[], r###"_2 = FrontendError::syntax::<&str>(const "expected a decimal lower bound after '{'", move _3) -> [return: bb3, unwind unreachable];"###⟩),
      (3, ⟨[], r###"_0 = FrontendError::with_hint::<&str>(move _2, const "use forms such as {2}, {2,}, or {2,5}") -> [return: bb4, unwind unreachable];"###⟩),
      (4, ⟨[], r###"return;"###⟩)]
  | 55859 =>
    b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier::{closure#1}(_1: {closure@src/parser.rs:228:58: 228:60}) -> FrontendError {"### &&
    b.blocks.length == 4 && matchesBlocks b [
      (0, ⟨[r###"_5 = no_retag copy (_1.0: &usize);"###, r###"_3 = copy (*_5);"###, r###"_6 = no_retag copy (_1.1: &str);"###], r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"###⟩),
      (1, ⟨[], r###"_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"###⟩),
      (2, ⟨[], r###"_0 = FrontendError::syntax::<&str>(const "unterminated repetition", move _2) -> [return: bb3, unwind unreachable];"###⟩),
      (3, ⟨[], r###"return;"###⟩)]
  | 55894 =>
    b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number(_1: &mut Parser<'_>) -> Result<std::option::Option<usize>, FrontendError> {"### &&
    b.blocks.length == 17 && matchesBlocks b [
      (0, ⟨[r###"_3 = &(*_1);"###], r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###⟩),
      (2, ⟨[r###"_7 = &(*_1);"###], r###"_6 = Parser::<'_>::peek(move _7) -> [return: bb3, unwind unreachable];"###⟩),
      (3, ⟨[r###"_8 = discriminant(_6);"###], r###"switchInt(move _8) -> [1: bb4, 0: bb14, otherwise: bb11];"###⟩),
      (4, ⟨[r###"_9 = copy (((_6 as Some).0: (usize, char)).0: usize);"###, r###"_10 = copy (((_6 as Some).0: (usize, char)).1: char);"###], r###"_12 = char::methods::<impl char>::to_digit(copy _10, const 10_u32) -> [return: bb5, unwind unreachable];"###⟩),
      (5, ⟨[r###"_13 = discriminant(_12);"###], r###"switchInt(move _13) -> [1: bb6, 0: bb14, otherwise: bb11];"###⟩),
      (7, ⟨[r###"_20 = &_11;"###, r###"_19 = {closure@src/parser.rs:281:27: 281:34} { digit: move _20 };"###], r###"_16 = std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>(move _17, move _19) -> [return: bb8, unwind unreachable];"###⟩),
      (8, ⟨[r###"_22 = &_2;"###, r###"_23 = &_9;"###, r###"_24 = &_10;"###, r###"_21 = {closure@src/parser.rs:282:29: 282:31} { start: move _22, offset: move _23, ch: move _24 };"###], r###"_15 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>(move _16, move _21) -> [return: bb9, unwind unreachable];"###⟩),
      (9, ⟨[], r###"_14 = <Result<usize, FrontendError> as Try>::branch(move _15) -> [return: bb10, unwind unreachable];"###⟩),
      (10, ⟨[r###"_25 = discriminant(_14);"###], r###"switchInt(move _25) -> [0: bb12, 1: bb13, otherwise: bb11];"###⟩),
      (11, ⟨[], r###"unreachable;"###⟩),
      (12, ⟨[r###"_27 = copy ((_14 as Continue).0: usize);"###, r###"_4 = copy _27;"###], r###"_28 = Parser::<'_>::bump(copy _1) -> [return: bb2, unwind unreachable];"###⟩),
      (13, ⟨[r###"_26 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _26) -> [return: bb16, unwind unreachable];"###⟩),
      (14, ⟨[r###"_30 = copy _5;"###, r###"_31 = copy _4;"###], r###"_29 = core::bool::<impl bool>::then_some::<usize>(move _30, move _31) -> [return: bb15, unwind unreachable];"###⟩),
      (15, ⟨[r###"_0 = Result::<std::option::Option<usize>, FrontendError>::Ok(move _29);"###], r###"goto -> bb16;"###⟩),
      (16, ⟨[], r###"return;"###⟩)]
  | 56047 =>
    b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#0}(_1: {closure@src/parser.rs:281:27: 281:34}, _2: usize) -> std::option::Option<usize> {"### &&
    b.blocks.length == 2 && matchesBlocks b [
      (0, ⟨[r###"_5 = no_retag copy (_1.0: &u32);"###, r###"_4 = copy (*_5);"###, r###"_3 = move _4 as usize (IntToInt);"###], r###"_0 = core::num::<impl usize>::checked_add(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩),
      (1, ⟨[], r###"return;"###⟩)]
  | 56067 =>
    b.signature == r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#1}(_1: {closure@src/parser.rs:282:29: 282:31}) -> FrontendError {"### &&
    b.blocks.length == 6 && matchesBlocks b [
      (0, ⟨[r###"_10 = no_retag copy (_1.0: &usize);"###, r###"_4 = copy (*_10);"###, r###"_11 = no_retag copy (_1.1: &usize);"###, r###"_6 = copy (*_11);"###, r###"_12 = no_retag copy (_1.2: &char);"###, r###"_8 = copy (*_12);"###], r###"_7 = char::methods::<impl char>::len_utf8(move _8) -> [return: bb1, unwind unreachable];"###⟩),
      (1, ⟨[r###"_9 = AddWithOverflow(copy _6, copy _7);"###], r###"assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _6, move _7) -> [success: bb2, unwind unreachable];"###⟩),
      (2, ⟨[r###"_5 = move (_9.0: usize);"###], r###"_3 = Span::new(move _4, move _5) -> [return: bb3, unwind unreachable];"###⟩),
      (3, ⟨[], r###"_2 = FrontendError::syntax::<&str>(const "repetition bound overflows the representable range", move _3) -> [return: bb4, unwind unreachable];"###⟩),
      (4, ⟨[], r###"_0 = FrontendError::with_hint::<&str>(move _2, const "use a smaller bound no greater than the platform usize maximum") -> [return: bb5, unwind unreachable];"###⟩),
      (5, ⟨[], r###"return;"###⟩)]
  | _ => false

end RegexRel.SourceMatch.Trust.RepeatCode11
