module

public import RegexRel.SourceMatch.Trust.RepeatCode11

/-! The character class decision regions use scalar comparisons, tagged option
projections and boolean switches. The other instructions in their slices are
checked where they establish the meanings of incoming operands or outgoing
calls. The branch code is read from the proposed bodies. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassCode12

open PublicPin (Block Body)
open RepeatGuard10 (Comparison comparison Switch enclosed assignment localNumber readSwitch)
open RepeatCode11 (matchesBlocks charSwitch)

inductive ScalarSource where
  | current
  | left
  | right
  | constant (value : Nat)
  deriving DecidableEq, Repr

structure Scalars where
  current : Char
  left : Char
  right : Char

def ScalarSource.eval (source : ScalarSource) (values : Scalars) : Nat :=
  match source with
  | .current => values.current.toNat
  | .left => values.left.toNat
  | .right => values.right.toNat
  | .constant n => n

def boolTag (value : Bool) : Nat := if value then 1 else 0

def boolBranch (s : Switch) (value : Bool) : Nat := s.target (boolTag value)

structure Test where
  op : Comparison
  lhs : ScalarSource
  rhs : ScalarSource
  branch : Switch
  deriving DecidableEq, Repr

def Test.target (test : Test) (values : Scalars) : Nat :=
  boolBranch test.branch (test.op.eval (test.lhs.eval values) (test.rhs.eval values))

/-- rustc prints an escaped backslash as two backslashes between quotes. -/
def readChar (s : String) : Option Char := do
  let ["", chars, ""] := s.splitOn "'" | none
  match chars.toList with
  | [ch] => some ch
  | ['\\', '\\'] => some '\\'
  | ['\\', '"'] => some '"'
  | _ => none

def readSource (locals : List (Nat × ScalarSource)) (s : String) : Option ScalarSource := do
  if let ["", c] := s.splitOn "const " then
    return .constant (← readChar c).toNat
  let ["copy", name] := s.splitOn " " | none
  locals.lookup (← localNumber name)

def readTest (expected : Nat) (locals : List (Nat × ScalarSource))
    (line term : String) : Option Test := do
  let (dest, expr) ← assignment line
  guard (dest == expected)
  let [name, args] := expr.splitOn "(" | none
  let [args, ""] := args.splitOn ");" | none
  let [lhs, rhs] := args.splitOn ", " | none
  return ⟨← comparison name, ← readSource locals lhs, ← readSource locals rhs,
    ← readSwitch term dest⟩

def readCopySwitch (term : String) (source : Nat) : Option Switch := do
  let labels ← enclosed term ("switchInt(copy _" ++ toString source ++ ") -> [") "];"
  readSwitch ("switchInt(move _" ++ toString source ++ ") -> [" ++ labels ++ "];") source

def readDiscriminant (expected : Nat) (line term operand : String) : Option Switch := do
  let (dest, expr) ← assignment line
  guard (dest == expected && expr == "discriminant(" ++ operand ++ ");")
  readSwitch term dest

structure Head where
  option : Switch
  bracket : Test
  seen : Switch
  deriving DecidableEq, Repr

structure Range where
  left : Switch
  right : Switch
  order : Test
  deriving DecidableEq, Repr

structure Atom where
  bracket : Test
  seen : Switch
  slash : Test
  deriving DecidableEq, Repr

structure Negation where
  peek : Switch
  marker : Switch
  bump : Switch
  deriving DecidableEq, Repr

structure Probe where
  peek : Switch
  dash : Switch
  aheadEntry : Switch
  ahead : Switch
  endChar : Switch
  extend : Switch
  deriving DecidableEq, Repr

def Negation.canonical : Negation :=
  ⟨⟨[(1,3),(0,2)],30⟩, ⟨[(94,4)],2⟩, ⟨[(0,8)],6⟩⟩

def Probe.canonical : Probe :=
  ⟨⟨[(1,35),(0,34)],30⟩, ⟨[(45,36)],34⟩, ⟨[(0,69)],38⟩,
    ⟨[(0,42),(1,41)],30⟩, ⟨[(93,42)],40⟩, ⟨[(0,44)],69⟩⟩

def Head.canonical : Head :=
  ⟨⟨[(1,16),(0,17)],30⟩, ⟨.eq,.current,.constant 93,⟨[(0,27)],18⟩⟩,
    ⟨[(0,27)],19⟩⟩

def Range.canonical : Range :=
  ⟨⟨[(1,52),(0,51)],30⟩, ⟨[(1,53),(0,51)],30⟩,
    ⟨.gt,.left,.right,⟨[(0,57)],56⟩⟩⟩

def Atom.canonical : Atom :=
  ⟨⟨.eq,.current,.constant 93,⟨[(0,13)],10⟩⟩, ⟨[(0,11)],13⟩,
    ⟨.eq,.current,.constant 92,⟨[(0,15)],14⟩⟩⟩

def entryWiring : List (Nat × Block) := [
  (9, ⟨[], r###"_9 = CharSet::empty() -> [return: bb10, unwind unreachable];"###⟩),
  (10, ⟨[r###"_10 = const false;"###], r###"goto -> bb11;"###⟩),
  (11, ⟨[r###"_17 = &(*_1);"###], r###"_16 = Parser::<'_>::peek(move _17) -> [return: bb15, unwind unreachable];"###⟩),
  (12, ⟨[], r###"_12 = Span::new(copy _2, move _13) -> [return: bb13, unwind unreachable];"###⟩),
  (13, ⟨[], r###"_11 = FrontendError::syntax::<&str>(const "unterminated character class", move _12) -> [return: bb14, unwind unreachable];"###⟩),
  (14, ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _11);"###], r###"goto -> bb75;"###⟩),
  (17, ⟨[r###"_95 = no_retag copy ((*_1).0: &str);"###], r###"_13 = core::str::<impl str>::len(copy _95) -> [return: bb12, unwind unreachable];"###⟩),
  (19, ⟨[], r###"_21 = Parser::<'_>::bump(copy _1) -> [return: bb20, unwind unreachable];"###⟩),
  (20, ⟨[r###"_23 = copy _3;"###], r###"switchInt(move _23) -> [0: bb22, otherwise: bb21];"###⟩),
  (21, ⟨[r###"_24 = &_9;"###, r###"_96 = no_retag copy ((*_1).3: &config::Config);"###, r###"_25 = copy ((*_96).0: config::Alphabet);"###], r###"_22 = CharSet::complement(move _24, move _25) -> [return: bb23, unwind unreachable];"###⟩),
  (22, ⟨[r###"_26 = &_9;"###, r###"_97 = no_retag copy ((*_1).3: &config::Config);"###, r###"_27 = copy ((*_97).0: config::Alphabet);"###], r###"_22 = CharSet::clipped(move _26, move _27) -> [return: bb23, unwind unreachable];"###⟩),
  (23, ⟨[r###"_30 = move _22;"###, r###"_29 = ExprKind::CharSet(move _30);"###, r###"_33 = AddWithOverflow(copy _14, const 1_usize);"###], r###"assert(!move (_33.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _14, const 1_usize) -> [success: bb24, unwind unreachable];"###⟩),
  (24, ⟨[r###"_32 = move (_33.0: usize);"###], r###"_31 = Span::new(copy _2, move _32) -> [return: bb25, unwind unreachable];"###⟩),
  (25, ⟨[], r###"_28 = Expr::new(move _29, move _31) -> [return: bb26, unwind unreachable];"###⟩),
  (26, ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _28);"###], r###"goto -> bb75;"###⟩),
  (27, ⟨[r###"_37 = copy _10;"###], r###"_36 = Parser::<'_>::parse_class_atom(copy _1, copy _2, move _37) -> [return: bb28, unwind unreachable];"###⟩),
  (28, ⟨[], r###"_35 = <Result<ClassAtom, FrontendError> as Try>::branch(move _36) -> [return: bb29, unwind unreachable];"###⟩),
  (29, ⟨[r###"_38 = discriminant(_35);"###], r###"switchInt(move _38) -> [0: bb31, 1: bb32, otherwise: bb30];"###⟩),
  (31, ⟨[r###"_40 = move ((_35 as Continue).0: parser::ClassAtom);"###, r###"_34 = move _40;"###, r###"_10 = const true;"###, r###"_43 = &(*_1);"###], r###"_42 = Parser::<'_>::peek(move _43) -> [return: bb33, unwind unreachable];"###⟩),
  (32, ⟨[r###"_39 = move ((_35 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _39) -> [return: bb75, unwind unreachable];"###⟩)]

def endpointWiring : List (Nat × Block) := [
  (44, ⟨[], r###"_51 = Parser::<'_>::bump(copy _1) -> [return: bb45, unwind unreachable];"###⟩),
  (45, ⟨[r###"_52 = const "hyphen";"###], r###"_50 = std::option::Option::<(usize, char)>::expect(move _51, move _52) -> [return: bb46, unwind unreachable];"###⟩),
  (46, ⟨[r###"_49 = copy (_50.0: usize);"###], r###"_55 = Parser::<'_>::parse_class_atom(copy _1, copy _2, const true) -> [return: bb47, unwind unreachable];"###⟩),
  (47, ⟨[], r###"_54 = <Result<ClassAtom, FrontendError> as Try>::branch(move _55) -> [return: bb48, unwind unreachable];"###⟩),
  (48, ⟨[r###"_56 = discriminant(_54);"###], r###"switchInt(move _56) -> [0: bb49, 1: bb50, otherwise: bb30];"###⟩),
  (50, ⟨[r###"_57 = move ((_54 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb74, unwind unreachable];"###⟩),
  (51, ⟨[r###"_71 = copy ((_53.2: ast::Span).1: usize);"###], r###"_70 = Span::new(copy _49, move _71) -> [return: bb54, unwind unreachable];"###⟩),
  (54, ⟨[], r###"_69 = FrontendError::unsupported::<&str>(const "character-class ranges require literal endpoints", move _70) -> [return: bb55, unwind unreachable];"###⟩),
  (55, ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _69);"###], r###"goto -> bb73;"###⟩),
  (56, ⟨[r###"_78 = &_59;"###, r###"_79 = &_60;"###, r###"_77 = (move _78, move _79);"###, r###"_98 = no_retag copy (_77.0: &char);"###], r###"_81 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _98) -> [return: bb58, unwind unreachable];"###⟩),
  (57, ⟨[r###"_89 = &_9;"###], r###"_91 = CharSet::from_interval(copy _59, copy _60) -> [return: bb65, unwind unreachable];"###⟩),
  (58, ⟨[r###"_99 = no_retag copy (_77.1: &char);"###], r###"_82 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _99) -> [return: bb59, unwind unreachable];"###⟩),
  (59, ⟨[r###"_80 = [move _81, move _82];"###, r###"_83 = const b"\x19reversed character range \xc0\x01-\xc0\x00";"###, r###"_84 = &_80;"###], r###"_76 = Arguments::<'_>::new::<31, 2>(move _83, copy _84) -> [return: bb60, unwind unreachable];"###⟩),
  (60, ⟨[], r###"_75 = format(move _76) -> [return: bb61, unwind unreachable];"###⟩),
  (61, ⟨[], r###"_74 = must_use::<std::string::String>(move _75) -> [return: bb62, unwind unreachable];"###⟩),
  (62, ⟨[r###"_86 = copy (_34.2: ast::Span);"###, r###"_87 = copy (_53.2: ast::Span);"###], r###"_85 = Span::join(move _86, move _87) -> [return: bb63, unwind unreachable];"###⟩),
  (63, ⟨[], r###"_73 = FrontendError::syntax::<std::string::String>(move _74, move _85) -> [return: bb64, unwind unreachable];"###⟩),
  (64, ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _73);"###], r###"goto -> bb73;"###⟩),
  (65, ⟨[r###"_90 = &_91;"###], r###"_88 = CharSet::union(move _89, copy _90) -> [return: bb66, unwind unreachable];"###⟩),
  (66, ⟨[], r###"drop(_9) -> [return: bb67, unwind unreachable];"###⟩),
  (67, ⟨[r###"_9 = move _88;"###], r###"drop(_91) -> [return: bb68, unwind unreachable];"###⟩),
  (68, ⟨[], r###"drop(_53) -> [return: bb72, unwind unreachable];"###⟩),
  (69, ⟨[r###"_93 = &_9;"###, r###"_94 = &(_34.0: charset::CharSet);"###], r###"_92 = CharSet::union(move _93, copy _94) -> [return: bb70, unwind unreachable];"###⟩),
  (70, ⟨[], r###"drop(_9) -> [return: bb71, unwind unreachable];"###⟩),
  (71, ⟨[r###"_9 = move _92;"###], r###"goto -> bb72;"###⟩),
  (72, ⟨[], r###"drop(_34) -> [return: bb11, unwind unreachable];"###⟩),
  (73, ⟨[], r###"drop(_53) -> [return: bb74, unwind unreachable];"###⟩),
  (74, ⟨[], r###"drop(_34) -> [return: bb75, unwind unreachable];"###⟩),
  (75, ⟨[], r###"drop(_9) -> [return: bb76, unwind unreachable];"###⟩),
  (76, ⟨[], r###"return;"###⟩)]

def atomWiring : List (Nat × Block) := [
  (0, ⟨[], r###"_8 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###⟩),
  (1, ⟨[r###"_10 = &_2;"###, r###"_45 = no_retag copy ((*_1).0: &str);"###, r###"_9 = {closure@src/parser.rs:504:50: 504:52} { class_start: move _10, self__input: copy _45 };"###], r###"_7 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>(move _8, move _9) -> [return: bb2, unwind unreachable];"###⟩),
  (2, ⟨[], r###"_6 = <Result<(usize, char), FrontendError> as Try>::branch(move _7) -> [return: bb3, unwind unreachable];"###⟩),
  (3, ⟨[r###"_11 = discriminant(_6);"###], r###"switchInt(move _11) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩),
  (4, ⟨[], r###"unreachable;"###⟩),
  (5, ⟨[r###"_13 = copy ((_6 as Continue).0: (usize, char));"###, r###"_4 = copy (_13.0: usize);"###, r###"_5 = copy (_13.1: char);"###], r###"_16 = char::methods::<impl char>::len_utf8(copy _5) -> [return: bb7, unwind unreachable];"###⟩),
  (6, ⟨[r###"_12 = move ((_6 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb32, unwind unreachable];"###⟩),
  (7, ⟨[r###"_17 = AddWithOverflow(copy _4, copy _16);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, move _16) -> [success: bb8, unwind unreachable];"###⟩),
  (8, ⟨[r###"_15 = move (_17.0: usize);"###], r###"_14 = Span::new(copy _4, move _15) -> [return: bb9, unwind unreachable];"###⟩),
  (11, ⟨[], r###"_19 = ClassAtom::literal(const ']', copy _14) -> [return: bb12, unwind unreachable];"###⟩),
  (12, ⟨[r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _19);"###], r###"goto -> bb32;"###⟩),
  (14, ⟨[], r###"_23 = Parser::<'_>::parse_escape(copy _1, const true) -> [return: bb16, unwind unreachable];"###⟩),
  (15, ⟨[r###"_40 = &(*_1);"###], r###"_39 = Parser::<'_>::literal_expr(move _40, copy _5, copy _14) -> [return: bb25, unwind unreachable];"###⟩),
  (16, ⟨[], r###"_22 = <Result<Expr, FrontendError> as Try>::branch(move _23) -> [return: bb17, unwind unreachable];"###⟩),
  (17, ⟨[r###"_24 = discriminant(_22);"###], r###"switchInt(move _24) -> [0: bb18, 1: bb19, otherwise: bb4];"###⟩),
  (18, ⟨[r###"_26 = move ((_22 as Continue).0: ast::Expr);"###, r###"_21 = move _26;"###, r###"_27 = discriminant((_21.0: ast::ExprKind));"###], r###"switchInt(move _27) -> [1: bb22, 2: bb21, otherwise: bb20];"###⟩),
  (19, ⟨[r###"_25 = move ((_22 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _25) -> [return: bb32, unwind unreachable];"###⟩),
  (20, ⟨[], r###"_36 = Arguments::<'_>::from_str_nonconst(const "internal error: entered unreachable code: escape only returns literal or charset") -> [return: bb24, unwind unreachable];"###⟩),
  (21, ⟨[r###"_31 = move (((_21.0: ast::ExprKind) as CharSet).0: charset::CharSet);"###, r###"_33 = std::option::Option::<char>::None;"###, r###"_34 = copy (_21.1: ast::Span);"###, r###"_32 = ClassAtom { set: copy _31, literal: move _33, span: move _34 };"###, r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _32);"###], r###"goto -> bb31;"###⟩),
  (22, ⟨[r###"_28 = copy (((_21.0: ast::ExprKind) as Literal).0: char);"###, r###"_30 = copy (_21.1: ast::Span);"###], r###"_29 = ClassAtom::literal(copy _28, move _30) -> [return: bb23, unwind unreachable];"###⟩),
  (23, ⟨[r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _29);"###], r###"goto -> bb31;"###⟩),
  (24, ⟨[], r###"_35 = panic_fmt(move _36) -> unwind unreachable;"###⟩),
  (25, ⟨[], r###"_38 = <Result<Expr, FrontendError> as Try>::branch(move _39) -> [return: bb26, unwind unreachable];"###⟩),
  (26, ⟨[r###"_41 = discriminant(_38);"###], r###"switchInt(move _41) -> [0: bb27, 1: bb28, otherwise: bb4];"###⟩),
  (27, ⟨[r###"_43 = move ((_38 as Continue).0: ast::Expr);"###, r###"_37 = move _43;"###], r###"drop(_37) -> [return: bb29, unwind unreachable];"###⟩),
  (28, ⟨[r###"_42 = move ((_38 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _42) -> [return: bb32, unwind unreachable];"###⟩),
  (29, ⟨[], r###"_44 = ClassAtom::literal(copy _5, copy _14) -> [return: bb30, unwind unreachable];"###⟩),
  (30, ⟨[r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _44);"###], r###"goto -> bb32;"###⟩),
  (31, ⟨[r###"_46 = discriminant((_21.0: ast::ExprKind));"###], r###"switchInt(move _46) -> [2: bb32, otherwise: bb33];"###⟩),
  (32, ⟨[], r###"return;"###⟩),
  (33, ⟨[], r###"drop((_21.0: ast::ExprKind)) -> [return: bb32, unwind unreachable];"###⟩)]


def negationWiring : List (Nat × Block) := [
  (0, ⟨[r###"_6 = &(*_1);"###], r###"_5 = Parser::<'_>::peek(move _6) -> [return: bb1, unwind unreachable];"###⟩),
  (2, ⟨[r###"_4 = const false;"###], r###"goto -> bb5;"###⟩),
  (4, ⟨[r###"_4 = const true;"###], r###"goto -> bb5;"###⟩),
  (6, ⟨[], r###"_8 = Parser::<'_>::bump(copy _1) -> [return: bb7, unwind unreachable];"###⟩),
  (7, ⟨[r###"_3 = const true;"###], r###"goto -> bb9;"###⟩),
  (8, ⟨[r###"_3 = const false;"###], r###"goto -> bb9;"###⟩)]
def probeWiring : List (Nat × Block) := [
  (30, ⟨[], r###"unreachable;"###⟩),
  (34, ⟨[r###"_41 = const false;"###], r###"goto -> bb37;"###⟩),
  (36, ⟨[r###"_41 = const true;"###], r###"goto -> bb37;"###⟩),
  (38, ⟨[r###"_47 = &(*_1);"###], r###"_46 = Parser::<'_>::peek_n(move _47, const 1_usize) -> [return: bb39, unwind unreachable];"###⟩),
  (40, ⟨[r###"_45 = const false;"###], r###"goto -> bb43;"###⟩),
  (42, ⟨[r###"_45 = const true;"###], r###"goto -> bb43;"###⟩)]

def readNegation (body : Body) : Option Negation := do
  guard (matchesBlocks body negationWiring)
  let peek ← body.blocks[1]?
  let [tag] := peek.statements | none
  let marker ← body.blocks[3]?
  let bump ← body.blocks[5]?
  guard (marker.statements.isEmpty && bump.statements.isEmpty)
  return ⟨← readDiscriminant 7 tag peek.terminator "_5",
    ← charSwitch marker.terminator "(((_5 as Some).0: (usize, char)).1: char)",
    ← readSwitch bump.terminator 4⟩

def readProbe (body : Body) : Option Probe := do
  guard (matchesBlocks body probeWiring)
  let peek ← body.blocks[33]?
  let [tag] := peek.statements | none
  let dash ← body.blocks[35]?
  let aheadEntry ← body.blocks[37]?
  let ahead ← body.blocks[39]?
  let [aheadTag] := ahead.statements | none
  let endChar ← body.blocks[41]?
  let extend ← body.blocks[43]?
  guard (dash.statements.isEmpty && aheadEntry.statements.isEmpty &&
    endChar.statements.isEmpty && extend.statements.isEmpty)
  return ⟨← readDiscriminant 44 tag peek.terminator "_42",
    ← charSwitch dash.terminator "(((_42 as Some).0: (usize, char)).1: char)",
    ← readSwitch aheadEntry.terminator 41,
    ← readDiscriminant 48 aheadTag ahead.terminator "_46",
    ← charSwitch endChar.terminator "(((_46 as Some).0: (usize, char)).1: char)",
    ← readSwitch extend.terminator 45⟩

def readHead (body : Body) : Option Head := do
  guard (matchesBlocks body entryWiring)
  let option ← body.blocks[15]?
  let [tag] := option.statements | none
  let bracket ← body.blocks[16]?
  let [byteOffset, current, test] := bracket.statements | none
  guard (byteOffset == "_14 = copy (((_16 as Some).0: (usize, char)).0: usize);")
  let (currentReg, projected) ← assignment current
  guard (currentReg == 15 && projected == "copy (((_16 as Some).0: (usize, char)).1: char);")
  let seen ← body.blocks[18]?
  let [copy] := seen.statements | none
  let (seenReg, source) ← assignment copy
  guard (seenReg == 20 && source == "copy _10;")
  return ⟨← readDiscriminant 18 tag option.terminator "_16",
    ← readTest 19 [(currentReg, .current)] test bracket.terminator,
    ← readSwitch seen.terminator seenReg⟩

def readRange (body : Body) : Option Range := do
  guard (matchesBlocks body endpointWiring)
  let left ← body.blocks[49]?
  let [ok, atom, litLeft, litRight, pair, leftTag] := left.statements | none
  guard (ok == "_58 = move ((_54 as Continue).0: parser::ClassAtom);" &&
    atom == "_53 = move _58;" &&
    litLeft == "_63 = copy (_34.1: std::option::Option<char>);" &&
    litRight == "_64 = copy (_53.1: std::option::Option<char>);" &&
    pair == "_62 = (move _63, move _64);")
  let right ← body.blocks[52]?
  let [rightTag] := right.statements | none
  let order ← body.blocks[53]?
  let [fromLeft, fromRight, pair, getLeft, getRight, compare] := order.statements | none
  guard (fromLeft == "_67 = copy (((_62.0: std::option::Option<char>) as Some).0: char);" &&
    fromRight == "_68 = copy (((_62.1: std::option::Option<char>) as Some).0: char);" &&
    pair == "_61 = (copy _67, copy _68);" && getLeft == "_59 = copy (_61.0: char);" &&
    getRight == "_60 = copy (_61.1: char);")
  return ⟨← readDiscriminant 66 leftTag left.terminator "(_62.0: std::option::Option<char>)",
    ← readDiscriminant 65 rightTag right.terminator "(_62.1: std::option::Option<char>)",
    ← readTest 72 [(59, .left), (60, .right)] compare order.terminator⟩

def readAtom (body : Body) : Option Atom := do
  guard (matchesBlocks body atomWiring)
  let bracket ← body.blocks[9]?
  let [bracketTest] := bracket.statements | none
  let seen ← body.blocks[10]?
  guard seen.statements.isEmpty
  let slash ← body.blocks[13]?
  let [slashTest] := slash.statements | none
  return ⟨← readTest 18 [(5, .current)] bracketTest bracket.terminator,
    ← readCopySwitch seen.terminator 3,
    ← readTest 20 [(5, .current)] slashTest slash.terminator⟩

end RegexRel.SourceMatch.Trust.ClassCode12
