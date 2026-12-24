module

public import RegexRel.SourceMatch.Trust.SizeOperands10
public import RegexRel.SourceMatch.Trust.GuardMir

/-! Translation of the printed size-check MIR into the size execution model.
Each block is recognized in label order, with its statement boundaries and
terminator. Wiring is checked at each use site, including the switch targets,
error exits, call continuations, and the loop back edge. Arithmetic operators,
comparisons and their immediate operands are read into the executable model.
Reference projections, compiler-generated pointer checks for valid AST values,
and standard library calls are recognized at their typed Rust interfaces. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SizeMir10

open PublicPin (Block Body Bound)
open SizeRun10 (Compare Binary Flow)

inductive Token where
  | comparison | total | checked | overflowing | number

inductive Value where
  | compare (op : Compare)
  | binary (op : Binary)
  | number (n : Nat)

inductive Piece where
  | text (s : String)
  | capture (kind : Token)

def readToken (kind : Token) (text : String) : Option Value :=
  match kind, text with
  | .comparison, "Gt" => some (.compare .gt)
  | .comparison, "Ge" => some (.compare .ge)
  | .comparison, "Lt" => some (.compare .lt)
  | .comparison, "Le" => some (.compare .le)
  | .comparison, "Eq" => some (.compare .eq)
  | .comparison, "Ne" => some (.compare .ne)
  | .total, "<usize as Ord>::max" => some (.binary .max)
  | .total, "core::num::<impl usize>::saturating_sub" => some (.binary .sub)
  | .checked, "checked_mul" => some (.binary .mul)
  | .checked, "checked_add" => some (.binary .add)
  | .overflowing, "AddWithOverflow" => some (.binary .add)
  | .overflowing, "MulWithOverflow" => some (.binary .mul)
  | .overflowing, "SubWithOverflow" => some (.binary .sub)
  | .number, text => text.toNat?.map .number
  | _, _ => none

private def readPieces : List Piece → String → Option (List Value)
  | [], line => if line.isEmpty then some [] else none
  | .text leader :: rest, line => do
    guard (line.startsWith leader)
    readPieces rest (line.drop leader.length).toString
  | .capture kind :: .text delimiter :: rest, line => do
    let first :: next :: extra := line.splitOn delimiter | none
    let v ← readToken kind first
    let tail ← readPieces rest (String.intercalate delimiter (next :: extra))
    return v :: tail
  | _, _ => none

private def wire (text : String) : List Piece := [.text text]

private inductive Transfer where
  | jump (destination : Nat)
  | branch (register : Nat) (arms : List (Nat × Nat)) (fallback : Nat)
  | call (callSite : List Piece) (next : Nat)
  | assertion (test : List Piece) (next : Nat)
  | abort (callSite : List Piece)
  | ret
  | dead

private structure Template where
  statements : List (List Piece)
  terminator : Transfer

private def readTarget (leader tail line : String) : Option (String × Nat) := do
  let [statement, rest] := line.splitOn leader | none
  let [next, ""] := rest.splitOn tail | none
  return (statement, ← next.toNat?)

private def readBranch (line : String) : Option (Nat × List (Nat × Nat) × Nat) := do
  let ["", rest] := line.splitOn "switchInt(move _" | none
  let [register, rest] := rest.splitOn ") -> [" | none
  let [edges, ""] := rest.splitOn "];" | none
  let [cases, fallback] := edges.splitOn "otherwise: bb" | none
  let "" :: arms := (cases.splitOn ", ").reverse | none
  let arms ← arms.reverse.mapM fun arm => do
    let [value, label] := arm.splitOn ": bb" | none
    return (← value.toNat?, ← label.toNat?)
  return (← register.toNat?, arms, ← fallback.toNat?)

private def readTransfer (t : Transfer) (line : String) : Option (List Value) :=
  match t with
  | .jump destination => do
    let ("", next) ← readTarget "goto -> bb" ";" line | none
    guard (next == destination)
    return []
  | .branch register arms fallback => do
    let actual ← readBranch line
    guard (actual == (register, arms, fallback))
    return []
  | .call callSite next => do
    let (statement, target) ← readTarget " -> [return: bb" ", unwind unreachable];" line
    guard (target == next)
    readPieces callSite statement
  | .assertion test next => do
    let (statement, target) ← readTarget " -> [success: bb" ", unwind unreachable];" line
    guard (target == next)
    readPieces test statement
  | .abort callSite => do
    let [statement, ""] := line.splitOn " -> unwind unreachable;" | none
    readPieces callSite statement
  | .ret => if line == "return;" then some [] else none
  | .dead => if line == "unreachable;" then some [] else none

private def readStatements : List (List Piece) → List String → Option (List Value)
  | [], [] => some []
  | p :: ps, s :: ss => return (← readPieces p s) ++ (← readStatements ps ss)
  | _, _ => none

private def readBlocks : List Template → List Block → Option (List Value)
  | [], [] => some []
  | t :: ts, b :: bs => do
    let statements ← readStatements t.statements b.statements
    let term ← readTransfer t.terminator b.terminator
    let rest ← readBlocks ts bs
    return statements ++ term ++ rest
  | _, _ => none

private def constructorEntrySignature : String := r###"fn nfa::<impl at src/nfa.rs:329:1: 329:9>::try_from_expr(_1: &Expr, _2: &Config) -> Result<Nfa, NfaBuildError> {"###

private def constructorEntryTemplate : List Template := [
  -- bb0
  ⟨[
      wire r###"_3 = copy ((*_2).1: usize);"###],
    .call (wire r###"_0 = Nfa::try_with_max_states(copy _1, move _3)"###) 1⟩,
  -- bb1
  ⟨[],
    .ret⟩]

private def constructorSignature : String := r###"fn nfa::<impl at src/nfa.rs:329:1: 329:9>::try_with_max_states(_1: &Expr, _2: usize) -> Result<Nfa, NfaBuildError> {"###

private def constructorTemplate : List Template := [
  -- bb0
  ⟨[],
    .call (wire r###"_5 = required_states(copy _1, copy _2)"###) 1⟩,
  -- bb1
  ⟨[],
    .call (wire r###"_4 = <Result<usize, NfaBuildError> as Try>::branch(move _5)"###) 2⟩,
  -- bb2
  ⟨[
      wire r###"_6 = discriminant(_4);"###],
    .branch 6 [(0, 4), (1, 5)] 3⟩,
  -- bb3
  ⟨[],
    .dead⟩,
  -- bb4
  ⟨[
      wire r###"_8 = copy ((_4 as Continue).0: usize);"###,
      wire r###"_3 = copy _8;"###],
    .call (wire r###"_9 = Nfa::from_expr(copy _1)"###) 6⟩,
  -- bb5
  ⟨[
      wire r###"_7 = copy ((_4 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<Nfa, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _7)"###) 10⟩,
  -- bb6
  ⟨[
      wire r###"_13 = &(_9.0: std::vec::Vec<nfa::State>);"###],
    .call (wire r###"_12 = Vec::<State>::len(move _13)"###) 7⟩,
  -- bb7
  ⟨[
      wire r###"_11 = &_12;"###,
      wire r###"_14 = &_3;"###,
      wire r###"_10 = (move _11, move _14);"###,
      wire r###"_15 = copy (_10.0: &usize);"###,
      wire r###"_16 = copy (_10.1: &usize);"###,
      wire r###"_18 = copy (*_15);"###,
      wire r###"_19 = copy (*_16);"###,
      [.text "_17 = ", .capture .comparison, .text "(move _18, move _19);"]],
    .branch 17 [(0, 8)] 9⟩,
  -- bb8
  ⟨[
      wire r###"_20 = core::panicking::AssertKind::Eq;"###,
      wire r###"_22 = std::option::Option::<Arguments<'_>>::None;"###],
    .abort (wire r###"_21 = core::panicking::assert_failed::<usize, usize>(copy _20, copy _15, copy _16, move _22)"###)⟩,
  -- bb9
  ⟨[
      wire r###"_0 = Result::<Nfa, NfaBuildError>::Ok(copy _9);"###],
    .jump 10⟩,
  -- bb10
  ⟨[],
    .ret⟩]

private def entrySignature : String := r###"fn required_states(_1: &Expr, _2: usize) -> Result<usize, NfaBuildError> {"###

private def entryTemplate : List Template := [
  -- bb0
  ⟨[],
    .call [.text r###"_0 = count_states(copy _1, copy _2, const "###, .capture .number, .text r###"_usize)"###] 1⟩,
  -- bb1
  ⟨[],
    .ret⟩]

private def countSignature : String := r###"fn count_states(_1: &Expr, _2: usize, _3: usize) -> Result<usize, NfaBuildError> {"###

private def countTemplate : List Template := [
  -- bb0
  ⟨[
      [.text r###"_4 = "###, .capture .comparison, .text r###"(copy _3, const nfa::MAX_AST_DEPTH);"###]],
    .branch 4 [(0, 2)] 1⟩,
  -- bb1
  ⟨[
      wire r###"_5 = NfaBuildError::DepthLimit;"###,
      wire r###"_0 = Result::<usize, NfaBuildError>::Err(move _5);"###],
    .jump 46⟩,
  -- bb2
  ⟨[
      wire r###"_7 = &((*_1).0: ast::ExprKind);"###,
      wire r###"_8 = discriminant((*_7));"###],
    .branch 8 [(3, 6), (4, 5), (5, 4)] 3⟩,
  -- bb3
  ⟨[
      [.text r###"_6 = const "###, .capture .number, .text r###"_usize;"###]],
    .jump 43⟩,
  -- bb4
  ⟨[
      wire r###"_26 = &(((*_7) as Repeat).0: std::boxed::Box<ast::Expr>);"###,
      wire r###"_27 = &(((*_7) as Repeat).1: usize);"###,
      wire r###"_28 = &(((*_7) as Repeat).2: std::option::Option<usize>);"###,
      wire r###"_32 = discriminant((*_28));"###],
    .branch 32 [(0, 22), (1, 23)] 13⟩,
  -- bb5
  ⟨[
      wire r###"_18 = &(((*_7) as Alt).0: std::vec::Vec<ast::Expr>);"###],
    .jump 16⟩,
  -- bb6
  ⟨[
      wire r###"_9 = &(((*_7) as Concat).0: std::vec::Vec<ast::Expr>);"###,
      wire r###"_10 = &_9;"###,
      wire r###"_68 = no_retag copy (*_10);"###],
    .call (wire r###"_11 = Vec::<Expr>::is_empty(copy _68)"###) 7⟩,
  -- bb7
  ⟨[],
    .branch 11 [(0, 9)] 8⟩,
  -- bb8
  ⟨[
      wire r###"_18 = &(((*_7) as Concat).0: std::vec::Vec<ast::Expr>);"###],
    .jump 16⟩,
  -- bb9
  ⟨[],
    .call (wire r###"_14 = <Vec<Expr> as Deref>::deref(copy _9)"###) 10⟩,
  -- bb10
  ⟨[],
    .call [.text r###"_13 = sum_states(const "###, .capture .number, .text r###"_usize, copy _14, copy _2, copy _3)"###] 11⟩,
  -- bb11
  ⟨[],
    .call (wire r###"_12 = <Result<usize, NfaBuildError> as Try>::branch(move _13)"###) 12⟩,
  -- bb12
  ⟨[
      wire r###"_15 = discriminant(_12);"###],
    .branch 15 [(0, 14), (1, 15)] 13⟩,
  -- bb13
  ⟨[],
    .dead⟩,
  -- bb14
  ⟨[
      wire r###"_17 = copy ((_12 as Continue).0: usize);"###,
      wire r###"_6 = copy _17;"###],
    .jump 43⟩,
  -- bb15
  ⟨[
      wire r###"_16 = copy ((_12 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _16)"###) 46⟩,
  -- bb16
  ⟨[
      wire r###"_22 = copy _18;"###],
    .call (wire r###"_21 = <Vec<Expr> as Deref>::deref(move _22)"###) 17⟩,
  -- bb17
  ⟨[],
    .call [.text r###"_20 = sum_states(const "###, .capture .number, .text r###"_usize, copy _21, copy _2, copy _3)"###] 18⟩,
  -- bb18
  ⟨[],
    .call (wire r###"_19 = <Result<usize, NfaBuildError> as Try>::branch(move _20)"###) 19⟩,
  -- bb19
  ⟨[
      wire r###"_23 = discriminant(_19);"###],
    .branch 23 [(0, 20), (1, 21)] 13⟩,
  -- bb20
  ⟨[
      wire r###"_25 = copy ((_19 as Continue).0: usize);"###,
      wire r###"_6 = copy _25;"###],
    .jump 43⟩,
  -- bb21
  ⟨[
      wire r###"_24 = copy ((_19 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _24)"###) 46⟩,
  -- bb22
  ⟨[
      wire r###"_41 = copy (*_27);"###],
    .call [.text r###"_40 = "###, .capture .total, .text r###"(move _41, const "###, .capture .number, .text r###"_usize)"###] 26⟩,
  -- bb23
  ⟨[
      wire r###"_33 = &(((*_28) as Some).0: usize);"###,
      wire r###"_35 = copy (*_27);"###,
      wire r###"_36 = copy (*_33);"###],
    .call [.text r###"_34 = "###, .capture .total, .text r###"(move _35, move _36)"###] 24⟩,
  -- bb24
  ⟨[
      wire r###"_38 = copy (*_33);"###,
      wire r###"_39 = copy (*_27);"###],
    .call [.text r###"_37 = "###, .capture .total, .text r###"(move _38, move _39)"###] 25⟩,
  -- bb25
  ⟨[
      wire r###"_31 = (move _34, move _37);"###],
    .jump 27⟩,
  -- bb26
  ⟨[
      [.text r###"_31 = (move _40, const "###, .capture .number, .text r###"_usize);"###]],
    .jump 27⟩,
  -- bb27
  ⟨[
      wire r###"_29 = copy (_31.0: usize);"###,
      wire r###"_30 = copy (_31.1: usize);"###,
      [.text r###"_43 = "###, .capture .comparison, .text r###"(copy _29, const "###, .capture .number, .text r###"_usize);"###]],
    .branch 43 [(0, 29)] 28⟩,
  -- bb28
  ⟨[
      [.text r###"_42 = const "###, .capture .number, .text r###"_usize;"###]],
    .jump 35⟩,
  -- bb29
  ⟨[
      wire r###"_69 = no_retag copy (*_26);"###,
      wire r###"_70 = copy (_69.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);"###,
      wire r###"_71 = copy _70 as *const () (PtrToPtr);"###,
      wire r###"_72 = copy _71 as usize (Transmute);"###,
      wire r###"_73 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###,
      wire r###"_74 = BitAnd(copy _72, copy _73);"###,
      wire r###"_75 = Eq(copy _74, const 0_usize);"###],
    .assertion (wire r###"assert(copy _75, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _72)"###) 47⟩,
  -- bb30
  ⟨[
      wire r###"_47 = move (_48.0: usize);"###],
    .call (wire r###"_45 = count_states(move _46, copy _2, move _47)"###) 31⟩,
  -- bb31
  ⟨[],
    .call (wire r###"_44 = <Result<usize, NfaBuildError> as Try>::branch(move _45)"###) 32⟩,
  -- bb32
  ⟨[
      wire r###"_49 = discriminant(_44);"###],
    .branch 49 [(0, 33), (1, 34)] 13⟩,
  -- bb33
  ⟨[
      wire r###"_51 = copy ((_44 as Continue).0: usize);"###,
      wire r###"_42 = copy _51;"###],
    .jump 35⟩,
  -- bb34
  ⟨[
      wire r###"_50 = copy ((_44 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _50)"###) 46⟩,
  -- bb35
  ⟨[
      wire r###"_57 = copy _42;"###],
    .call [.text r###"_56 = core::num::<impl usize>::"###, .capture .checked, .text r###"(move _57, copy _29)"###] 36⟩,
  -- bb36
  ⟨[
      wire r###"_59 = &_30;"###,
      wire r###"_58 = {closure@src/nfa.rs:376:27: 376:35} { joints: move _59 };"###],
    .call (wire r###"_55 = std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>(move _56, move _58)"###) 37⟩,
  -- bb37
  ⟨[],
    .call (wire r###"_54 = std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>(move _55, const ZeroSized: {closure@src/nfa.rs:377:27: 377:35})"###) 38⟩,
  -- bb38
  ⟨[
      wire r###"_60 = NfaBuildError::StateLimit;"###],
    .call (wire r###"_53 = std::option::Option::<usize>::ok_or::<NfaBuildError>(move _54, move _60)"###) 39⟩,
  -- bb39
  ⟨[],
    .call (wire r###"_52 = <Result<usize, NfaBuildError> as Try>::branch(move _53)"###) 40⟩,
  -- bb40
  ⟨[
      wire r###"_61 = discriminant(_52);"###],
    .branch 61 [(0, 41), (1, 42)] 13⟩,
  -- bb41
  ⟨[
      wire r###"_63 = copy ((_52 as Continue).0: usize);"###,
      wire r###"_6 = copy _63;"###],
    .jump 43⟩,
  -- bb42
  ⟨[
      wire r###"_62 = copy ((_52 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _62)"###) 46⟩,
  -- bb43
  ⟨[
      wire r###"_65 = copy _6;"###,
      [.text r###"_64 = "###, .capture .comparison, .text r###"(move _65, copy _2);"###]],
    .branch 64 [(0, 45)] 44⟩,
  -- bb44
  ⟨[
      wire r###"_66 = NfaBuildError::StateLimit;"###,
      wire r###"_0 = Result::<usize, NfaBuildError>::Err(move _66);"###],
    .jump 46⟩,
  -- bb45
  ⟨[
      wire r###"_67 = copy _6;"###,
      wire r###"_0 = Result::<usize, NfaBuildError>::Ok(move _67);"###],
    .jump 46⟩,
  -- bb46
  ⟨[],
    .ret⟩,
  -- bb47
  ⟨[
      wire r###"_76 = copy _70 as *const () (PtrToPtr);"###,
      wire r###"_77 = copy _76 as usize (Transmute);"###,
      wire r###"_78 = Eq(copy _77, const 0_usize);"###,
      wire r###"_79 = BitAnd(copy _78, const true);"###,
      wire r###"_80 = Not(copy _79);"###],
    .assertion (wire r###"assert(copy _80, "null reference produced")"###) 48⟩,
  -- bb48
  ⟨[
      wire r###"_46 = &(*_70);"###,
      [.text r###"_48 = "###, .capture .overflowing, .text r###"(copy _3, const "###, .capture .number, .text r###"_usize);"###]],
    .assertion (wire r###"assert(!move (_48.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _3, const 1_usize)"###) 30⟩]

private def jointsSignature : String := r###"fn count_states::{closure#0}(_1: {closure@src/nfa.rs:376:27: 376:35}, _2: usize) -> std::option::Option<usize> {"###

private def jointsTemplate : List Template := [
  -- bb0
  ⟨[
      wire r###"_4 = no_retag copy (_1.0: &usize);"###,
      wire r###"_3 = copy (*_4);"###],
    .call [.text r###"_0 = core::num::<impl usize>::"###, .capture .checked, .text r###"(copy _2, move _3)"###] 1⟩,
  -- bb1
  ⟨[],
    .ret⟩]

private def terminalSignature : String := r###"fn count_states::{closure#1}(_1: {closure@src/nfa.rs:377:27: 377:35}, _2: usize) -> std::option::Option<usize> {"###

private def terminalTemplate : List Template := [
  -- bb0
  ⟨[],
    .call [.text r###"_0 = core::num::<impl usize>::"###, .capture .checked, .text r###"(copy _2, const "###, .capture .number, .text r###"_usize)"###] 1⟩,
  -- bb1
  ⟨[],
    .ret⟩]

private def sumSignature : String := r###"fn sum_states(_1: usize, _2: &[Expr], _3: usize, _4: usize) -> Result<usize, NfaBuildError> {"###

private def sumTemplate : List Template := [
  -- bb0
  ⟨[
      wire r###"_5 = copy _1;"###],
    .call (wire r###"_6 = <&[Expr] as IntoIterator>::into_iter(copy _2)"###) 1⟩,
  -- bb1
  ⟨[
      wire r###"_7 = move _6;"###],
    .jump 2⟩,
  -- bb2
  ⟨[
      wire r###"_9 = &mut _7;"###],
    .call (wire r###"_8 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _9)"###) 3⟩,
  -- bb3
  ⟨[
      wire r###"_10 = discriminant(_8);"###],
    .branch 10 [(0, 6), (1, 5)] 4⟩,
  -- bb4
  ⟨[],
    .dead⟩,
  -- bb5
  ⟨[
      wire r###"_11 = copy ((_8 as Some).0: &ast::Expr);"###,
      wire r###"_15 = copy _5;"###,
      [.text r###"_19 = "###, .capture .overflowing, .text r###"(copy _4, const "###, .capture .number, .text r###"_usize);"###]],
    .assertion (wire r###"assert(!move (_19.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, const 1_usize)"###) 7⟩,
  -- bb6
  ⟨[
      wire r###"_30 = copy _5;"###,
      wire r###"_0 = Result::<usize, NfaBuildError>::Ok(move _30);"###],
    .jump 18⟩,
  -- bb7
  ⟨[
      wire r###"_18 = move (_19.0: usize);"###],
    .call (wire r###"_17 = count_states(copy _11, copy _3, move _18)"###) 8⟩,
  -- bb8
  ⟨[],
    .call (wire r###"_16 = <Result<usize, NfaBuildError> as Try>::branch(move _17)"###) 9⟩,
  -- bb9
  ⟨[
      wire r###"_20 = discriminant(_16);"###],
    .branch 20 [(0, 10), (1, 11)] 4⟩,
  -- bb10
  ⟨[
      wire r###"_22 = copy ((_16 as Continue).0: usize);"###],
    .call [.text r###"_14 = core::num::<impl usize>::"###, .capture .checked, .text r###"(move _15, copy _22)"###] 12⟩,
  -- bb11
  ⟨[
      wire r###"_21 = copy ((_16 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _21)"###) 18⟩,
  -- bb12
  ⟨[
      wire r###"_23 = NfaBuildError::StateLimit;"###],
    .call (wire r###"_13 = std::option::Option::<usize>::ok_or::<NfaBuildError>(move _14, move _23)"###) 13⟩,
  -- bb13
  ⟨[],
    .call (wire r###"_12 = <Result<usize, NfaBuildError> as Try>::branch(move _13)"###) 14⟩,
  -- bb14
  ⟨[
      wire r###"_24 = discriminant(_12);"###],
    .branch 24 [(0, 15), (1, 16)] 4⟩,
  -- bb15
  ⟨[
      wire r###"_26 = copy ((_12 as Continue).0: usize);"###,
      wire r###"_5 = copy _26;"###,
      wire r###"_28 = copy _5;"###,
      [.text r###"_27 = "###, .capture .comparison, .text r###"(move _28, copy _3);"###]],
    .branch 27 [(0, 2)] 17⟩,
  -- bb16
  ⟨[
      wire r###"_25 = copy ((_12 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"###],
    .call (wire r###"_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _25)"###) 18⟩,
  -- bb17
  ⟨[
      wire r###"_29 = NfaBuildError::StateLimit;"###,
      wire r###"_0 = Result::<usize, NfaBuildError>::Err(move _29);"###],
    .jump 18⟩,
  -- bb18
  ⟨[],
    .ret⟩]

private def astHeader : String := "const MAX_AST_DEPTH: usize = {"

private def astTemplate : List (List Piece) := [
  wire astHeader,
  wire "    let mut _0: usize;",
  wire "    let mut _1: usize;",
  wire "    let mut _2: usize;",
  wire "    let mut _3: (usize, bool);",
  wire "    let mut _4: (usize, bool);",
  wire "    let mut _5: (usize, bool);",
  wire "    bb0: {",
  wire "        StorageLive(_1);",
  wire "        StorageLive(_2);",
  [.text "        _3 = ", .capture .overflowing, .text "(const parser::MAX_GROUP_DEPTH, const ",
    .capture .number, .text "_usize);"],
  wire r###"        assert(!move (_3.1: bool), "attempt to compute `{} + {}`, which would overflow", const parser::MAX_GROUP_DEPTH, const 1_usize) -> [success: bb1, unwind: bb4];"###,
  wire "    }",
  wire "    bb1: {",
  wire "        _2 = move (_3.0: usize);",
  [.text "        _4 = ", .capture .overflowing, .text "(const ", .capture .number,
    .text "_usize, copy _2);"],
  wire r###"        assert(!move (_4.1: bool), "attempt to compute `{} * {}`, which would overflow", const 3_usize, move _2) -> [success: bb2, unwind: bb4];"###,
  wire "    }",
  wire "    bb2: {",
  wire "        _1 = move (_4.0: usize);",
  wire "        StorageDead(_2);",
  [.text "        _5 = ", .capture .overflowing, .text "(copy _1, const ", .capture .number,
    .text "_usize);"],
  wire r###"        assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", move _1, const 1_usize) -> [success: bb3, unwind: bb4];"###,
  wire "    }",
  wire "    bb3: {",
  wire "        _0 = move (_5.0: usize);",
  wire "        StorageDead(_1);",
  wire "        return;",
  wire "    }",
  wire "    bb4 (cleanup): {",
  wire "        resume;",
  wire "    }",
  wire "}"]

private def checkedCtfe (op : Binary) (left right : Nat) : Option Nat := do
  guard (op != .sub || right ≤ left)
  let result := op.eval left right
  guard (result < UInt64.size)
  return result

/-- Follow the three checked CTFE operations in dependency order. An overflow
follows the cleanup edge, so the constant has no value for admission. -/
@[no_expose] def depthBound (rows : List String) : Option Nat := do
  let [entry] := rows.filter (·.startsWith "const MAX_AST_DEPTH:") | none
  let (body, _) ← Artifact.readBody astHeader (rows.dropWhile (· != entry))
  let [.binary first, .number offset, .binary second, .number factor,
      .binary third, .number last] ← readStatements astTemplate ((Artifact.rows body).filter (· != "")) | none
  let groups ← GuardMir.depthConstant rows
  let intermediate ← checkedCtfe first groups offset
  let scaled ← checkedCtfe second factor intermediate
  checkedCtfe third scaled last


structure Bodies where
  constructorEntry : Body
  constructor : Body
  entry : Body
  count : Body
  joints : Body
  terminal : Body
  sum : Body

def select (bodies : List Body) : Option Bodies := do
  let atLine (n : Nat) := bodies.find? (·.first == n)
  return ⟨← atLine 78205, ← atLine 78221, ← atLine 78330, ← atLine 78344, ← atLine 78758, ← atLine 78776, ← atLine 78789⟩

structure Program where
  initialDepth : Nat
  flow : Flow
  lengthCheck : Compare
  deriving Repr

/-- Recognize instructions from the selected bodies and read the arguments to
all size operations. The templates certify the local dataflow and control flow
leading to and from each decoded operation. -/
@[no_expose] def decodeBodies (b : Bodies) : Option Program := do
  guard (b.constructorEntry.signature == constructorEntrySignature &&
    b.constructor.signature == constructorSignature &&
    b.entry.signature == entrySignature && b.count.signature == countSignature &&
    b.joints.signature == jointsSignature && b.terminal.signature == terminalSignature &&
    b.sum.signature == sumSignature)
  let [] ← readBlocks constructorEntryTemplate b.constructorEntry.blocks | none
  let [.compare lengthCheck] ← readBlocks constructorTemplate b.constructor.blocks | none
  let [.number entry] ← readBlocks entryTemplate b.entry.blocks | none
  let [.compare depth, .number leaf, .number concatSeed, .number altSeed,
      .binary openCopies, .number openMinimum, .binary closedCopies, .binary closedJoints,
      .number openJoints, .compare skip, .number skipAt, .number skippedBody,
      .binary repeatMul, .compare countCap, .binary repeatDepth, .number repeatOffset] ←
    readBlocks countTemplate b.count.blocks | none
  let [.binary repeatJoints] ← readBlocks jointsTemplate b.joints.blocks | none
  let [.binary repeatEnd, .number terminal] ← readBlocks terminalTemplate b.terminal.blocks | none
  let [.binary sumDepth, .number sumOffset, .binary sumAdd, .compare sumCap] ←
    readBlocks sumTemplate b.sum.blocks | none
  return ⟨entry, ⟨depth, leaf, concatSeed, altSeed, openCopies, openMinimum, openJoints,
    closedCopies, closedJoints, skip, skipAt, skippedBody, repeatDepth, repeatOffset,
    repeatMul, repeatJoints, repeatEnd, terminal, countCap, sumDepth, sumOffset, sumAdd, sumCap⟩,
    lengthCheck⟩

def decode (bodies : List Body) : Option Program :=
  select bodies >>= decodeBodies

def Program.admits (p : Program) : Bool :=
  p.lengthCheck.observes .eq && (p.initialDepth == 1 && p.flow.admits)

/-- This can be applied to freshly regenerated pins, before comparison with
any released file digest. -/
def admit (bodies : List Body) : Bool :=
  (decode bodies).any Program.admits

/-- Combine reusable body admission with the CTFE check on relocated rows. -/
def admitImage (rows : List String) (bodies : List Body) (expectedDepth : Nat := 388) : Bool :=
  (depthBound rows == some expectedDepth) && admit bodies

/-- The decoded image is selected from the generated table, with every byte
of each consumed block certified against the input MIR rows. -/
theorem pinned_bound {rows : List String} {starts : List Nat} {b : Bodies}
    (checked : GuardMir.check rows starts = true)
    (selects : select Fix04.PublicPin.pinBodies = some b)
    (mem : ∀ n ∈ [78205, 78221, 78330, 78344, 78758, 78776, 78789], n ∈ starts) :
    Bound b.constructorEntry rows ∧ Bound b.constructor rows ∧
      Bound b.entry rows ∧ Bound b.count rows ∧ Bound b.joints rows ∧
      Bound b.terminal rows ∧ Bound b.sum rows := by
  obtain ⟨constructorEntry, hec, bec⟩ := GuardMir.selected checked (mem 78205 (by simp))
  obtain ⟨constructor, hco, bco⟩ := GuardMir.selected checked (mem 78221 (by simp))
  obtain ⟨entry, he, be⟩ := GuardMir.selected checked (mem 78330 (by simp))
  obtain ⟨count, hc, bc⟩ := GuardMir.selected checked (mem 78344 (by simp))
  obtain ⟨joints, hj, bj⟩ := GuardMir.selected checked (mem 78758 (by simp))
  obtain ⟨terminal, ht, bt⟩ := GuardMir.selected checked (mem 78776 (by simp))
  obtain ⟨sum, hs, bs⟩ := GuardMir.selected checked (mem 78789 (by simp))
  simp [select, hec, hco, he, hc, hj, ht, hs] at selects
  cases selects
  exact ⟨bec, bco, be, bc, bj, bt, bs⟩

end RegexRel.SourceMatch.Trust.SizeMir10
