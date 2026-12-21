module

public import RegexRel.RustNfaCompile
public import RegexRel.SourceRelation.Pin

/-! A checked projection of forward Thompson construction on a supplied AST.
The executable schedule consumes the decoded ExprKind and Option arms,
fragment endpoints, and edge operands. State allocation uses the length
and append contract in RustNfaBuilderPrimitives.allocate. The epsilon and
transition writes use appendEpsilon and appendTransition for indexed row
updates after each allocation. The charset contracts preserve the cloned
interval list and construct [value, value] for a literal. Rust ranges
use ordered bounded enumeration. Boxes, alignment, null checks and Vec
relocation use their normal-return memory contracts. Preflight and fuel
are proof-side admission guards. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Compiler

open RustAstAdapter (Expr CheckedSet)
open RustNfaArena RustNfaBuilderPrimitives
open RustNfaBuilderLists (Builder)
open RustNfaBuilderAtoms (Kind literalLabel)
open RustNfaBuilderBoundedRepeat (RepeatOutput)
open SourceMatch.Artifact (rows readBody)
open SourceRelation.Pin (Block)

inductive Endpoint where
  | entry
  | exit
  deriving DecidableEq

def Endpoint.pick (point : Endpoint) (entry exit : Nat) : Nat :=
  match point with
  | .entry => entry
  | .exit => exit

inductive OptionalTarget where
  | childStart
  | childEnd
  | join
  deriving DecidableEq

def OptionalTarget.pick (target : OptionalTarget) (child : Nfa) (join : Nat) : Nat :=
  match target with
  | .childStart => child.start
  | .childEnd => child.accept
  | .join => join

structure Branch where
  targets : List (Nat × Nat)
  fallback : Nat
  deriving DecidableEq

def Branch.select (branch : Branch) (tag : Nat) : Nat :=
  ((branch.targets.find? (fun arm => arm.1 == tag)).map Prod.snd).getD branch.fallback

def Branch.boolean (branch : Branch) (test : Bool) : Nat :=
  branch.select (if test then 1 else 0)

structure Program where
  entryField : Endpoint
  exitField : Endpoint
  emptyFrom : Endpoint
  emptyTo : Endpoint
  transitionEmpty : Branch
  dispatch : Branch
  concatFirst : Branch
  concatTail : Branch
  altTail : Branch
  requiredCopies : Branch
  maximumCase : Branch
  optionalCopies : Branch
  optionalEnter : OptionalTarget
  lastRequired : Branch
  repeatBackFrom : Endpoint
  repeatBackTo : Endpoint
  deriving DecidableEq

def canonical : Program where
  entryField := .entry
  exitField := .exit
  emptyFrom := .entry
  emptyTo := .exit
  transitionEmpty := ⟨[(0, 2)], 4⟩
  dispatch := ⟨[(0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 7), (7, 7)], 1⟩
  concatFirst := ⟨[(1, 19), (0, 20)], 1⟩
  concatTail := ⟨[(0, 26), (1, 25)], 1⟩
  altTail := ⟨[(0, 35), (1, 34)], 1⟩
  requiredCopies := ⟨[(0, 7), (1, 6)], 5⟩
  maximumCase := ⟨[(0, 10), (1, 11)], 5⟩
  optionalCopies := ⟨[(0, 16), (1, 15)], 5⟩
  optionalEnter := .childStart
  lastRequired := ⟨[(0, 23), (1, 24)], 5⟩
  repeatBackFrom := .exit
  repeatBackTo := .entry

structure Sites where
  first : Nat
  header : String
  fixed : List Block

def Sites.capture (sites : Sites) (image : List String) : Option (List String) := do
  let (text, _) ← readBody sites.header (image.drop (sites.first - 1))
  let body := rows text
  if sites.fixed.all (fun block => block.select body == some block.body) then
    pure body
  else none

def blockAt (body : List String) (id : Nat) : Option String :=
  (Block.mk id "").select body

def defaultStateSites : Sites := ⟨51103,
  "fn nfa::<impl at src/nfa.rs:10:24: 10:31>::default() -> State {", [
  ⟨0, r###"        _1 = <Vec<usize> as Default>::default() -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _2 = <Vec<Transition> as Default>::default() -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2, r###"        _0 = State { epsilon: move _1, transitions: move _2 };
        return;
"###⟩
  ]⟩

def fromExprSites : Sites := ⟨51253,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::from_expr(_1: &Expr) -> Nfa {", [
  ⟨0, r###"        _3 = Vec::<State>::new() -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _2 = nfa::Builder { states: move _3 };
        _5 = &mut _2;
        _4 = nfa::Builder::build(move _5, copy _1) -> [return: bb2, unwind unreachable];
"###⟩
  ]⟩

def stateSites : Sites := ⟨52178,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::state(_1: &mut nfa::Builder) -> usize {", [
  ⟨0, r###"        _2 = &((*_1).0: std::vec::Vec<nfa::State>);
        _0 = Vec::<State>::len(move _2) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _4 = &mut ((*_1).0: std::vec::Vec<nfa::State>);
        _5 = <State as Default>::default() -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2, r###"        _3 = Vec::<State>::push(move _4, move _5) -> [return: bb3, unwind unreachable];
"###⟩,
  ⟨3, r###"        return;
"###⟩
  ]⟩

def epsilonSites : Sites := ⟨52208,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::epsilon(_1: &mut nfa::Builder, _2: usize, _3: usize) -> () {", [
  ⟨0, r###"        _7 = &mut ((*_1).0: std::vec::Vec<nfa::State>);
        _6 = <Vec<State> as IndexMut<usize>>::index_mut(move _7, copy _2) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _5 = &mut ((*_6).0: std::vec::Vec<usize>);
        _4 = Vec::<usize>::push(move _5, copy _3) -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2, r###"        return;
"###⟩
  ]⟩

def transitionSites : Sites := ⟨52233,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::transition(_1: &mut nfa::Builder, _2: usize, _3: usize, _4: CharSet) -> () {", [
  ⟨0, r###"        _13 = const false;
        _13 = const true;
        _6 = &_4;
        _5 = CharSet::is_empty(move _6) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨2, r###"        _10 = &mut ((*_1).0: std::vec::Vec<nfa::State>);
        _9 = <Vec<State> as IndexMut<usize>>::index_mut(move _10, copy _2) -> [return: bb3, unwind unreachable];
"###⟩,
  ⟨3, r###"        _8 = &mut ((*_9).1: std::vec::Vec<nfa::Transition>);
        _13 = const false;
        _12 = move _4;
        _11 = Transition { set: move _12, target: copy _3 };
        _7 = Vec::<Transition>::push(move _8, move _11) -> [return: bb4, unwind unreachable];
"###⟩,
  ⟨4, r###"        switchInt(copy _13) -> [0: bb5, otherwise: bb6];
"###⟩,
  ⟨5, r###"        return;
"###⟩,
  ⟨6, r###"        drop(_4) -> [return: bb5, unwind unreachable];
"###⟩
  ]⟩

def emptySites : Sites := ⟨52286,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::empty(_1: &mut nfa::Builder) -> Fragment {", [
  ⟨0, r###"        _2 = nfa::Builder::state(copy _1) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _3 = nfa::Builder::state(copy _1) -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨3, r###"        _0 = Fragment { start: copy _2, end: copy _3 };
        return;
"###⟩
  ]⟩

def buildSites : Sites := ⟨52317,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::build(_1: &mut nfa::Builder, _2: &Expr) -> Fragment {", [
  ⟨1, r###"        unreachable;
"###⟩,
  ⟨2, r###"        _50 = &(((*_3) as Repeat).0: std::boxed::Box<ast::Expr>);
        _51 = &(((*_3) as Repeat).1: usize);
        _52 = &(((*_3) as Repeat).2: std::option::Option<usize>);
        _56 = no_retag copy (*_50);
        _57 = copy (_56.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);
        _58 = copy _57 as *const () (PtrToPtr);
        _59 = copy _58 as usize (Transmute);
        _60 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _61 = BitAnd(copy _59, copy _60);
        _62 = Eq(copy _61, const 0_usize);
        assert(copy _62, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _59) -> [success: bb39, unwind unreachable];
"###⟩,
  ⟨3, r###"        _36 = &(((*_3) as Alt).0: std::vec::Vec<ast::Expr>);
        _37 = nfa::Builder::state(copy _1) -> [return: bb29, unwind unreachable];
"###⟩,
  ⟨4, r###"        _16 = &(((*_3) as Concat).0: std::vec::Vec<ast::Expr>);
        _18 = <Vec<Expr> as Deref>::deref(copy _16) -> [return: bb16, unwind unreachable];
"###⟩,
  ⟨5, r###"        _11 = &(((*_3) as CharSet).0: charset::CharSet);
        _12 = nfa::Builder::state(copy _1) -> [return: bb12, unwind unreachable];
"###⟩,
  ⟨6, r###"        _5 = &(((*_3) as Literal).0: char);
        _6 = nfa::Builder::state(copy _1) -> [return: bb8, unwind unreachable];
"###⟩,
  ⟨7, r###"        _0 = nfa::Builder::empty(copy _1) -> [return: bb38, unwind unreachable];
"###⟩,
  ⟨8, r###"        _7 = nfa::Builder::state(copy _1) -> [return: bb9, unwind unreachable];
"###⟩,
  ⟨9, r###"        _10 = copy (*_5);
        _9 = CharSet::singleton(move _10) -> [return: bb10, unwind unreachable];
"###⟩,
  ⟨10, r###"        _8 = nfa::Builder::transition(copy _1, copy _6, copy _7, move _9) -> [return: bb11, unwind unreachable];
"###⟩,
  ⟨11, r###"        _0 = Fragment { start: copy _6, end: copy _7 };
        goto -> bb38;
"###⟩,
  ⟨12, r###"        _13 = nfa::Builder::state(copy _1) -> [return: bb13, unwind unreachable];
"###⟩,
  ⟨13, r###"        _15 = <CharSet as Clone>::clone(copy _11) -> [return: bb14, unwind unreachable];
"###⟩,
  ⟨14, r###"        _14 = nfa::Builder::transition(copy _1, copy _12, copy _13, move _15) -> [return: bb15, unwind unreachable];
"###⟩,
  ⟨15, r###"        _0 = Fragment { start: copy _12, end: copy _13 };
        goto -> bb38;
"###⟩,
  ⟨16, r###"        _17 = core::slice::<impl [Expr]>::iter(copy _18) -> [return: bb17, unwind unreachable];
"###⟩,
  ⟨17, r###"        _21 = &mut _17;
        _20 = <std::slice::Iter<'_, Expr> as Iterator>::next(move _21) -> [return: bb18, unwind unreachable];
"###⟩,
  ⟨19, r###"        _19 = copy ((_20 as Some).0: &ast::Expr);
        _23 = nfa::Builder::build(copy _1, copy _19) -> [return: bb21, unwind unreachable];
"###⟩,
  ⟨20, r###"        _0 = nfa::Builder::empty(copy _1) -> [return: bb38, unwind unreachable];
"###⟩,
  ⟨21, r###"        _25 = move _17;
        _24 = <std::slice::Iter<'_, Expr> as IntoIterator>::into_iter(move _25) -> [return: bb22, unwind unreachable];
"###⟩,
  ⟨22, r###"        _26 = move _24;
        goto -> bb23;
"###⟩,
  ⟨23, r###"        _28 = &mut _26;
        _27 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _28) -> [return: bb24, unwind unreachable];
"###⟩,
  ⟨25, r###"        _30 = copy ((_27 as Some).0: &ast::Expr);
        _31 = nfa::Builder::build(copy _1, copy _30) -> [return: bb27, unwind unreachable];
"###⟩,
  ⟨26, r###"        _0 = copy _23;
        goto -> bb38;
"###⟩,
  ⟨27, r###"        _33 = copy (_23.1: usize);
        _34 = copy (_31.0: usize);
        _32 = nfa::Builder::epsilon(copy _1, move _33, move _34) -> [return: bb28, unwind unreachable];
"###⟩,
  ⟨28, r###"        _35 = copy (_31.1: usize);
        (_23.1: usize) = move _35;
        goto -> bb23;
"###⟩,
  ⟨29, r###"        _38 = nfa::Builder::state(copy _1) -> [return: bb30, unwind unreachable];
"###⟩,
  ⟨30, r###"        _39 = <&Vec<Expr> as IntoIterator>::into_iter(copy _36) -> [return: bb31, unwind unreachable];
"###⟩,
  ⟨31, r###"        _40 = move _39;
        goto -> bb32;
"###⟩,
  ⟨32, r###"        _42 = &mut _40;
        _41 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _42) -> [return: bb33, unwind unreachable];
"###⟩,
  ⟨34, r###"        _44 = copy ((_41 as Some).0: &ast::Expr);
        _45 = nfa::Builder::build(copy _1, copy _44) -> [return: bb36, unwind unreachable];
"###⟩,
  ⟨35, r###"        _0 = Fragment { start: copy _37, end: copy _38 };
        goto -> bb38;
"###⟩,
  ⟨36, r###"        _47 = copy (_45.0: usize);
        _46 = nfa::Builder::epsilon(copy _1, copy _37, move _47) -> [return: bb37, unwind unreachable];
"###⟩,
  ⟨37, r###"        _49 = copy (_45.1: usize);
        _48 = nfa::Builder::epsilon(copy _1, move _49, copy _38) -> [return: bb32, unwind unreachable];
"###⟩,
  ⟨38, r###"        return;
"###⟩,
  ⟨39, r###"        _63 = copy _57 as *const () (PtrToPtr);
        _64 = copy _63 as usize (Transmute);
        _65 = Eq(copy _64, const 0_usize);
        _66 = BitAnd(copy _65, const true);
        _67 = Not(copy _66);
        assert(copy _67, "null reference produced") -> [success: bb40, unwind unreachable];
"###⟩,
  ⟨40, r###"        _53 = &(*_57);
        _54 = copy (*_51);
        _55 = copy (*_52);
        _0 = nfa::Builder::repeat(copy _1, move _53, move _54, move _55) -> [return: bb38, unwind unreachable];
"###⟩
  ]⟩

def repeatSites : Sites := ⟨52661,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::repeat(_1: &mut nfa::Builder, _2: &Expr, _3: usize, _4: std::option::Option<usize>) -> Fragment {", [
  ⟨0, r###"        _5 = nfa::Builder::empty(copy _1) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _6 = std::option::Option::<Fragment>::None;
        _8 = std::ops::Range::<usize> { start: const 0_usize, end: copy _3 };
        _7 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _8) -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2, r###"        _9 = move _7;
        goto -> bb3;
"###⟩,
  ⟨3, r###"        _11 = &mut _9;
        _10 = <std::ops::Range<usize> as Iterator>::next(copy _11) -> [return: bb4, unwind unreachable];
"###⟩,
  ⟨5, r###"        unreachable;
"###⟩,
  ⟨6, r###"        _13 = nfa::Builder::build(copy _1, copy _2) -> [return: bb8, unwind unreachable];
"###⟩,
  ⟨8, r###"        _15 = copy (_5.1: usize);
        _16 = copy (_13.0: usize);
        _14 = nfa::Builder::epsilon(copy _1, move _15, move _16) -> [return: bb9, unwind unreachable];
"###⟩,
  ⟨9, r###"        _17 = copy (_13.1: usize);
        (_5.1: usize) = move _17;
        _18 = std::option::Option::<Fragment>::Some(copy _13);
        _6 = move _18;
        goto -> bb3;
"###⟩,
  ⟨10, r###"        _36 = nfa::Builder::state(copy _1) -> [return: bb22, unwind unreachable];
"###⟩,
  ⟨11, r###"        _20 = copy ((_4 as Some).0: usize);
        _22 = std::ops::Range::<usize> { start: copy _3, end: copy _20 };
        _21 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _22) -> [return: bb12, unwind unreachable];
"###⟩,
  ⟨12, r###"        _23 = move _21;
        goto -> bb13;
"###⟩,
  ⟨13, r###"        _25 = &mut _23;
        _24 = <std::ops::Range<usize> as Iterator>::next(copy _25) -> [return: bb14, unwind unreachable];
"###⟩,
  ⟨15, r###"        _27 = nfa::Builder::state(copy _1) -> [return: bb17, unwind unreachable];
"###⟩,
  ⟨16, r###"        _0 = copy _5;
        goto -> bb32;
"###⟩,
  ⟨17, r###"        _28 = nfa::Builder::build(copy _1, copy _2) -> [return: bb18, unwind unreachable];
"###⟩,
  ⟨18, r###"        _30 = copy (_5.1: usize);
        _29 = nfa::Builder::epsilon(copy _1, move _30, copy _27) -> [return: bb19, unwind unreachable];
"###⟩,
  ⟨20, r###"        _35 = copy (_28.1: usize);
        _34 = nfa::Builder::epsilon(copy _1, move _35, copy _27) -> [return: bb21, unwind unreachable];
"###⟩,
  ⟨21, r###"        (_5.1: usize) = copy _27;
        goto -> bb13;
"###⟩,
  ⟨23, r###"        _44 = nfa::Builder::build(copy _1, copy _2) -> [return: bb27, unwind unreachable];
"###⟩,
  ⟨24, r###"        _38 = copy ((_6 as Some).0: nfa::Fragment);
        _40 = copy (_5.1: usize);
        _39 = nfa::Builder::epsilon(copy _1, move _40, copy _36) -> [return: bb25, unwind unreachable];
"###⟩,
  ⟨26, r###"        (_5.1: usize) = copy _36;
        _0 = copy _5;
        goto -> bb32;
"###⟩,
  ⟨27, r###"        _46 = copy (_5.1: usize);
        _45 = nfa::Builder::epsilon(copy _1, move _46, copy _36) -> [return: bb28, unwind unreachable];
"###⟩,
  ⟨28, r###"        _48 = copy (_5.1: usize);
        _49 = copy (_44.0: usize);
        _47 = nfa::Builder::epsilon(copy _1, move _48, move _49) -> [return: bb29, unwind unreachable];
"###⟩,
  ⟨29, r###"        _51 = copy (_44.1: usize);
        _50 = nfa::Builder::epsilon(copy _1, move _51, copy _36) -> [return: bb30, unwind unreachable];
"###⟩,
  ⟨30, r###"        _53 = copy (_44.1: usize);
        _54 = copy (_44.0: usize);
        _52 = nfa::Builder::epsilon(copy _1, move _53, move _54) -> [return: bb31, unwind unreachable];
"###⟩,
  ⟨31, r###"        (_5.1: usize) = copy _36;
        _0 = copy _5;
        goto -> bb32;
"###⟩,
  ⟨32, r###"        return;
"###⟩
  ]⟩

def singletonSites : Sites := ⟨29421,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::singleton(_1: char) -> CharSet {", [
  ⟨0, r###"        _2 = copy _1 as u32 (IntToInt);
        _4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _5 = Interval::new(copy _2, copy _2) -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2, r###"        _6 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);
        _7 = copy _6 as *const () (PtrToPtr);
        _8 = copy _7 as usize (Transmute);
        _9 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _10 = BitAnd(copy _8, copy _9);
        _11 = Eq(copy _10, const 0_usize);
        assert(copy _11, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _8) -> [success: bb4, unwind unreachable];
"###⟩,
  ⟨3, r###"        _0 = CharSet { intervals: move _3 };
        return;
"###⟩,
  ⟨4, r###"        _12 = copy _6 as *const () (PtrToPtr);
        _13 = copy _12 as usize (Transmute);
        _14 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _15 = Eq(copy _13, const 0_usize);
        _16 = BitAnd(copy _15, copy _14);
        _17 = Not(copy _16);
        assert(copy _17, "null pointer dereference occurred") -> [success: bb5, unwind unreachable];
"###⟩,
  ⟨5, r###"        (((*_6).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];
        _3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];
"###⟩
  ]⟩

def cloneSetSites : Sites := ⟨29194,
  "fn charset::<impl at src/charset.rs:21:10: 21:15>::clone(_1: &CharSet) -> CharSet {", [
  ⟨0, r###"        _3 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _2 = <Vec<Interval> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _0 = CharSet { intervals: move _2 };
        return;
"###⟩
  ]⟩

def isEmptySites : Sites := ⟨30805,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::is_empty(_1: &CharSet) -> bool {", [
  ⟨0, r###"        _2 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _0 = Vec::<Interval>::is_empty(move _2) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        return;
"###⟩
  ]⟩

def intervalSites : Sites := ⟨29140,
  "fn charset::<impl at src/charset.rs:10:1: 10:14>::new(_1: u32, _2: u32) -> Interval {", [
  ⟨0, r###"        _3 = Le(copy _1, copy _2);
        switchInt(move _3) -> [0: bb1, otherwise: bb2];
"###⟩,
  ⟨1, r###"        _4 = panic(const "assertion failed: start <= end") -> unwind unreachable;
"###⟩,
  ⟨2, r###"        _0 = Interval { start: copy _1, end: copy _2 };
        return;
"###⟩
  ]⟩

def dropOpening (opening text : String) : Option String :=
  (text.dropPrefix? opening).map String.Slice.copy

def decodeEdge (text : String) : Option (Nat × Nat) := do
  let [tag, next] := text.splitOn ": bb" | none
  pure (← tag.toNat?, ← next.toNat?)

def decodeBranch (body : List String) (id : Nat) (opening : String) : Option Branch := do
  let body ← blockAt body id
  let arms ← dropOpening (opening ++ " -> [") body
  let [explicit, fallback] := arms.splitOn ", otherwise: bb" | none
  let [otherwise, ""] := fallback.splitOn "];\n" | none
  pure ⟨← (explicit.splitOn ", ").mapM decodeEdge, ← otherwise.toNat?⟩

def endpointField (text : String) : Option Endpoint :=
  match text with
  | "0" => some .entry
  | "1" => some .exit
  | _ => none

def endpointLocal (entry exit : String) (text : String) : Option Endpoint :=
  if text = entry then some .entry else if text = exit then some .exit else none

def decodeFields (body : List String) : Option (Endpoint × Endpoint) := do
  let text ← dropOpening
    "        _6 = move (_2.0: std::vec::Vec<nfa::State>);\n        _7 = copy (_4." (← blockAt body 2)
  let [entry, rest] := text.splitOn ": usize);\n        _8 = copy (_4." | none
  let [exit, ""] := rest.splitOn
    ": usize);\n        _0 = Nfa { states: move _6, start: move _7, accept: move _8 };\n        return;\n" | none
  pure (← endpointField entry, ← endpointField exit)

def decodeEmptyEdge (body : List String) : Option (Endpoint × Endpoint) := do
  let text ← dropOpening "        _4 = nfa::Builder::epsilon(copy _1, copy _" (← blockAt body 2)
  let [source, rest] := text.splitOn ", copy _" | none
  let [target, ""] := rest.splitOn ") -> [return: bb3, unwind unreachable];\n" | none
  pure (← endpointLocal "2" "3" source, ← endpointLocal "2" "3" target)

def decodeRepeatEdge (body : List String) : Option (Endpoint × Endpoint) := do
  let text ← dropOpening "        _42 = copy (_38." (← blockAt body 25)
  let [source, rest] := text.splitOn ": usize);\n        _43 = copy (_38." | none
  let [target, ""] := rest.splitOn
    ": usize);\n        _41 = nfa::Builder::epsilon(copy _1, move _42, move _43) -> [return: bb26, unwind unreachable];\n" | none
  pure (← endpointField source, ← endpointField target)

def decodeOptionalTarget (body : List String) : Option OptionalTarget := do
  let text ← dropOpening "        _32 = copy (_5.1: usize);\n        _33 = copy " (← blockAt body 19)
  let [target, ""] := text.splitOn
    ";\n        _31 = nfa::Builder::epsilon(copy _1, move _32, move _33) -> [return: bb20, unwind unreachable];\n" | none
  match target with
  | "(_28.0: usize)" => some .childStart
  | "(_28.1: usize)" => some .childEnd
  | "_27" => some .join
  | _ => none

def decodeCandidate (mir : String) : Option Program := do
  let image := rows mir
  let _ ← defaultStateSites.capture image
  let fromExpr ← fromExprSites.capture image
  let _ ← stateSites.capture image
  let _ ← epsilonSites.capture image
  let transition ← transitionSites.capture image
  let empty ← emptySites.capture image
  let build ← buildSites.capture image
  let repeatBody ← repeatSites.capture image
  let _ ← singletonSites.capture image
  let _ ← cloneSetSites.capture image
  let _ ← isEmptySites.capture image
  let _ ← intervalSites.capture image
  let (entryField, exitField) ← decodeFields fromExpr
  let (emptyFrom, emptyTo) ← decodeEmptyEdge empty
  let transitionEmpty ← decodeBranch transition 1 "        switchInt(move _5)"
  let dispatch ← decodeBranch build 0
    "        _3 = &((*_2).0: ast::ExprKind);\n        _4 = discriminant((*_3));\n        switchInt(move _4)"
  let concatFirst ← decodeBranch build 18 "        _22 = discriminant(_20);\n        switchInt(move _22)"
  let concatTail ← decodeBranch build 24 "        _29 = discriminant(_27);\n        switchInt(move _29)"
  let altTail ← decodeBranch build 33 "        _43 = discriminant(_41);\n        switchInt(move _43)"
  let requiredCopies ← decodeBranch repeatBody 4 "        _12 = discriminant(_10);\n        switchInt(move _12)"
  let maximumCase ← decodeBranch repeatBody 7 "        _19 = discriminant(_4);\n        switchInt(move _19)"
  let optionalCopies ← decodeBranch repeatBody 14 "        _26 = discriminant(_24);\n        switchInt(move _26)"
  let optionalEnter ← decodeOptionalTarget repeatBody
  let lastRequired ← decodeBranch repeatBody 22 "        _37 = discriminant(_6);\n        switchInt(move _37)"
  let (repeatFrom, repeatTo) ← decodeRepeatEdge repeatBody
  pure ⟨entryField, exitField, emptyFrom, emptyTo, transitionEmpty, dispatch, concatFirst, concatTail,
    altTail, requiredCopies, maximumCase, optionalCopies, optionalEnter, lastRequired, repeatFrom, repeatTo⟩

def decode (mir : String) : Option Program := do
  let program ← decodeCandidate mir
  if program = canonical then pure program else none

theorem decoded_canonical {mir : String} {program : Program}
    (checked : decode mir = some program) : program = canonical := by
  unfold decode at checked
  cases candidate : decodeCandidate mir with
  | none => simp [candidate] at checked
  | some p =>
    rw [candidate] at checked
    change (if p = canonical then some p else none) = some program at checked
    split at checked
    · rename_i equal
      exact (Option.some.inj checked).symm.trans equal
    · contradiction

def labelEdge (program : Program) (resources : Resources) (arena : Arena)
    (source target : Nat) (label : CheckedSet) : Option Arena :=
  match program.transitionEmpty.boolean label.val.isEmpty with
  | 2 => appendTransition resources arena source target label
  | 4 => do
    let _ ← readState arena source
    if target < arena.length ∧ labelAdmitted label = true then pure arena else none
  | _ => none

def atom (program : Program) (resources : Resources) (arena : Arena) (kind : Kind) : Option Nfa := do
  let (entry, first) ← allocate resources arena
  let (exit, pair) ← allocate resources first
  let states ← match kind with
    | .disconnected => some pair
    | .epsilon =>
      appendEpsilon resources pair (program.emptyFrom.pick entry exit) (program.emptyTo.pick entry exit)
    | .label set => labelEdge program resources pair entry exit set
  pure ⟨states, entry, exit⟩

def concatRest (program : Program) (build : Builder) (resources : Resources) :
    Nfa → List Expr → Option Nfa
  | prior, [] =>
    if program.concatTail.select 0 = 26 then pure prior else none
  | prior, child :: rest =>
    if program.concatTail.select 1 = 25 then do
      let next ← build resources prior.states child
      let states ← appendEpsilon resources next.states prior.accept next.start
      concatRest program build resources ⟨states, prior.start, next.accept⟩ rest
    else none

def concat (program : Program) (build : Builder) (resources : Resources) (arena : Arena) :
    List Expr → Option Nfa
  | [] =>
    if program.concatFirst.select 0 = 20 then atom program resources arena .epsilon else none
  | child :: rest =>
    if program.concatFirst.select 1 = 19 then do
      let first ← build resources arena child
      concatRest program build resources first rest
    else none

def altRest (program : Program) (build : Builder) (resources : Resources) :
    Nfa → List Expr → Option Nfa
  | shared, [] =>
    if program.altTail.select 0 = 35 then pure shared else none
  | shared, child :: rest =>
    if program.altTail.select 1 = 34 then do
      let copy ← build resources shared.states child
      let entered ← appendEpsilon resources copy.states shared.start copy.start
      let exited ← appendEpsilon resources entered copy.accept shared.accept
      altRest program build resources ⟨exited, shared.start, shared.accept⟩ rest
    else none

def alt (program : Program) (build : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) : Option Nfa := do
  let (entry, first) ← allocate resources arena
  let (exit, pair) ← allocate resources first
  altRest program build resources ⟨pair, entry, exit⟩ children

def required (program : Program) (build : Builder) (resources : Resources) (body : Expr) :
    Nat → Nfa → Option RustNfaBuilderBoundedRepeat.Fragment → Option RepeatOutput
  | 0, prior, last =>
    if program.requiredCopies.select 0 = 7 then pure ⟨prior, last⟩ else none
  | n+1, prior, _ =>
    if program.requiredCopies.select 1 = 6 then do
      let copy ← build resources prior.states body
      let linked ← appendEpsilon resources copy.states prior.accept copy.start
      required program build resources body n ⟨linked, prior.start, copy.accept⟩
        (some ⟨copy.start, copy.accept⟩)
    else none

def optionalOne (program : Program) (build : Builder) (resources : Resources) (body : Expr) (prior : Nfa) :
    Option Nfa := do
  let (afterCopy, reserved) ← allocate resources prior.states
  let copy ← build resources reserved body
  let skipped ← appendEpsilon resources copy.states prior.accept afterCopy
  let entered ← appendEpsilon resources skipped prior.accept (program.optionalEnter.pick copy afterCopy)
  let exited ← appendEpsilon resources entered copy.accept afterCopy
  pure ⟨exited, prior.start, afterCopy⟩

def optional (program : Program) (build : Builder) (resources : Resources) (body : Expr) :
    Nat → Nfa → Option Nfa
  | 0, prior =>
    if program.optionalCopies.select 0 = 16 then pure prior else none
  | n+1, prior =>
    if program.optionalCopies.select 1 = 15 then do
      let constructed ← optionalOne program build resources body prior
      optional program build resources body n constructed
    else none

def unbounded (program : Program) (build : Builder) (resources : Resources) (body : Expr)
    (prior : RepeatOutput) : Option Nfa := do
  let mandatory := prior.output
  let (loopEnd, fresh) ← allocate resources mandatory.states
  let states ← match program.lastRequired.boolean prior.lastRequired.isSome, prior.lastRequired with
    | 24, some last => do
      let exited ← appendEpsilon resources fresh mandatory.accept loopEnd
      appendEpsilon resources exited (program.repeatBackFrom.pick last.entry last.exit)
        (program.repeatBackTo.pick last.entry last.exit)
    | 23, none => do
      let copy ← build resources fresh body
      let skipped ← appendEpsilon resources copy.states mandatory.accept loopEnd
      let entered ← appendEpsilon resources skipped mandatory.accept copy.start
      let exited ← appendEpsilon resources entered copy.accept loopEnd
      appendEpsilon resources exited copy.accept copy.start
    | _, _ => none
  pure ⟨states, mandatory.start, loopEnd⟩

def repeatExpr (program : Program) (build : Builder) (resources : Resources) (arena : Arena)
    (body : Expr) (minimum : Nat) (maximum : Option Nat) : Option Nfa :=
  match program.maximumCase.boolean maximum.isSome, maximum with
  | 10, none => do
    let initial ← atom program resources arena .epsilon
    let mandatory ← required program build resources body minimum initial none
    unbounded program build resources body mandatory
  | 11, some upper =>
    if minimum ≤ upper then do
      let initial ← atom program resources arena .epsilon
      let mandatory ← required program build resources body minimum initial none
      optional program build resources body (upper - minimum) mandatory.output
    else none
  | _, _ => none

def exprTag : Expr → Nat
  | .empty _ => 0
  | .literal .. => 1
  | .charSet .. => 2
  | .concat .. => 3
  | .alt .. => 4
  | .repeat .. => 5
  | .anchorStart _ => 6
  | .anchorEnd _ => 7

def buildNode (program : Program) (build : Builder) (resources : Resources)
    (arena : Arena) (expr : Expr) : Option Nfa :=
  match program.dispatch.select (exprTag expr), expr with
  | 7, .empty _ | 7, .anchorStart _ | 7, .anchorEnd _ => atom program resources arena .epsilon
  | 6, .literal value _ => atom program resources arena (.label (literalLabel value))
  | 5, .charSet set _ => atom program resources arena (.label set)
  | 4, .concat children _ => concat program build resources arena children
  | 3, .alt children _ => alt program build resources arena children
  | 2, .repeat body minimum maximum _ => repeatExpr program build resources arena body minimum maximum
  | _, _ => none

/-- The proof-side guards delimit representable, reserved execution. The
accepted path runs the decoded builder schedule on the supplied live prefix. -/
def build (program : Program) : Nat → Builder
  | 0, _, _, _ => none
  | fuel+1, resources, arena, expr =>
    if (RustNfaCompile.plan resources.wordMax expr).admitted = true ∧
      (RustNfaCompile.plan resources.wordMax expr).depth ≤ fuel + 1 ∧
      checkArena resources arena = true ∧ RustNfaCompile.BuildEnvelope resources arena expr
    then buildNode program (build program fuel) resources arena expr
    else none

def buildFrom (program : Program) (resources : Resources) (arena : Arena) (expr : Expr) : Option Nfa :=
  build program (RustNfaCompile.plan resources.wordMax expr).depth resources arena expr

/-- Read the fields that the native from_expr moves out of its final fragment. -/
def fromExpr (program : Program) (resources : Resources) (expr : Expr) : Option Nfa := do
  let result ← buildFrom program resources [] expr
  pure ⟨result.states, program.entryField.pick result.start result.accept,
    program.exitField.pick result.start result.accept⟩

private theorem labelEdge_exact (resources : Resources) (arena : Arena)
    (source target : Nat) (label : CheckedSet) :
    labelEdge canonical resources arena source target label =
      appendTransition resources arena source target label := by
  cases empty : label.val.isEmpty
  · simp only [labelEdge, empty]
    rfl
  · simp only [labelEdge, empty]
    change (do
      let _ ← readState arena source
      if target < arena.length ∧ labelAdmitted label = true then pure arena else none) = _
    simp [appendTransition, empty]

private theorem atom_exact (resources : Resources) (arena : Arena) (kind : Kind) :
    atom canonical resources arena kind = RustNfaBuilderAtoms.build resources arena kind := by
  cases kind <;> simp only [atom, RustNfaBuilderAtoms.build, labelEdge_exact]
  rfl

private theorem concatRest_exact (recurse : Builder) (resources : Resources)
    (prior : Nfa) (children : List Expr) :
    concatRest canonical recurse resources prior children =
      RustNfaBuilderLists.concatTail recurse resources prior children := by
  induction children generalizing prior with
  | nil => rfl
  | cons child rest ih =>
    rw [concatRest, RustNfaBuilderLists.concatTail]
    simp only [show canonical.concatTail.select 1 = 25 by rfl, ↓reduceIte, ih]

private theorem concat_exact (recurse : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) :
    concat canonical recurse resources arena children =
      RustNfaBuilderLists.concatChildren recurse resources arena children := by
  cases children with
  | nil => exact atom_exact resources arena .epsilon
  | cons child rest =>
    simp only [concat, RustNfaBuilderLists.concatChildren,
      show canonical.concatFirst.select 1 = 19 by rfl, ↓reduceIte, concatRest_exact]

private theorem altRest_exact (recurse : Builder) (resources : Resources)
    (prior : Nfa) (children : List Expr) :
    altRest canonical recurse resources prior children =
      RustNfaBuilderLists.altTail recurse resources prior children := by
  induction children generalizing prior with
  | nil => rfl
  | cons child rest ih =>
    rw [altRest, RustNfaBuilderLists.altTail]
    simp only [show canonical.altTail.select 1 = 34 by rfl, ↓reduceIte, ih]

private theorem alt_exact (recurse : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) :
    alt canonical recurse resources arena children =
      RustNfaBuilderLists.altChildren recurse resources arena children := by
  simp only [alt, RustNfaBuilderLists.altChildren, altRest_exact]

private theorem required_exact (recurse : Builder) (resources : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment) :
    required canonical recurse resources body n prior last =
      RustNfaBuilderBoundedRepeat.requiredTracked recurse resources body n prior last := by
  induction n generalizing prior last with
  | zero => rfl
  | succ n ih =>
    rw [required, RustNfaBuilderBoundedRepeat.requiredTracked]
    simp only [show canonical.requiredCopies.select 1 = 6 by rfl, ↓reduceIte, ih]

private theorem optional_exact (recurse : Builder) (resources : Resources) (body : Expr)
    (n : Nat) (prior : Nfa) :
    optional canonical recurse resources body n prior =
      RustNfaBuilderBoundedRepeat.optionalLoop recurse resources body n prior := by
  induction n generalizing prior with
  | zero => rfl
  | succ n ih =>
    rw [optional, RustNfaBuilderBoundedRepeat.optionalLoop]
    simp only [show canonical.optionalCopies.select 1 = 15 by rfl, ↓reduceIte, ih]
    rfl

private theorem unbounded_exact (recurse : Builder) (resources : Resources) (body : Expr)
    (prior : RepeatOutput) :
    unbounded canonical recurse resources body prior =
      RustNfaBuilderUnboundedRepeat.finish recurse resources body prior := by
  obtain ⟨mandatory, last⟩ := prior
  cases last <;> rfl

private theorem repeat_exact (recurse : Builder) (resources : Resources) (arena : Arena)
    (body : Expr) (minimum : Nat) (maximum : Option Nat) :
    repeatExpr canonical recurse resources arena body minimum maximum =
      match maximum with
      | none => RustNfaBuilderUnboundedRepeat.unboundedRepeat recurse resources arena body minimum
      | some upper => (RustNfaBuilderBoundedRepeat.boundedRepeat recurse resources arena body minimum upper).map
          RepeatOutput.output := by
  cases maximum with
  | none =>
    change (do
      let initial ← atom canonical resources arena .epsilon
      let mandatory ← required canonical recurse resources body minimum initial none
      unbounded canonical recurse resources body mandatory) = _
    simp only [RustNfaBuilderUnboundedRepeat.unboundedRepeat, atom_exact, required_exact, unbounded_exact]
  | some upper =>
    change (if minimum ≤ upper then do
      let initial ← atom canonical resources arena .epsilon
      let mandatory ← required canonical recurse resources body minimum initial none
      optional canonical recurse resources body (upper - minimum) mandatory.output else none) = _
    simp only [RustNfaBuilderBoundedRepeat.boundedRepeat, atom_exact, required_exact, optional_exact]
    by_cases sorted : minimum ≤ upper
    · have bindSome (value : Option Nfa) : value.bind some = value := by cases value <;> rfl
      simp only [sorted, ↓reduceIte, Bind.bind, Option.map_bind, Function.comp_apply,
        Pure.pure, Option.map_some, bindSome]
    · simp [sorted]

/-- The entire decoded construction preserves the existing exact graph,
including node IDs, edge order and the supplied prefix. -/
theorem build_exact (fuel : Nat) :
    build canonical fuel = RustNfaCompile.build fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext resources arena expr
    simp only [build, RustNfaCompile.build, ih]
    split
    · cases expr with
      | empty | anchorStart | anchorEnd => exact atom_exact resources arena .epsilon
      | literal value _ => exact atom_exact resources arena (.label (literalLabel value))
      | charSet set _ => exact atom_exact resources arena (.label set)
      | concat children _ => exact concat_exact _ resources arena children
      | alt children _ => exact alt_exact _ resources arena children
      | «repeat» body minimum maximum _ =>
        have equal := repeat_exact (RustNfaCompile.build fuel) resources arena body minimum maximum
        cases maximum <;> exact equal
    · rfl

theorem build_from_exact {mir : String} {program : Program} (checked : decode mir = some program)
    (resources : Resources) (arena : Arena) (expr : Expr) :
    buildFrom program resources arena expr = RustNfaCompile.buildFrom resources arena expr := by
  simp only [decoded_canonical checked, buildFrom, RustNfaCompile.buildFrom, build_exact]

/-- Existing arena rows survive ordered construction on the same live vector.
New endpoints and edge targets are validated by the builder invariant. -/
theorem build_from_contract {mir : String} {program : Program} (checked : decode mir = some program)
    (resources : Resources) (arena : Arena) (expr : Expr)
    (admitted : RustNfaCompile.SourceAdmissible resources.wordMax expr)
    (wellFormed : ArenaWF resources arena)
    (envelope : RustNfaCompile.BuildEnvelope resources arena expr) :
    ∃ output, buildFrom program resources arena expr = some output ∧
      RustNfaBuilderLists.ChildResult resources arena output
        (RustNfaCompile.stateCost resources.wordMax expr) (RustNfaCompile.edgeCost resources.wordMax expr) ∧
      RustNfaBuilderLists.Isolated output.states arena.length ∧
      RustNfaBuilderLists.meaning arena.length output = expr.denote := by
  rw [build_from_exact checked]
  exact RustNfaCompile.arbitrary_prefix resources arena expr admitted wellFormed envelope

theorem from_expr_exact {mir : String} {program : Program} (checked : decode mir = some program)
    (resources : Resources) (expr : Expr) :
    fromExpr program resources expr = RustNfaCompile.fromExpr resources expr := by
  rw [fromExpr, build_from_exact checked, RustNfaCompile.fromExpr, decoded_canonical checked]
  cases RustNfaCompile.buildFrom resources [] expr with
  | none => rfl
  | some nfa => cases nfa; rfl

/-- On admitted inputs, the checked graph has the plan counts and realizes
the AST language. Start and final are in range by the returned invariant. -/
theorem from_expr_contract {mir : String} {program : Program} (checked : decode mir = some program)
    (resources : Resources) (expr : Expr)
    (admitted : RustNfaCompile.SourceAdmissible resources.wordMax expr)
    (envelope : RustNfaCompile.BuildEnvelope resources [] expr) :
    ∃ output, fromExpr program resources expr = some output ∧ ∃ wf : NfaWF resources output,
      output.states.length = RustNfaCompile.stateCost resources.wordMax expr ∧
      edgeCount output.states = RustNfaCompile.edgeCost resources.wordMax expr ∧
      ∀ word, (interpret output wf).Accepts word ↔ word ∈ expr.denote := by
  rw [from_expr_exact checked]
  exact RustNfaCompile.from_expr_contract resources expr admitted envelope

/-- Building the right operand leaves the left result available in the returned
pair. Ownership of the two live native arenas uses the allocation contract. -/
def compilePair (program : Program) (resources : Resources) (left right : Expr) : Option (Nfa × Nfa) := do
  let a ← fromExpr program resources left
  let b ← fromExpr program resources right
  pure (a, b)

theorem compile_pair_exact {mir : String} {program : Program} (checked : decode mir = some program)
    (resources : Resources) (left right : Expr) :
    compilePair program resources left right = (do
      let a ← RustNfaCompile.fromExpr resources left
      let b ← RustNfaCompile.fromExpr resources right
      pure (a, b)) := by
  simp only [compilePair, from_expr_exact checked]

end RegexRel.SourceMatch.Trust.Compiler
