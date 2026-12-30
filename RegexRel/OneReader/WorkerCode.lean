import RegexRel.OneReader.LinkedBodies

/-! The pinned `nfa_match_input` body includes the timing and state limits,
the iterator and set operations, and the four result paths. -/
namespace RegexRel.OneReader.TimedWorker

open LinkedBodies (Capture)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

abbrev nowName := "Instant::now"
abbrev fromMillisName := "Duration::from_millis"
abbrev startName := "Nfa::start_subset"
abbrev newName := "HashSet::<Vec<usize>>::new"
abbrev cloneName := "<Vec<usize> as Clone>::clone"
abbrev insertName := "HashSet::<Vec<usize>>::insert"
abbrev charsName := "core::str::<impl str>::chars"
abbrev intoIterName := "<Chars<'_> as IntoIterator>::into_iter"
abbrev nextName := "<Chars<'_> as Iterator>::next"
abbrev elapsedName := "Instant::elapsed"
abbrev geName := "<Duration as PartialOrd>::ge"
abbrev lenName := "HashSet::<Vec<usize>>::len"
abbrev millisName := "Duration::as_millis"
abbrev derefName := "<Vec<usize> as Deref>::deref"
abbrev stepName := "Nfa::step"
abbrev containsName := "HashSet::<Vec<usize>>::contains::<Vec<usize>>"
abbrev acceptName := "Nfa::is_accepting"
abbrev toOwnedName := "<str as ToOwned>::to_owned"
abbrev inLanguageName := "report::relation::IN_LANGUAGE"

def capture : Capture := ⟨6609, 6722,
  "fn nfa_match_input(_1: &Nfa, _2: &str, _3: &Config) -> BackendResult {",
  [([],
    "_4 = Instant::now() -> [return: bb1, unwind unreachable];"),
   (["_6 = copy ((*_3).2: u64);"],
    "_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"),
   ([],
    "_7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];"),
   ([],
    "_8 = HashSet::<Vec<usize>>::new() -> [return: bb4, unwind unreachable];"),
   (["_10 = &mut _8;", "_12 = &_7;"],
    "_11 = <Vec<usize> as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];"),
   ([],
    "_9 = HashSet::<Vec<usize>>::insert(move _10, move _11) -> [return: bb6, unwind unreachable];"),
   (["_13 = const 0_usize;"],
    "_15 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];"),
   ([],
    "_14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb8, unwind unreachable];"),
   (["_16 = move _14;"],
    "goto -> bb9;"),
   (["_18 = &mut _16;"],
    "_17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb10, unwind unreachable];"),
   (["_19 = discriminant(_17);"],
    "switchInt(move _19) -> [0: bb13, 1: bb12, otherwise: bb11];"),
   ([],
    "unreachable;"),
   (["_20 = copy ((_17 as Some).0: char);", "_24 = &_4;"],
    "_23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];"),
   (["_65 = &_4;"],
    "_64 = Instant::elapsed(move _65) -> [return: bb35, unwind unreachable];"),
   (["_22 = &_23;", "_25 = &_5;"],
    "_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];"),
   ([],
    "switchInt(move _21) -> [0: bb20, otherwise: bb16];"),
   (["_26 = BackendStatus::Timeout;", "_27 = std::option::Option::<std::string::String>::None;", "_28 = std::option::Option::<std::string::String>::None;", "_30 = &_8;"],
    "_29 = HashSet::<Vec<usize>>::len(move _30) -> [return: bb17, unwind unreachable];"),
   (["_31 = copy _13;", "_35 = &_4;"],
    "_34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];"),
   (["_33 = &_34;"],
    "_32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];"),
   (["_0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };"],
    "goto -> bb47;"),
   (["_36 = AddWithOverflow(copy _13, const 1_usize);"],
    "assert(!move (_36.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, const 1_usize) -> [success: bb21, unwind unreachable];"),
   (["_13 = move (_36.0: usize);", "_39 = &_7;"],
    "_38 = <Vec<usize> as Deref>::deref(copy _39) -> [return: bb22, unwind unreachable];"),
   ([],
    "_37 = Nfa::step(copy _1, copy _38, copy _20) -> [return: bb23, unwind unreachable];"),
   (["_41 = &_8;", "_42 = &_37;"],
    "_40 = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _41, copy _42) -> [return: bb24, unwind unreachable];"),
   ([],
    "switchInt(move _40) -> [0: bb25, otherwise: bb33];"),
   (["_45 = &_8;"],
    "_44 = HashSet::<Vec<usize>>::len(move _45) -> [return: bb26, unwind unreachable];"),
   (["_46 = copy ((*_3).1: usize);", "_43 = Ge(move _44, move _46);"],
    "switchInt(move _43) -> [0: bb31, otherwise: bb27];"),
   (["_47 = BackendStatus::StateLimit;", "_48 = std::option::Option::<std::string::String>::None;", "_49 = std::option::Option::<std::string::String>::None;", "_51 = &_8;"],
    "_50 = HashSet::<Vec<usize>>::len(move _51) -> [return: bb28, unwind unreachable];"),
   (["_52 = copy _13;", "_56 = &_4;"],
    "_55 = Instant::elapsed(move _56) -> [return: bb29, unwind unreachable];"),
   (["_54 = &_55;"],
    "_53 = Duration::as_millis(move _54) -> [return: bb30, unwind unreachable];"),
   (["_0 = BackendResult { status: move _47, witness: move _48, relation: move _49, visited_states: move _50, generated_transitions: move _52, analysis_ms: move _53, witness_extraction_ms: const 0_u128 };"],
    "drop(_37) -> [return: bb47, unwind unreachable];"),
   (["_58 = &mut _8;", "_60 = &_37;"],
    "_59 = <Vec<usize> as Clone>::clone(move _60) -> [return: bb32, unwind unreachable];"),
   ([],
    "_57 = HashSet::<Vec<usize>>::insert(move _58, move _59) -> [return: bb33, unwind unreachable];"),
   (["_61 = move _37;"],
    "drop(_7) -> [return: bb34, unwind unreachable];"),
   (["_7 = move _61;"],
    "goto -> bb9;"),
   (["_63 = &_64;"],
    "_62 = Duration::as_millis(move _63) -> [return: bb36, unwind unreachable];"),
   (["_68 = &_7;"],
    "_67 = <Vec<usize> as Deref>::deref(copy _68) -> [return: bb37, unwind unreachable];"),
   ([],
    "_66 = Nfa::is_accepting(copy _1, copy _67) -> [return: bb38, unwind unreachable];"),
   ([],
    "switchInt(move _66) -> [0: bb43, otherwise: bb39];"),
   (["_69 = BackendStatus::Found;"],
    "_71 = <str as ToOwned>::to_owned(copy _2) -> [return: bb40, unwind unreachable];"),
   (["_70 = std::option::Option::<std::string::String>::Some(move _71);", "_74 = const report::relation::IN_LANGUAGE;"],
    "_73 = <str as ToOwned>::to_owned(move _74) -> [return: bb41, unwind unreachable];"),
   (["_72 = std::option::Option::<std::string::String>::Some(move _73);", "_76 = &_8;"],
    "_75 = HashSet::<Vec<usize>>::len(move _76) -> [return: bb42, unwind unreachable];"),
   (["_77 = copy _13;", "_0 = BackendResult { status: move _69, witness: move _70, relation: move _72, visited_states: move _75, generated_transitions: move _77, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };"],
    "goto -> bb45;"),
   (["_78 = BackendStatus::Exhausted;", "_79 = std::option::Option::<std::string::String>::None;", "_80 = std::option::Option::<std::string::String>::None;", "_82 = &_8;"],
    "_81 = HashSet::<Vec<usize>>::len(move _82) -> [return: bb44, unwind unreachable];"),
   (["_83 = copy _13;", "_0 = BackendResult { status: move _78, witness: move _79, relation: move _80, visited_states: move _81, generated_transitions: move _83, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };"],
    "goto -> bb45;"),
   ([],
    "drop(_8) -> [return: bb46, unwind unreachable];"),
   ([],
    "drop(_7) -> [return: bb49, unwind unreachable];"),
   ([],
    "drop(_8) -> [return: bb48, unwind unreachable];"),
   ([],
    "drop(_7) -> [return: bb49, unwind unreachable];"),
   ([],
    "return;")]⟩

def layout : Array String := #[
  "    debug nfa => _1;",
  "    debug input => _2;",
  "    debug config => _3;",
  "    let mut _0: analysis::BackendResult;",
  "    let _4: std::time::Instant;",
  "    let mut _6: u64;",
  "    let _9: bool;",
  "    let mut _10: &mut std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _11: std::vec::Vec<usize>;",
  "    let mut _12: &std::vec::Vec<usize>;",
  "    let mut _14: std::str::Chars<'_>;",
  "    let mut _15: std::str::Chars<'_>;",
  "    let mut _17: std::option::Option<char>;",
  "    let mut _18: &mut std::str::Chars<'_>;",
  "    let mut _19: isize;",
  "    let mut _21: bool;",
  "    let mut _22: &std::time::Duration;",
  "    let _23: std::time::Duration;",
  "    let mut _24: &std::time::Instant;",
  "    let mut _25: &std::time::Duration;",
  "    let mut _26: analysis::BackendStatus;",
  "    let mut _27: std::option::Option<std::string::String>;",
  "    let mut _28: std::option::Option<std::string::String>;",
  "    let mut _29: usize;",
  "    let mut _30: &std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _31: usize;",
  "    let mut _32: u128;",
  "    let mut _33: &std::time::Duration;",
  "    let _34: std::time::Duration;",
  "    let mut _35: &std::time::Instant;",
  "    let mut _36: (usize, bool);",
  "    let _38: &[usize];",
  "    let _39: &std::vec::Vec<usize>;",
  "    let mut _40: bool;",
  "    let mut _41: &std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let _42: &std::vec::Vec<usize>;",
  "    let mut _43: bool;",
  "    let mut _44: usize;",
  "    let mut _45: &std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _46: usize;",
  "    let mut _47: analysis::BackendStatus;",
  "    let mut _48: std::option::Option<std::string::String>;",
  "    let mut _49: std::option::Option<std::string::String>;",
  "    let mut _50: usize;",
  "    let mut _51: &std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _52: usize;",
  "    let mut _53: u128;",
  "    let mut _54: &std::time::Duration;",
  "    let _55: std::time::Duration;",
  "    let mut _56: &std::time::Instant;",
  "    let _57: bool;",
  "    let mut _58: &mut std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _59: std::vec::Vec<usize>;",
  "    let mut _60: &std::vec::Vec<usize>;",
  "    let mut _61: std::vec::Vec<usize>;",
  "    let mut _63: &std::time::Duration;",
  "    let _64: std::time::Duration;",
  "    let mut _65: &std::time::Instant;",
  "    let mut _66: bool;",
  "    let _67: &[usize];",
  "    let _68: &std::vec::Vec<usize>;",
  "    let mut _69: analysis::BackendStatus;",
  "    let mut _70: std::option::Option<std::string::String>;",
  "    let mut _71: std::string::String;",
  "    let mut _72: std::option::Option<std::string::String>;",
  "    let mut _73: std::string::String;",
  "    let mut _74: &str;",
  "    let mut _75: usize;",
  "    let mut _76: &std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _77: usize;",
  "    let mut _78: analysis::BackendStatus;",
  "    let mut _79: std::option::Option<std::string::String>;",
  "    let mut _80: std::option::Option<std::string::String>;",
  "    let mut _81: usize;",
  "    let mut _82: &std::collections::HashSet<std::vec::Vec<usize>>;",
  "    let mut _83: usize;",
  "    scope 1 {",
  "        debug started => _4;",
  "        let _5: std::time::Duration;",
  "        scope 2 {",
  "            debug deadline => _5;",
  "            let mut _7: std::vec::Vec<usize>;",
  "            scope 3 {",
  "                debug subset => _7;",
  "                let mut _8: std::collections::HashSet<std::vec::Vec<usize>>;",
  "                scope 4 {",
  "                    debug seen => _8;",
  "                    let mut _13: usize;",
  "                    scope 5 {",
  "                        debug generated => _13;",
  "                        let mut _16: std::str::Chars<'_>;",
  "                        let _62: u128;",
  "                        scope 6 {",
  "                            debug iter => _16;",
  "                            let _20: char;",
  "                            scope 7 {",
  "                                debug ch => _20;",
  "                                let _37: std::vec::Vec<usize>;",
  "                                scope 8 {",
  "                                    debug next => _37;",
  "                                }",
  "                            }",
  "                        }",
  "                        scope 9 {",
  "                            debug analysis_ms => _62;",
  "                        }",
  "                    }",
  "                }",
  "            }",
  "        }",
  "    }",
  ""]

def localType : Nat → Option String
  | 13 => some "usize"
  | _ => none

def loc (n : Nat) (path : List Step := []) : Loc := ⟨n, path⟩
def arg (n : Nat) (path : List Step := []) : Arg := .at (loc n path)
def call (dst : Nat) (callee : String) (xs : List Arg) (next : Nat) : End :=
  .call (loc dst) callee xs next
def copy (dst src : Nat) (path : List Step := []) : Loc × Rhs :=
  (loc dst, .use (arg src path))
def borrow (dst src : Nat) : Loc × Rhs := (loc dst, .ref (loc src))
def read (dst : Nat) (value : Arg) : Loc × Rhs := (loc dst, .use value)
def make (dst : Nat) (tag : String) (xs : List Arg := []) : Loc × Rhs :=
  (loc dst, .make tag xs)
def result (status witness relation visited generated elapsed : Nat) : Loc × Rhs :=
  make 0 "BackendResult" [arg status, arg witness, arg relation, arg visited, arg generated,
    arg elapsed, .nat 0]

def code : List Code :=
  [⟨[], call 4 nowName [] 1⟩,
   ⟨[copy 6 3 [.deref, .field 2]], call 5 fromMillisName [arg 6] 2⟩,
   ⟨[], call 7 startName [arg 1] 3⟩,
   ⟨[], call 8 newName [] 4⟩,
   ⟨[borrow 10 8, borrow 12 7], call 11 cloneName [arg 12] 5⟩,
   ⟨[], call 9 insertName [arg 10, arg 11] 6⟩,
   ⟨[read 13 (.nat 0)], call 15 charsName [arg 2] 7⟩,
   ⟨[], call 14 intoIterName [arg 15] 8⟩,
   ⟨[copy 16 14], .goto 9⟩,
   ⟨[borrow 18 16], call 17 nextName [arg 18] 10⟩,
   ⟨[(loc 19, .disc (loc 17))], .switch (arg 19) [(0, 13), (1, 12)] (some 11)⟩,
   ⟨[], .stop⟩,
   ⟨[copy 20 17 [.variant "Some", .field 0], borrow 24 4], call 23 elapsedName [arg 24] 14⟩,
   ⟨[borrow 65 4], call 64 elapsedName [arg 65] 35⟩,
   ⟨[borrow 22 23, borrow 25 5], call 21 geName [arg 22, arg 25] 15⟩,
   ⟨[], .switch (arg 21) [(0, 20)] (some 16)⟩,
   ⟨[make 26 "Timeout", make 27 "None", make 28 "None", borrow 30 8],
     call 29 lenName [arg 30] 17⟩,
   ⟨[copy 31 13, borrow 35 4], call 34 elapsedName [arg 35] 18⟩,
   ⟨[borrow 33 34], call 32 millisName [arg 33] 19⟩,
   ⟨[result 26 27 28 29 31 32], .goto 47⟩,
   ⟨[(loc 36, .wordOp "AddWithOverflow" 64 (arg 13) (.nat 1))],
     .check false (arg 36 [.field 1]) 21⟩,
   ⟨[copy 13 36 [.field 0], borrow 39 7], call 38 derefName [arg 39] 22⟩,
   ⟨[], call 37 stepName [arg 1, arg 38, arg 20] 23⟩,
   ⟨[borrow 41 8, borrow 42 37], call 40 containsName [arg 41, arg 42] 24⟩,
   ⟨[], .switch (arg 40) [(0, 25)] (some 33)⟩,
   ⟨[borrow 45 8], call 44 lenName [arg 45] 26⟩,
   ⟨[copy 46 3 [.deref, .field 1], (loc 43, .op "Ge" [arg 44, arg 46])],
     .switch (arg 43) [(0, 31)] (some 27)⟩,
   ⟨[make 47 "StateLimit", make 48 "None", make 49 "None", borrow 51 8],
     call 50 lenName [arg 51] 28⟩,
   ⟨[copy 52 13, borrow 56 4], call 55 elapsedName [arg 56] 29⟩,
   ⟨[borrow 54 55], call 53 millisName [arg 54] 30⟩,
   ⟨[result 47 48 49 50 52 53], .drop (loc 37) 47⟩,
   ⟨[borrow 58 8, borrow 60 37], call 59 cloneName [arg 60] 32⟩,
   ⟨[], call 57 insertName [arg 58, arg 59] 33⟩,
   ⟨[copy 61 37], .drop (loc 7) 34⟩,
   ⟨[copy 7 61], .goto 9⟩,
   ⟨[borrow 63 64], call 62 millisName [arg 63] 36⟩,
   ⟨[borrow 68 7], call 67 derefName [arg 68] 37⟩,
   ⟨[], call 66 acceptName [arg 1, arg 67] 38⟩,
   ⟨[], .switch (arg 66) [(0, 43)] (some 39)⟩,
   ⟨[make 69 "Found"], call 71 toOwnedName [arg 2] 40⟩,
   ⟨[make 70 "Some" [arg 71], read 74 (.named inLanguageName)], call 73 toOwnedName [arg 74] 41⟩,
   ⟨[make 72 "Some" [arg 73], borrow 76 8], call 75 lenName [arg 76] 42⟩,
   ⟨[copy 77 13, result 69 70 72 75 77 62], .goto 45⟩,
   ⟨[make 78 "Exhausted", make 79 "None", make 80 "None", borrow 82 8],
     call 81 lenName [arg 82] 44⟩,
   ⟨[copy 83 13, result 78 79 80 81 83 62], .goto 45⟩,
   ⟨[], .drop (loc 8) 46⟩,
   ⟨[], .drop (loc 7) 49⟩,
   ⟨[], .drop (loc 8) 48⟩,
   ⟨[], .drop (loc 7) 49⟩,
   ⟨[], .ret⟩]

#guard decide (compileTyped localType capture.text = some code)

def check (image : Array String) : Bool :=
  capture.check image &&
    image.extract capture.first (capture.entry - 1) == layout &&
    decide (compileTyped localType capture.text = some code)

theorem check_compile {image : Array String} (ok : check image = true) :
    compileTyped localType capture.text = some code := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

end RegexRel.OneReader.TimedWorker
