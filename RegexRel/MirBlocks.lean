module

public import RegexRel.SliceGrammar

@[expose] public section
namespace RegexRel.MirBlocks

open SliceGrammar

abbrev Flags := Bool × Bool × Bool × Bool × Bool × Bool
def original : Flags := (true,true,true,true,true,true)

/-- Whole rustc listing of nfa_match_input, including locals, scopes, operands,
assertion, drop glue and trailing newline. Five branch choices and the addend
vary. All other tokens are fixed by the recognition rule. -/
def grammar : Codec Flags :=
  pair (frame "fn nfa_match_input(_1: &Nfa, _2: &str, _3: &Config) -> BackendResult {\n    debug nfa => _1;\n    debug input => _2;\n    debug config => _3;\n    let mut _0: analysis::BackendResult;\n    let _4: std::time::Instant;\n    let mut _6: u64;\n    let _9: bool;\n    let mut _10: &mut std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _11: std::vec::Vec<usize>;\n    let mut _12: &std::vec::Vec<usize>;\n    let mut _14: std::str::Chars<'_>;\n    let mut _15: std::str::Chars<'_>;\n    let mut _17: std::option::Option<char>;\n    let mut _18: &mut std::str::Chars<'_>;\n    let mut _19: isize;\n    let mut _21: bool;\n    let mut _22: &std::time::Duration;\n    let _23: std::time::Duration;\n    let mut _24: &std::time::Instant;\n    let mut _25: &std::time::Duration;\n    let mut _26: analysis::BackendStatus;\n    let mut _27: std::option::Option<std::string::String>;\n    let mut _28: std::option::Option<std::string::String>;\n    let mut _29: usize;\n    let mut _30: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _31: usize;\n    let mut _32: u128;\n    let mut _33: &std::time::Duration;\n    let _34: std::time::Duration;\n    let mut _35: &std::time::Instant;\n    let mut _36: (usize, bool);\n    let _38: &[usize];\n    let _39: &std::vec::Vec<usize>;\n    let mut _40: bool;\n    let mut _41: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let _42: &std::vec::Vec<usize>;\n    let mut _43: bool;\n    let mut _44: usize;\n    let mut _45: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _46: usize;\n    let mut _47: analysis::BackendStatus;\n    let mut _48: std::option::Option<std::string::String>;\n    let mut _49: std::option::Option<std::string::String>;\n    let mut _50: usize;\n    let mut _51: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _52: usize;\n    let mut _53: u128;\n    let mut _54: &std::time::Duration;\n    let _55: std::time::Duration;\n    let mut _56: &std::time::Instant;\n    let _57: bool;\n    let mut _58: &mut std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _59: std::vec::Vec<usize>;\n    let mut _60: &std::vec::Vec<usize>;\n    let mut _61: std::vec::Vec<usize>;\n    let mut _63: &std::time::Duration;\n    let _64: std::time::Duration;\n    let mut _65: &std::time::Instant;\n    let mut _66: bool;\n    let _67: &[usize];\n    let _68: &std::vec::Vec<usize>;\n    let mut _69: analysis::BackendStatus;\n    let mut _70: std::option::Option<std::string::String>;\n    let mut _71: std::string::String;\n    let mut _72: std::option::Option<std::string::String>;\n    let mut _73: std::string::String;\n    let mut _74: &str;\n    let mut _75: usize;\n    let mut _76: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _77: usize;\n    let mut _78: analysis::BackendStatus;\n    let mut _79: std::option::Option<std::string::String>;\n    let mut _80: std::option::Option<std::string::String>;\n    let mut _81: usize;\n    let mut _82: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _83: usize;\n    scope 1 {\n        debug started => _4;\n        let _5: std::time::Duration;\n        scope 2 {\n            debug deadline => _5;\n            let mut _7: std::vec::Vec<usize>;\n            scope 3 {\n                debug subset => _7;\n                let mut _8: std::collections::HashSet<std::vec::Vec<usize>>;\n                scope 4 {\n                    debug seen => _8;\n                    let mut _13: usize;\n                    scope 5 {\n                        debug generated => _13;\n                        let mut _16: std::str::Chars<'_>;\n                        let _62: u128;\n                        scope 6 {\n                            debug iter => _16;\n                            let _20: char;\n                            scope 7 {\n                                debug ch => _20;\n                                let _37: std::vec::Vec<usize>;\n                                scope 8 {\n                                    debug next => _37;\n                                }\n                            }\n                        }\n                        scope 9 {\n                            debug analysis_ms => _62;\n                        }\n                    }\n                }\n            }\n        }\n    }\n\n    bb0: {\n        _4 = Instant::now() -> [return: bb1, unwind unreachable];\n    }\n\n    bb1: {\n        _6 = copy ((*_3).2: u64);\n        _5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];\n    }\n\n    bb2: {\n        _7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _8 = HashSet::<Vec<usize>>::new() -> [return: bb4, unwind unreachable];\n    }\n\n    bb4: {\n        _10 = &mut _8;\n        _12 = &_7;\n        _11 = <Vec<usize> as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];\n    }\n\n    bb5: {\n        _9 = HashSet::<Vec<usize>>::insert(move _10, move _11) -> [return: bb6, unwind unreachable];\n    }\n\n    bb6: {\n        _13 = const 0_usize;\n        _15 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];\n    }\n\n    bb7: {\n        _14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb8, unwind unreachable];\n    }\n\n    bb8: {\n        _16 = move _14;\n        goto -> bb9;\n    }\n\n    bb9: {\n        _18 = &mut _16;\n        _17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb10, unwind unreachable];\n    }\n\n    bb10: {\n        _19 = discriminant(_17);\n        switchInt(move _19) -> [0: bb1"
    (branch '3' '2' ", 1: bb12" ", 1: bb13") "")
  (pair (frame ", otherwise: bb11];\n    }\n\n    bb11: {\n        unreachable;\n    }\n\n    bb12: {\n        _20 = copy ((_17 as Some).0: char);\n        _24 = &_4;\n        _23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];\n    }\n\n    bb13: {\n        _65 = &_4;\n        _64 = Instant::elapsed(move _65) -> [return: bb35, unwind unreachable];\n    }\n\n    bb14: {\n        _22 = &_23;\n        _25 = &_5;\n        _21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];\n    }\n\n    bb15: {\n        switchInt(move _21) -> [0: bb"
    (branch '2' '1' "0, otherwise: bb16" "6, otherwise: bb20") "")
  (pair (frame "];\n    }\n\n    bb16: {\n        _26 = BackendStatus::Timeout;\n        _27 = std::option::Option::<std::string::String>::None;\n        _28 = std::option::Option::<std::string::String>::None;\n        _30 = &_8;\n        _29 = HashSet::<Vec<usize>>::len(move _30) -> [return: bb17, unwind unreachable];\n    }\n\n    bb17: {\n        _31 = copy _13;\n        _35 = &_4;\n        _34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];\n    }\n\n    bb18: {\n        _33 = &_34;\n        _32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];\n    }\n\n    bb19: {\n        _0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };\n        goto -> bb47;\n    }\n\n    bb20: {\n        _36 = AddWithOverflow(copy _13, const "
    (branch '1' '0' "_usize)" "_usize)") "")
  (pair (frame ";\n        assert(!move (_36.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, const 1_usize) -> [success: bb21, unwind unreachable];\n    }\n\n    bb21: {\n        _13 = move (_36.0: usize);\n        _39 = &_7;\n        _38 = <Vec<usize> as Deref>::deref(copy _39) -> [return: bb22, unwind unreachable];\n    }\n\n    bb22: {\n        _37 = Nfa::step(copy _1, copy _38, copy _20) -> [return: bb23, unwind unreachable];\n    }\n\n    bb23: {\n        _41 = &_8;\n        _42 = &_37;\n        _40 = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _41, copy _42) -> [return: bb24, unwind unreachable];\n    }\n\n    bb24: {\n        switchInt(move _40) -> [0: bb"
    (branch '2' '3' "5, otherwise: bb33" "3, otherwise: bb25") "")
  (pair (frame "];\n    }\n\n    bb25: {\n        _45 = &_8;\n        _44 = HashSet::<Vec<usize>>::len(move _45) -> [return: bb26, unwind unreachable];\n    }\n\n    bb26: {\n        _46 = copy ((*_3).1: usize);\n        _43 = Ge(move _44, move _46);\n        switchInt(move _43) -> [0: bb"
    (branch '3' '2' "1, otherwise: bb27" "7, otherwise: bb31") "")
  (frame "];\n    }\n\n    bb27: {\n        _47 = BackendStatus::StateLimit;\n        _48 = std::option::Option::<std::string::String>::None;\n        _49 = std::option::Option::<std::string::String>::None;\n        _51 = &_8;\n        _50 = HashSet::<Vec<usize>>::len(move _51) -> [return: bb28, unwind unreachable];\n    }\n\n    bb28: {\n        _52 = copy _13;\n        _56 = &_4;\n        _55 = Instant::elapsed(move _56) -> [return: bb29, unwind unreachable];\n    }\n\n    bb29: {\n        _54 = &_55;\n        _53 = Duration::as_millis(move _54) -> [return: bb30, unwind unreachable];\n    }\n\n    bb30: {\n        _0 = BackendResult { status: move _47, witness: move _48, relation: move _49, visited_states: move _50, generated_transitions: move _52, analysis_ms: move _53, witness_extraction_ms: const 0_u128 };\n        drop(_37) -> [return: bb47, unwind unreachable];\n    }\n\n    bb31: {\n        _58 = &mut _8;\n        _60 = &_37;\n        _59 = <Vec<usize> as Clone>::clone(move _60) -> [return: bb32, unwind unreachable];\n    }\n\n    bb32: {\n        _57 = HashSet::<Vec<usize>>::insert(move _58, move _59) -> [return: bb33, unwind unreachable];\n    }\n\n    bb33: {\n        _61 = move _37;\n        drop(_7) -> [return: bb34, unwind unreachable];\n    }\n\n    bb34: {\n        _7 = move _61;\n        goto -> bb9;\n    }\n\n    bb35: {\n        _63 = &_64;\n        _62 = Duration::as_millis(move _63) -> [return: bb36, unwind unreachable];\n    }\n\n    bb36: {\n        _68 = &_7;\n        _67 = <Vec<usize> as Deref>::deref(copy _68) -> [return: bb37, unwind unreachable];\n    }\n\n    bb37: {\n        _66 = Nfa::is_accepting(copy _1, copy _67) -> [return: bb38, unwind unreachable];\n    }\n\n    bb38: {\n        switchInt(move _66) -> [0: bb"
    (branch '4' '3' "3, otherwise: bb39" "9, otherwise: bb43") "];\n    }\n\n    bb39: {\n        _69 = BackendStatus::Found;\n        _71 = <str as ToOwned>::to_owned(copy _2) -> [return: bb40, unwind unreachable];\n    }\n\n    bb40: {\n        _70 = std::option::Option::<std::string::String>::Some(move _71);\n        _74 = const report::relation::IN_LANGUAGE;\n        _73 = <str as ToOwned>::to_owned(move _74) -> [return: bb41, unwind unreachable];\n    }\n\n    bb41: {\n        _72 = std::option::Option::<std::string::String>::Some(move _73);\n        _76 = &_8;\n        _75 = HashSet::<Vec<usize>>::len(move _76) -> [return: bb42, unwind unreachable];\n    }\n\n    bb42: {\n        _77 = copy _13;\n        _0 = BackendResult { status: move _69, witness: move _70, relation: move _72, visited_states: move _75, generated_transitions: move _77, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };\n        goto -> bb45;\n    }\n\n    bb43: {\n        _78 = BackendStatus::Exhausted;\n        _79 = std::option::Option::<std::string::String>::None;\n        _80 = std::option::Option::<std::string::String>::None;\n        _82 = &_8;\n        _81 = HashSet::<Vec<usize>>::len(move _82) -> [return: bb44, unwind unreachable];\n    }\n\n    bb44: {\n        _83 = copy _13;\n        _0 = BackendResult { status: move _78, witness: move _79, relation: move _80, visited_states: move _81, generated_transitions: move _83, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };\n        goto -> bb45;\n    }\n\n    bb45: {\n        drop(_8) -> [return: bb46, unwind unreachable];\n    }\n\n    bb46: {\n        drop(_7) -> [return: bb49, unwind unreachable];\n    }\n\n    bb47: {\n        drop(_8) -> [return: bb48, unwind unreachable];\n    }\n\n    bb48: {\n        drop(_7) -> [return: bb49, unwind unreachable];\n    }\n\n    bb49: {\n        return;\n    }\n}\n")))))

def listing := printCode grammar original

inductive Op where
  | now | deadline | start | empty | copyCurrent | intern | chars | intoIter | setIter | read | elapsed | compare | timeout | millis | pack | checked | commitCount | moveKey | contains | size | limit | copyNext | dropCurrent | replaceKey | deref | accept | found | witness | relation | exhausted | dropTable | dropKey | zero
  deriving DecidableEq, Repr

inductive Test where
  | more | flag | full
  deriving DecidableEq, Repr

inductive Block where
  | call (op : Op) (target : Nat)
  | branch (test : Test) (onFalse onTrue : Nat)
  | trap
  | ret
  deriving DecidableEq, Repr

abbrev Code := Nat → Block

/-- Project normal successors. The iterator discriminant is binary.
An invalid discriminant would reach bb11. Aborted calls have no successor. -/
def program (p : Flags) : Code
  | 0 => .call .now 1
  | 1 => .call .deadline 2
  | 2 => .call .start 3
  | 3 => .call .empty 4
  | 4 => .call .copyCurrent 5
  | 5 => .call .intern 6
  | 6 => .call .chars 7
  | 7 => .call .intoIter 8
  | 8 => .call .setIter 9
  | 9 => .call .read 10
  | 10 => if p.1 then .branch .more 13 12 else .branch .more 12 13
  | 11 => .trap
  | 12 => .call .elapsed 14
  | 13 => .call .elapsed 35
  | 14 => .call .compare 15
  | 15 => if p.2.1 then .branch .flag 20 16 else .branch .flag 16 20
  | 16 => .call .timeout 17
  | 17 => .call .elapsed 18
  | 18 => .call .millis 19
  | 19 => .call .pack 47
  | 20 => .call (if p.2.2.1 then .checked else .zero) 21
  | 21 => .call .commitCount 22
  | 22 => .call .moveKey 23
  | 23 => .call .contains 24
  | 24 => if p.2.2.2.1 then .branch .flag 25 33 else .branch .flag 33 25
  | 25 => .call .size 26
  | 26 => if p.2.2.2.2.1 then .branch .full 31 27 else .branch .full 27 31
  | 27 => .call .limit 28
  | 28 => .call .elapsed 29
  | 29 => .call .millis 30
  | 30 => .call .pack 47
  | 31 => .call .copyNext 32
  | 32 => .call .intern 33
  | 33 => .call .dropCurrent 34
  | 34 => .call .replaceKey 9
  | 35 => .call .millis 36
  | 36 => .call .deref 37
  | 37 => .call .accept 38
  | 38 => if p.2.2.2.2.2 then .branch .flag 43 39 else .branch .flag 39 43
  | 39 => .call .found 40
  | 40 => .call .witness 41
  | 41 => .call .relation 42
  | 42 => .call .pack 45
  | 43 => .call .exhausted 44
  | 44 => .call .pack 45
  | 45 => .call .dropTable 46
  | 46 => .call .dropKey 49
  | 47 => .call .dropTable 48
  | 48 => .call .dropKey 49
  | 49 => .ret
  | _ => .trap

def code := program original

def successors : Block → List Nat
  | .call _ n => [n]
  | .branch _ a b => [a,b]
  | _ => []

def parsed (s : String) := decode grammar s

def load (s : String) : Option Flags := do
  let f ← parsed s
  if f = original then some f else none

theorem parse_iff (s : String) (p : Flags) : parsed s = some p ↔ s = printCode grammar p :=
  decode_iff _ _ _

theorem load_iff (s : String) (p : Flags) :
    load s = some p ↔ s = listing ∧ p = original := by
  constructor
  · intro h
    simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q,hq,e⟩ := h
    split at e
    · rename_i eq
      subst q
      cases e
      exact ⟨(parse_iff _ _).mp hq,rfl⟩
    · cases e
  · rintro ⟨rfl,rfl⟩
    have h := (parse_iff listing original).mpr rfl
    simp [load,h]

theorem refused {s} (diff : s ≠ listing) : load s = none := by
  cases h : load s with
  | none => rfl
  | some p => exact (diff ((load_iff s p).mp h).1).elim

theorem closed :
    ((List.range 50).all fun pc =>
      (successors (code pc)).all fun n => decide (n < 50 ∧ n ≠ 11)) = true := by
  decide +kernel

theorem valid_edge {pc n} (h : pc < 50) (edge : n ∈ successors (code pc)) :
    n < 50 ∧ n ≠ 11 :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp closed pc (List.mem_range.mpr h)) n edge)

theorem returns :
    ((List.range 50).filter fun pc => decide (code pc = .ret)) = [49] := by
  decide +kernel

end RegexRel.MirBlocks
