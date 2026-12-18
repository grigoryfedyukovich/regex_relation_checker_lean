module

public import RegexRel.RegInstr

@[expose] public section
namespace RegexRel.RegSyntax

open SliceGrammar RegInstr

abbrev D := Fin 10
abbrev DD := D × D
def number (p : DD) : Nat := p.1.val * 10 + p.2.val
def renderDigit (d : D) : Char := Char.ofNat (48 + d.val)
def readDigit (c : Char) : Option D :=
  let i := c.toNat - 48
  if h : i < 10 then
    let d : D := ⟨i,h⟩
    if c = renderDigit d then some d else none
  else none

theorem round : ∀ d : D, readDigit (renderDigit d) = some d := by decide +kernel

theorem digit_iff (c : Char) (d : D) : readDigit c = some d ↔ c = renderDigit d := by
  constructor
  · intro h
    unfold readDigit at h
    dsimp only at h
    split at h
    · split at h
      · cases h
        assumption
      · contradiction
    · contradiction
  · rintro rfl
    exact round d

def digit : Codec D where
  emit d := [renderDigit d]
  read
    | [] => none
    | c :: xs => (readDigit c).map fun d => (d,xs)
  law xs d rest := by
    cases xs <;> simp [Option.map_eq_some_iff,digit_iff]

def two : Codec DD := pair digit digit

/-- Each field is an occurrence, not a shared variable. Distinct occurrences
of the same local can therefore be independently rerouted and detected. -/
abbrev A20 := ((DD × DD) × (DD × DD))
def c20 : Codec A20 :=
  pair (pair (frame "    bb20: {\n        _" two "")
    (frame " = AddWithOverflow(copy _" two ""))
    (pair (frame ", const 1_usize);\n        assert(!move (_" two "")
    (frame ".1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _" two ", const 1_usize) -> [success: bb21, unwind unreachable];\n    }\n\n"))
def b20 (w : A20) : Block :=
  ⟨[.addOne (number w.1.1) (.copy (number w.1.2))],.checked (number w.2.1) (number w.2.2) 21⟩

abbrev A21 := ((DD × (DD × DD)) × (D × (DD × DD)))
def c21 : Codec A21 :=
  pair (pair (frame "    bb21: {\n        _" two "")
    (pair (frame " = move (_" two "")
    (frame ".0: usize);\n        _" two "")))
    (pair (frame " = &_" digit "")
    (pair (frame ";\n        _" two "")
    (frame " = <Vec<usize> as Deref>::deref(copy _" two ") -> [return: bb22, unwind unreachable];\n    }\n\n")))
def b21 (w : A21) : Block :=
  ⟨[.assign (number w.1.1) (.take (number w.1.2.1)),.ref (number w.1.2.2) w.2.1.val false,.derefKey (number w.2.2.1) (.copy (number w.2.2.2))],.jump 22⟩

abbrev A22 := ((DD × D) × (DD × DD))
def c22 : Codec A22 :=
  pair (pair (frame "    bb22: {\n        _" two "")
    (frame " = Nfa::step(copy _" digit ""))
    (pair (frame ", copy _" two "")
    (frame ", copy _" two ") -> [return: bb23, unwind unreachable];\n    }\n\n"))
def b22 (w : A22) : Block :=
  ⟨[.step (number w.1.1) (.copy w.1.2.val) (.copy (number w.2.1)) (.copy (number w.2.2))],.jump 23⟩

abbrev A23 := ((DD × (D × DD)) × ((DD × DD) × (DD × DD)))
def c23 : Codec A23 :=
  pair (pair (frame "    bb23: {\n        _" two "")
    (pair (frame " = &_" digit "")
    (frame ";\n        _" two "")))
    (pair (pair (frame " = &_" two "")
    (frame ";\n        _" two ""))
    (pair (frame " = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _" two "")
    (frame ", copy _" two ") -> [return: bb24, unwind unreachable];\n    }\n\n")))
def b23 (w : A23) : Block :=
  ⟨[.ref (number w.1.1) w.1.2.1.val false,.ref (number w.1.2.2) (number w.2.1.1) false,.contains (number w.2.1.2) (.take (number w.2.2.1)) (.copy (number w.2.2.2))],.jump 24⟩

abbrev A24 := DD
def c24 : Codec A24 :=
  frame "    bb24: {\n        switchInt(move _" two ") -> [0: bb25, otherwise: bb33];\n    }\n\n"
def b24 (w : A24) : Block :=
  ⟨[],.branch (.take (number w)) 25 33⟩

abbrev A25 := ((DD × D) × (DD × DD))
def c25 : Codec A25 :=
  pair (pair (frame "    bb25: {\n        _" two "")
    (frame " = &_" digit ""))
    (pair (frame ";\n        _" two "")
    (frame " = HashSet::<Vec<usize>>::len(move _" two ") -> [return: bb26, unwind unreachable];\n    }\n\n"))
def b25 (w : A25) : Block :=
  ⟨[.ref (number w.1.1) w.1.2.val false,.len (number w.2.1) (.take (number w.2.2))],.jump 26⟩

abbrev A26 := ((DD × (D × DD)) × (DD × (DD × DD)))
def c26 : Codec A26 :=
  pair (pair (frame "    bb26: {\n        _" two "")
    (pair (frame " = copy ((*_" digit "")
    (frame ").1: usize);\n        _" two "")))
    (pair (frame " = Ge(move _" two "")
    (pair (frame ", move _" two "")
    (frame ");\n        switchInt(move _" two ") -> [0: bb31, otherwise: bb27];\n    }\n\n")))
def b26 (w : A26) : Block :=
  ⟨[.cap (number w.1.1) (.copy w.1.2.1.val),.ge (number w.1.2.2) (.take (number w.2.1)) (.take (number w.2.2.1))],.branch (.take (number w.2.2.2)) 31 27⟩

abbrev A27 := ((DD × (DD × DD)) × ((DD × D) × (DD × DD)))
def c27 : Codec A27 :=
  pair (pair (frame "    bb27: {\n        _" two "")
    (pair (frame " = BackendStatus::StateLimit;\n        _" two "")
    (frame " = std::option::Option::<std::string::String>::None;\n        _" two "")))
    (pair (pair (frame " = std::option::Option::<std::string::String>::None;\n        _" two "")
    (frame " = &_" digit ""))
    (pair (frame ";\n        _" two "")
    (frame " = HashSet::<Vec<usize>>::len(move _" two ") -> [return: bb28, unwind unreachable];\n    }\n\n")))
def b27 (w : A27) : Block :=
  ⟨[.limit (number w.1.1),.absent (number w.1.2.1),.absent (number w.1.2.2),.ref (number w.2.1.1) w.2.1.2.val false,.len (number w.2.2.1) (.take (number w.2.2.2))],.jump 28⟩

abbrev A28 := ((DD × (DD × DD)) × (D × (DD × DD)))
def c28 : Codec A28 :=
  pair (pair (frame "    bb28: {\n        _" two "")
    (pair (frame " = copy _" two "")
    (frame ";\n        _" two "")))
    (pair (frame " = &_" digit "")
    (pair (frame ";\n        _" two "")
    (frame " = Instant::elapsed(move _" two ") -> [return: bb29, unwind unreachable];\n    }\n\n")))
def b28 (w : A28) : Block :=
  ⟨[.assign (number w.1.1) (.copy (number w.1.2.1)),.ref (number w.1.2.2) w.2.1.val false,.elapsed (number w.2.2.1) (.take (number w.2.2.2))],.jump 29⟩

abbrev A29 := ((DD × DD) × (DD × DD))
def c29 : Codec A29 :=
  pair (pair (frame "    bb29: {\n        _" two "")
    (frame " = &_" two ""))
    (pair (frame ";\n        _" two "")
    (frame " = Duration::as_millis(move _" two ") -> [return: bb30, unwind unreachable];\n    }\n\n"))
def b29 (w : A29) : Block :=
  ⟨[.ref (number w.1.1) (number w.1.2) false,.millis (number w.2.1) (.take (number w.2.2))],.jump 30⟩

abbrev A30 := (((D × DD) × (DD × DD)) × ((DD × DD) × (DD × DD)))
def c30 : Codec A30 :=
  pair (pair (pair (frame "    bb30: {\n        _" digit "")
    (frame " = BackendResult { status: move _" two ""))
    (pair (frame ", witness: move _" two "")
    (frame ", relation: move _" two "")))
    (pair (pair (frame ", visited_states: move _" two "")
    (frame ", generated_transitions: move _" two ""))
    (pair (frame ", analysis_ms: move _" two "")
    (frame ", witness_extraction_ms: const 0_u128 };\n        drop(_" two ") -> [return: bb47, unwind unreachable];\n    }\n\n")))
def b30 (w : A30) : Block :=
  ⟨[.pack w.1.1.1.val (.take (number w.1.1.2)) (.take (number w.1.2.1)) (.take (number w.1.2.2)) (.take (number w.2.1.1)) (.take (number w.2.1.2)) (.take (number w.2.2.1)),.drop (number w.2.2.2)],.jump 47⟩

abbrev A31 := ((DD × (D × DD)) × (DD × (DD × DD)))
def c31 : Codec A31 :=
  pair (pair (frame "    bb31: {\n        _" two "")
    (pair (frame " = &mut _" digit "")
    (frame ";\n        _" two "")))
    (pair (frame " = &_" two "")
    (pair (frame ";\n        _" two "")
    (frame " = <Vec<usize> as Clone>::clone(move _" two ") -> [return: bb32, unwind unreachable];\n    }\n\n")))
def b31 (w : A31) : Block :=
  ⟨[.ref (number w.1.1) w.1.2.1.val true,.ref (number w.1.2.2) (number w.2.1) false,.clone (number w.2.2.1) (.take (number w.2.2.2))],.jump 32⟩

abbrev A32 := (DD × (DD × DD))
def c32 : Codec A32 :=
  pair (frame "    bb32: {\n        _" two "")
    (pair (frame " = HashSet::<Vec<usize>>::insert(move _" two "")
    (frame ", move _" two ") -> [return: bb33, unwind unreachable];\n    }\n\n"))
def b32 (w : A32) : Block :=
  ⟨[.insert (number w.1) (.take (number w.2.1)) (.take (number w.2.2))],.jump 33⟩

abbrev A33 := (DD × (DD × D))
def c33 : Codec A33 :=
  pair (frame "    bb33: {\n        _" two "")
    (pair (frame " = move _" two "")
    (frame ";\n        drop(_" digit ") -> [return: bb34, unwind unreachable];\n    }\n\n"))
def b33 (w : A33) : Block :=
  ⟨[.assign (number w.1) (.take (number w.2.1)),.drop w.2.2.val],.jump 34⟩

abbrev A34 := (D × DD)
def c34 : Codec A34 :=
  pair (frame "    bb34: {\n        _" digit "")
    (frame " = move _" two ";\n        goto -> bb9;\n    }\n\n")
def b34 (w : A34) : Block :=
  ⟨[.assign w.1.val (.take (number w.2))],.jump 9⟩

abbrev Wiring := (((A20 × (A21 × A22)) × ((A23 × A24) × (A25 × A26))) × (((A27 × A28) × (A29 × A30)) × ((A31 × A32) × (A33 × A34))))
def grammar : Codec Wiring :=
  frame "fn nfa_match_input(_1: &Nfa, _2: &str, _3: &Config) -> BackendResult {\n    debug nfa => _1;\n    debug input => _2;\n    debug config => _3;\n    let mut _0: analysis::BackendResult;\n    let _4: std::time::Instant;\n    let mut _6: u64;\n    let _9: bool;\n    let mut _10: &mut std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _11: std::vec::Vec<usize>;\n    let mut _12: &std::vec::Vec<usize>;\n    let mut _14: std::str::Chars<'_>;\n    let mut _15: std::str::Chars<'_>;\n    let mut _17: std::option::Option<char>;\n    let mut _18: &mut std::str::Chars<'_>;\n    let mut _19: isize;\n    let mut _21: bool;\n    let mut _22: &std::time::Duration;\n    let _23: std::time::Duration;\n    let mut _24: &std::time::Instant;\n    let mut _25: &std::time::Duration;\n    let mut _26: analysis::BackendStatus;\n    let mut _27: std::option::Option<std::string::String>;\n    let mut _28: std::option::Option<std::string::String>;\n    let mut _29: usize;\n    let mut _30: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _31: usize;\n    let mut _32: u128;\n    let mut _33: &std::time::Duration;\n    let _34: std::time::Duration;\n    let mut _35: &std::time::Instant;\n    let mut _36: (usize, bool);\n    let _38: &[usize];\n    let _39: &std::vec::Vec<usize>;\n    let mut _40: bool;\n    let mut _41: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let _42: &std::vec::Vec<usize>;\n    let mut _43: bool;\n    let mut _44: usize;\n    let mut _45: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _46: usize;\n    let mut _47: analysis::BackendStatus;\n    let mut _48: std::option::Option<std::string::String>;\n    let mut _49: std::option::Option<std::string::String>;\n    let mut _50: usize;\n    let mut _51: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _52: usize;\n    let mut _53: u128;\n    let mut _54: &std::time::Duration;\n    let _55: std::time::Duration;\n    let mut _56: &std::time::Instant;\n    let _57: bool;\n    let mut _58: &mut std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _59: std::vec::Vec<usize>;\n    let mut _60: &std::vec::Vec<usize>;\n    let mut _61: std::vec::Vec<usize>;\n    let mut _63: &std::time::Duration;\n    let _64: std::time::Duration;\n    let mut _65: &std::time::Instant;\n    let mut _66: bool;\n    let _67: &[usize];\n    let _68: &std::vec::Vec<usize>;\n    let mut _69: analysis::BackendStatus;\n    let mut _70: std::option::Option<std::string::String>;\n    let mut _71: std::string::String;\n    let mut _72: std::option::Option<std::string::String>;\n    let mut _73: std::string::String;\n    let mut _74: &str;\n    let mut _75: usize;\n    let mut _76: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _77: usize;\n    let mut _78: analysis::BackendStatus;\n    let mut _79: std::option::Option<std::string::String>;\n    let mut _80: std::option::Option<std::string::String>;\n    let mut _81: usize;\n    let mut _82: &std::collections::HashSet<std::vec::Vec<usize>>;\n    let mut _83: usize;\n    scope 1 {\n        debug started => _4;\n        let _5: std::time::Duration;\n        scope 2 {\n            debug deadline => _5;\n            let mut _7: std::vec::Vec<usize>;\n            scope 3 {\n                debug subset => _7;\n                let mut _8: std::collections::HashSet<std::vec::Vec<usize>>;\n                scope 4 {\n                    debug seen => _8;\n                    let mut _13: usize;\n                    scope 5 {\n                        debug generated => _13;\n                        let mut _16: std::str::Chars<'_>;\n                        let _62: u128;\n                        scope 6 {\n                            debug iter => _16;\n                            let _20: char;\n                            scope 7 {\n                                debug ch => _20;\n                                let _37: std::vec::Vec<usize>;\n                                scope 8 {\n                                    debug next => _37;\n                                }\n                            }\n                        }\n                        scope 9 {\n                            debug analysis_ms => _62;\n                        }\n                    }\n                }\n            }\n        }\n    }\n\n    bb0: {\n        _4 = Instant::now() -> [return: bb1, unwind unreachable];\n    }\n\n    bb1: {\n        _6 = copy ((*_3).2: u64);\n        _5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];\n    }\n\n    bb2: {\n        _7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _8 = HashSet::<Vec<usize>>::new() -> [return: bb4, unwind unreachable];\n    }\n\n    bb4: {\n        _10 = &mut _8;\n        _12 = &_7;\n        _11 = <Vec<usize> as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];\n    }\n\n    bb5: {\n        _9 = HashSet::<Vec<usize>>::insert(move _10, move _11) -> [return: bb6, unwind unreachable];\n    }\n\n    bb6: {\n        _13 = const 0_usize;\n        _15 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];\n    }\n\n    bb7: {\n        _14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb8, unwind unreachable];\n    }\n\n    bb8: {\n        _16 = move _14;\n        goto -> bb9;\n    }\n\n    bb9: {\n        _18 = &mut _16;\n        _17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb10, unwind unreachable];\n    }\n\n    bb10: {\n        _19 = discriminant(_17);\n        switchInt(move _19) -> [0: bb13, 1: bb12, otherwise: bb11];\n    }\n\n    bb11: {\n        unreachable;\n    }\n\n    bb12: {\n        _20 = copy ((_17 as Some).0: char);\n        _24 = &_4;\n        _23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];\n    }\n\n    bb13: {\n        _65 = &_4;\n        _64 = Instant::elapsed(move _65) -> [return: bb35, unwind unreachable];\n    }\n\n    bb14: {\n        _22 = &_23;\n        _25 = &_5;\n        _21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];\n    }\n\n    bb15: {\n        switchInt(move _21) -> [0: bb20, otherwise: bb16];\n    }\n\n    bb16: {\n        _26 = BackendStatus::Timeout;\n        _27 = std::option::Option::<std::string::String>::None;\n        _28 = std::option::Option::<std::string::String>::None;\n        _30 = &_8;\n        _29 = HashSet::<Vec<usize>>::len(move _30) -> [return: bb17, unwind unreachable];\n    }\n\n    bb17: {\n        _31 = copy _13;\n        _35 = &_4;\n        _34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];\n    }\n\n    bb18: {\n        _33 = &_34;\n        _32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];\n    }\n\n    bb19: {\n        _0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };\n        goto -> bb47;\n    }\n\n"
    (pair (pair (pair (c20)
    (pair (c21)
    (c22)))
    (pair (pair (c23)
    (c24))
    (pair (c25)
    (c26))))
    (pair (pair (pair (c27)
    (c28))
    (pair (c29)
    (c30)))
    (pair (pair (c31)
    (c32))
    (pair (c33)
    (c34))))) "    bb35: {\n        _63 = &_64;\n        _62 = Duration::as_millis(move _63) -> [return: bb36, unwind unreachable];\n    }\n\n    bb36: {\n        _68 = &_7;\n        _67 = <Vec<usize> as Deref>::deref(copy _68) -> [return: bb37, unwind unreachable];\n    }\n\n    bb37: {\n        _66 = Nfa::is_accepting(copy _1, copy _67) -> [return: bb38, unwind unreachable];\n    }\n\n    bb38: {\n        switchInt(move _66) -> [0: bb43, otherwise: bb39];\n    }\n\n    bb39: {\n        _69 = BackendStatus::Found;\n        _71 = <str as ToOwned>::to_owned(copy _2) -> [return: bb40, unwind unreachable];\n    }\n\n    bb40: {\n        _70 = std::option::Option::<std::string::String>::Some(move _71);\n        _74 = const report::relation::IN_LANGUAGE;\n        _73 = <str as ToOwned>::to_owned(move _74) -> [return: bb41, unwind unreachable];\n    }\n\n    bb41: {\n        _72 = std::option::Option::<std::string::String>::Some(move _73);\n        _76 = &_8;\n        _75 = HashSet::<Vec<usize>>::len(move _76) -> [return: bb42, unwind unreachable];\n    }\n\n    bb42: {\n        _77 = copy _13;\n        _0 = BackendResult { status: move _69, witness: move _70, relation: move _72, visited_states: move _75, generated_transitions: move _77, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };\n        goto -> bb45;\n    }\n\n    bb43: {\n        _78 = BackendStatus::Exhausted;\n        _79 = std::option::Option::<std::string::String>::None;\n        _80 = std::option::Option::<std::string::String>::None;\n        _82 = &_8;\n        _81 = HashSet::<Vec<usize>>::len(move _82) -> [return: bb44, unwind unreachable];\n    }\n\n    bb44: {\n        _83 = copy _13;\n        _0 = BackendResult { status: move _78, witness: move _79, relation: move _80, visited_states: move _81, generated_transitions: move _83, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };\n        goto -> bb45;\n    }\n\n    bb45: {\n        drop(_8) -> [return: bb46, unwind unreachable];\n    }\n\n    bb46: {\n        drop(_7) -> [return: bb49, unwind unreachable];\n    }\n\n    bb47: {\n        drop(_8) -> [return: bb48, unwind unreachable];\n    }\n\n    bb48: {\n        drop(_7) -> [return: bb49, unwind unreachable];\n    }\n\n    bb49: {\n        return;\n    }\n}\n"

def original : Wiring :=
  ((((((3,6),(1,3)),((3,6),(1,3))),((((1,3),((3,6),(3,9))),(7,((3,8),(3,9)))),(((3,7),1),((3,8),(2,0))))),(((((4,1),(8,(4,2))),(((3,7),(4,0)),((4,1),(4,2)))),(4,0)),((((4,5),8),((4,4),(4,5))),(((4,6),(3,(4,3))),((4,4),((4,6),(4,3))))))),((((((4,7),((4,8),(4,9))),(((5,1),8),((5,0),(5,1)))),(((5,2),((1,3),(5,6))),(4,((5,5),(5,6))))),((((5,4),(5,5)),((5,3),(5,4))),(((0,(4,7)),((4,8),(4,9))),(((5,0),(5,2)),((5,3),(3,7)))))),(((((5,8),(8,(6,0))),((3,7),((5,9),(6,0)))),((5,7),((5,8),(5,9)))),(((6,1),((3,7),7)),(7,(6,1))))))

def lower (w : Wiring) : RegInstr.Code
  | 20 => some (b20 w.1.1.1)
  | 21 => some (b21 w.1.1.2.1)
  | 22 => some (b22 w.1.1.2.2)
  | 23 => some (b23 w.1.2.1.1)
  | 24 => some (b24 w.1.2.1.2)
  | 25 => some (b25 w.1.2.2.1)
  | 26 => some (b26 w.1.2.2.2)
  | 27 => some (b27 w.2.1.1.1)
  | 28 => some (b28 w.2.1.1.2)
  | 29 => some (b29 w.2.1.2.1)
  | 30 => some (b30 w.2.1.2.2)
  | 31 => some (b31 w.2.2.1.1)
  | 32 => some (b32 w.2.2.1.2)
  | 33 => some (b33 w.2.2.2.1)
  | 34 => some (b34 w.2.2.2.2)
  | _ => none

def code := lower original
def listing := printCode grammar original

def load (text : String) : Option Wiring :=
  if text = listing then decode grammar text else none

theorem roundtrip_all (p : Wiring) :
    decode grammar (printCode grammar p) = some p := roundtrip _ _

theorem accepted (text : String) (p : Wiring) :
    load text = some p ↔ text = listing ∧ p = original := by
  by_cases h : text = listing
  · subst text
    have ok : decode grammar listing = some original := roundtrip _ _
    simp only [load,↓reduceIte,ok,Option.some.injEq,true_and]
    exact eq_comm
  · simp [load,h]

theorem edit (p : Wiring) (diff : p ≠ original) :
    decode grammar (printCode grammar p) = some p ∧ load (printCode grammar p) = none := by
  have ne : printCode grammar p ≠ listing := fun eq => diff (SliceGrammar.unique grammar eq)
  exact ⟨roundtrip_all p,ite_eq_right ne⟩

theorem decoded_call :
    code 22 = some ⟨[.step 37 (.copy 1) (.copy 38) (.copy 20)],.jump 23⟩ ∧
    code 32 = some ⟨[.insert 57 (.take 58) (.take 59)],.jump 33⟩ := ⟨rfl,rfl⟩

end RegexRel.RegSyntax
