module

public import RegexRel.SourceMatch.Artifact

/-! Exact library MIR binding for the prepared worker reachability inventory.
The external inventory checks both complete image digests and independently
enumerates the structural graph and its contract boundaries. This Lean gate
checks each selected body verbatim, including declarations, operations, block
order, and every continuation. It checks the uniqueness of each selected
definition name. A body match does not discharge a service or reachability
invariant.
-/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Inventory

open SourceMatch.Artifact (rows readBody)

structure Body where
  name : String
  header : String
  first : Nat
  text : String

def Body.select (body : Body) (imageRows : List String) : Option String :=
  (readBody body.header (imageRows.drop (body.first - 1))).map Prod.fst

def Body.named (body : Body) (line : String) : Bool :=
  line.startsWith ("fn " ++ body.name ++ "(")

def Body.check (body : Body) (imageRows definitions : List String) : Bool :=
  (body.select imageRows == some body.text) &&
    (definitions.filter body.named == [body.header])

/-- An accepted body is byte-for-byte the recorded definition at its pinned
offset, and there is exactly one definition candidate under its name. -/
theorem Body.check_sound {body : Body} {imageRows definitions : List String}
    (ok : body.check imageRows definitions = true) :
    body.select imageRows = some body.text ∧
      definitions.filter body.named = [body.header] := by
  simpa [Body.check, beq_iff_eq] using ok

def single : Body :=
  ⟨"analysis::search_single",
   "fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {", 13901, r####"fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {
    debug nfa => _1;
    debug config => _2;
    let mut _0: analysis::BackendResult;
    let _3: std::time::Instant;
    let mut _5: u64;
    let mut _7: std::vec::Vec<usize>;
    let mut _9: std::boxed::Box<std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>>;
    let mut _10: analysis::SearchNode<analysis::SubsetKey>;
    let mut _11: analysis::SubsetKey;
    let mut _12: &analysis::SubsetKey;
    let mut _13: std::option::Option<(usize, char)>;
    let _15: bool;
    let mut _16: &mut std::collections::HashSet<analysis::SubsetKey>;
    let mut _18: [usize; 1];
    let mut _20: std::option::Option<usize>;
    let mut _21: &mut std::collections::VecDeque<usize>;
    let mut _22: isize;
    let mut _24: bool;
    let mut _25: &std::time::Duration;
    let _26: std::time::Duration;
    let mut _27: &std::time::Instant;
    let mut _28: &std::time::Duration;
    let mut _29: analysis::BackendStatus;
    let mut _30: usize;
    let mut _31: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _32: usize;
    let mut _33: bool;
    let _34: &[usize];
    let _35: &std::vec::Vec<usize>;
    let _36: &analysis::SearchNode<analysis::SubsetKey>;
    let mut _37: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _39: &std::time::Duration;
    let _40: std::time::Duration;
    let mut _41: &std::time::Instant;
    let _44: &[analysis::SearchNode<analysis::SubsetKey>];
    let _45: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _47: &std::time::Duration;
    let _48: std::time::Duration;
    let mut _49: &std::time::Instant;
    let mut _50: analysis::BackendStatus;
    let mut _51: std::option::Option<std::string::String>;
    let mut _52: std::option::Option<std::string::String>;
    let mut _53: std::string::String;
    let mut _54: &str;
    let mut _55: usize;
    let mut _56: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _57: usize;
    let mut _59: std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>;
    let _60: &[usize];
    let _61: &std::vec::Vec<usize>;
    let _62: &analysis::SearchNode<analysis::SubsetKey>;
    let mut _63: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let _65: &[&charset::CharSet];
    let _66: &std::vec::Vec<&charset::CharSet>;
    let mut _67: std::vec::IntoIter<char>;
    let mut _69: std::option::Option<char>;
    let mut _70: &mut std::vec::IntoIter<char>;
    let mut _71: isize;
    let mut _73: bool;
    let mut _74: &std::time::Duration;
    let _75: std::time::Duration;
    let mut _76: &std::time::Instant;
    let mut _77: &std::time::Duration;
    let mut _78: analysis::BackendStatus;
    let mut _79: usize;
    let mut _80: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _81: usize;
    let mut _82: (usize, bool);
    let mut _84: std::vec::Vec<usize>;
    let _85: &[usize];
    let _86: &std::vec::Vec<usize>;
    let _87: &analysis::SearchNode<analysis::SubsetKey>;
    let mut _88: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _89: bool;
    let mut _90: &mut std::collections::HashSet<analysis::SubsetKey>;
    let mut _91: analysis::SubsetKey;
    let mut _92: &analysis::SubsetKey;
    let mut _93: bool;
    let mut _94: usize;
    let mut _95: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _96: usize;
    let mut _97: analysis::BackendStatus;
    let mut _98: usize;
    let mut _99: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _100: usize;
    let mut _102: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let _103: ();
    let mut _104: &mut std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _105: analysis::SearchNode<analysis::SubsetKey>;
    let mut _106: analysis::SubsetKey;
    let mut _107: std::option::Option<(usize, char)>;
    let mut _108: (usize, char);
    let _109: ();
    let mut _110: &mut std::collections::VecDeque<usize>;
    let mut _111: analysis::BackendStatus;
    let mut _112: usize;
    let mut _113: &std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
    let mut _114: usize;
    let mut _115: *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>;
    scope 1 {
        debug started => _3;
        let _4: std::time::Duration;
        scope 2 {
            debug deadline => _4;
            let _6: analysis::SubsetKey;
            scope 3 {
                debug initial => _6;
                let mut _8: std::vec::Vec<analysis::SearchNode<analysis::SubsetKey>>;
                let mut _116: *const ();
                let mut _117: usize;
                let mut _118: usize;
                let mut _119: usize;
                let mut _120: bool;
                let mut _121: *const ();
                let mut _122: usize;
                let mut _123: bool;
                let mut _124: bool;
                let mut _125: bool;
                let mut _126: bool;
                scope 4 {
                    debug nodes => _8;
                    let mut _14: std::collections::HashSet<analysis::SubsetKey>;
                    scope 5 {
                        debug visited => _14;
                        let mut _17: std::collections::VecDeque<usize>;
                        scope 6 {
                            debug queue => _17;
                            let mut _19: usize;
                            scope 7 {
                                debug generated_transitions => _19;
                                scope 8 {
                                    debug node_id => _23;
                                    let _23: usize;
                                    let _38: u128;
                                    let _58: std::vec::Vec<&charset::CharSet>;
                                    scope 9 {
                                        debug analysis_ms => _38;
                                        let _42: std::time::Instant;
                                        scope 10 {
                                            debug witness_started => _42;
                                            let _43: std::string::String;
                                            scope 11 {
                                                debug witness => _43;
                                                let _46: u128;
                                                scope 12 {
                                                    debug witness_extraction_ms => _46;
                                                }
                                            }
                                        }
                                    }
                                    scope 13 {
                                        debug sets => _58;
                                        let _64: std::vec::Vec<char>;
                                        scope 14 {
                                            debug representatives => _64;
                                            let mut _68: std::vec::IntoIter<char>;
                                            scope 15 {
                                                debug iter => _68;
                                                let _72: char;
                                                scope 16 {
                                                    debug ch => _72;
                                                    let _83: analysis::SubsetKey;
                                                    scope 17 {
                                                        debug next => _83;
                                                        let _101: usize;
                                                        scope 18 {
                                                            debug next_id => _101;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    bb0: {
        _3 = Instant::now() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = copy ((*_2).2: u64);
        _4 = Duration::from_millis(move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _6 = SubsetKey(move _7);
        _9 = Box::<[analysis::SearchNode<SubsetKey>; 1]>::new_uninit() -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _12 = &_6;
        _11 = <SubsetKey as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _13 = std::option::Option::<(usize, char)>::None;
        _10 = analysis::SearchNode::<SubsetKey> { key: move _11, parent: move _13 };
        _115 = copy (_9.0: std::ptr::Unique<std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>>) as *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> (BoxDerefTransmute);
        _116 = copy _115 as *const () (PtrToPtr);
        _117 = copy _116 as usize (Transmute);
        _118 = Sub(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _119 = BitAnd(copy _117, copy _118);
        _120 = Eq(copy _119, const 0_usize);
        assert(copy _120, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _117) -> [success: bb76, unwind unreachable];
    }

    bb6: {
        _14 = HashSet::<SubsetKey>::new() -> [return: bb7, unwind unreachable];
    }

    bb7: {
        _16 = &mut _14;
        _15 = HashSet::<SubsetKey>::insert(move _16, copy _6) -> [return: bb8, unwind unreachable];
    }

    bb8: {
        _18 = [const 0_usize];
        _17 = <VecDeque<usize> as From<[usize; 1]>>::from(move _18) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _19 = const 0_usize;
        goto -> bb10;
    }

    bb10: {
        _21 = &mut _17;
        _20 = VecDeque::<usize>::pop_front(move _21) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _22 = discriminant(_20);
        switchInt(move _22) -> [1: bb12, 0: bb65, otherwise: bb41];
    }

    bb12: {
        _23 = copy ((_20 as Some).0: usize);
        _27 = &_3;
        _26 = Instant::elapsed(move _27) -> [return: bb13, unwind unreachable];
    }

    bb13: {
        _25 = &_26;
        _28 = &_4;
        _24 = <Duration as PartialOrd>::ge(move _25, move _28) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        switchInt(move _24) -> [0: bb17, otherwise: bb15];
    }

    bb15: {
        _29 = BackendStatus::Timeout;
        _31 = &_8;
        _30 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _31) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        _32 = copy _19;
        _0 = analysis::stopped_result(move _29, move _30, move _32, copy _3) -> [return: bb72, unwind unreachable];
    }

    bb17: {
        _37 = &_8;
        _36 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _37, copy _23) -> [return: bb18, unwind unreachable];
    }

    bb18: {
        _35 = &(((*_36).0: analysis::SubsetKey).0: std::vec::Vec<usize>);
        _34 = <Vec<usize> as Deref>::deref(copy _35) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        _33 = Nfa::is_accepting(copy _1, copy _34) -> [return: bb20, unwind unreachable];
    }

    bb20: {
        switchInt(move _33) -> [0: bb31, otherwise: bb21];
    }

    bb21: {
        _41 = &_3;
        _40 = Instant::elapsed(move _41) -> [return: bb22, unwind unreachable];
    }

    bb22: {
        _39 = &_40;
        _38 = Duration::as_millis(move _39) -> [return: bb23, unwind unreachable];
    }

    bb23: {
        _42 = Instant::now() -> [return: bb24, unwind unreachable];
    }

    bb24: {
        _45 = &_8;
        _44 = <Vec<analysis::SearchNode<SubsetKey>> as Deref>::deref(copy _45) -> [return: bb25, unwind unreachable];
    }

    bb25: {
        _43 = analysis::reconstruct::<SubsetKey>(copy _44, copy _23) -> [return: bb26, unwind unreachable];
    }

    bb26: {
        _49 = &_42;
        _48 = Instant::elapsed(move _49) -> [return: bb27, unwind unreachable];
    }

    bb27: {
        _47 = &_48;
        _46 = Duration::as_millis(move _47) -> [return: bb28, unwind unreachable];
    }

    bb28: {
        _50 = BackendStatus::Found;
        _51 = std::option::Option::<std::string::String>::Some(copy _43);
        _54 = const report::relation::IN_LANGUAGE;
        _53 = <str as ToOwned>::to_owned(move _54) -> [return: bb29, unwind unreachable];
    }

    bb29: {
        _52 = std::option::Option::<std::string::String>::Some(move _53);
        _56 = &_8;
        _55 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _56) -> [return: bb30, unwind unreachable];
    }

    bb30: {
        _57 = copy _19;
        _0 = BackendResult { status: move _50, witness: move _51, relation: move _52, visited_states: move _55, generated_transitions: move _57, analysis_ms: copy _38, witness_extraction_ms: copy _46 };
        goto -> bb72;
    }

    bb31: {
        _63 = &_8;
        _62 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _63, copy _23) -> [return: bb32, unwind unreachable];
    }

    bb32: {
        _61 = &(((*_62).0: analysis::SubsetKey).0: std::vec::Vec<usize>);
        _60 = <Vec<usize> as Deref>::deref(copy _61) -> [return: bb33, unwind unreachable];
    }

    bb33: {
        _59 = Nfa::outgoing_sets(copy _1, copy _60) -> [return: bb34, unwind unreachable];
    }

    bb34: {
        _58 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::collect::<Vec<&CharSet>>(move _59) -> [return: bb35, unwind unreachable];
    }

    bb35: {
        _66 = &_58;
        _65 = <Vec<&CharSet> as Deref>::deref(copy _66) -> [return: bb36, unwind unreachable];
    }

    bb36: {
        _64 = representative_chars::<&CharSet>(copy _65) -> [return: bb37, unwind unreachable];
    }

    bb37: {
        _67 = <Vec<char> as IntoIterator>::into_iter(copy _64) -> [return: bb38, unwind unreachable];
    }

    bb38: {
        _68 = move _67;
        goto -> bb39;
    }

    bb39: {
        _70 = &mut _68;
        _69 = <std::vec::IntoIter<char> as Iterator>::next(copy _70) -> [return: bb40, unwind unreachable];
    }

    bb40: {
        _71 = discriminant(_69);
        switchInt(move _71) -> [0: bb43, 1: bb42, otherwise: bb41];
    }

    bb41: {
        unreachable;
    }

    bb42: {
        _72 = copy ((_69 as Some).0: char);
        _76 = &_3;
        _75 = Instant::elapsed(move _76) -> [return: bb44, unwind unreachable];
    }

    bb43: {
        drop(_68) -> [return: bb64, unwind unreachable];
    }

    bb44: {
        _74 = &_75;
        _77 = &_4;
        _73 = <Duration as PartialOrd>::ge(move _74, move _77) -> [return: bb45, unwind unreachable];
    }

    bb45: {
        switchInt(move _73) -> [0: bb48, otherwise: bb46];
    }

    bb46: {
        _78 = BackendStatus::Timeout;
        _80 = &_8;
        _79 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _80) -> [return: bb47, unwind unreachable];
    }

    bb47: {
        _81 = copy _19;
        _0 = analysis::stopped_result(move _78, move _79, move _81, copy _3) -> [return: bb70, unwind unreachable];
    }

    bb48: {
        _82 = AddWithOverflow(copy _19, const 1_usize);
        assert(!move (_82.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _19, const 1_usize) -> [success: bb49, unwind unreachable];
    }

    bb49: {
        _19 = move (_82.0: usize);
        _88 = &_8;
        _87 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _88, copy _23) -> [return: bb50, unwind unreachable];
    }

    bb50: {
        _86 = &(((*_87).0: analysis::SubsetKey).0: std::vec::Vec<usize>);
        _85 = <Vec<usize> as Deref>::deref(copy _86) -> [return: bb51, unwind unreachable];
    }

    bb51: {
        _84 = Nfa::step(copy _1, copy _85, copy _72) -> [return: bb52, unwind unreachable];
    }

    bb52: {
        _83 = SubsetKey(move _84);
        _90 = &mut _14;
        _92 = &_83;
        _91 = <SubsetKey as Clone>::clone(move _92) -> [return: bb53, unwind unreachable];
    }

    bb53: {
        _89 = HashSet::<SubsetKey>::insert(move _90, move _91) -> [return: bb54, unwind unreachable];
    }

    bb54: {
        switchInt(move _89) -> [0: bb56, otherwise: bb55];
    }

    bb55: {
        _95 = &_8;
        _94 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _95) -> [return: bb57, unwind unreachable];
    }

    bb56: {
        drop(_83) -> [return: bb39, unwind unreachable];
    }

    bb57: {
        _96 = copy ((*_2).1: usize);
        _93 = Ge(move _94, move _96);
        switchInt(move _93) -> [0: bb61, otherwise: bb58];
    }

    bb58: {
        _97 = BackendStatus::StateLimit;
        _99 = &_8;
        _98 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _99) -> [return: bb59, unwind unreachable];
    }

    bb59: {
        _100 = copy _19;
        _0 = analysis::stopped_result(move _97, move _98, move _100, copy _3) -> [return: bb60, unwind unreachable];
    }

    bb60: {
        drop(_83) -> [return: bb70, unwind unreachable];
    }

    bb61: {
        _102 = &_8;
        _101 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _102) -> [return: bb62, unwind unreachable];
    }

    bb62: {
        _104 = &mut _8;
        _106 = move _83;
        _108 = (copy _23, copy _72);
        _107 = std::option::Option::<(usize, char)>::Some(move _108);
        _105 = analysis::SearchNode::<SubsetKey> { key: move _106, parent: move _107 };
        _103 = Vec::<analysis::SearchNode<SubsetKey>>::push(move _104, move _105) -> [return: bb63, unwind unreachable];
    }

    bb63: {
        _110 = &mut _17;
        _109 = VecDeque::<usize>::push_back(move _110, copy _101) -> [return: bb39, unwind unreachable];
    }

    bb64: {
        drop(_58) -> [return: bb10, unwind unreachable];
    }

    bb65: {
        _111 = BackendStatus::Exhausted;
        _113 = &_8;
        _112 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _113) -> [return: bb66, unwind unreachable];
    }

    bb66: {
        _114 = copy _19;
        _0 = analysis::stopped_result(move _111, move _112, move _114, copy _3) -> [return: bb67, unwind unreachable];
    }

    bb67: {
        drop(_17) -> [return: bb68, unwind unreachable];
    }

    bb68: {
        drop(_14) -> [return: bb69, unwind unreachable];
    }

    bb69: {
        drop(_8) -> [return: bb75, unwind unreachable];
    }

    bb70: {
        drop(_68) -> [return: bb71, unwind unreachable];
    }

    bb71: {
        drop(_58) -> [return: bb72, unwind unreachable];
    }

    bb72: {
        drop(_17) -> [return: bb73, unwind unreachable];
    }

    bb73: {
        drop(_14) -> [return: bb74, unwind unreachable];
    }

    bb74: {
        drop(_8) -> [return: bb75, unwind unreachable];
    }

    bb75: {
        return;
    }

    bb76: {
        _121 = copy _115 as *const () (PtrToPtr);
        _122 = copy _121 as usize (Transmute);
        _123 = Ne(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _124 = Eq(copy _122, const 0_usize);
        _125 = BitAnd(copy _124, copy _123);
        _126 = Not(copy _125);
        assert(copy _126, "null pointer dereference occurred") -> [success: bb77, unwind unreachable];
    }

    bb77: {
        (((*_115).1: std::mem::ManuallyDrop<[analysis::SearchNode<analysis::SubsetKey>; 1]>).0: [analysis::SearchNode<analysis::SubsetKey>; 1]) = [move _10];
        _8 = std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<SubsetKey>, 1>(copy _9) -> [return: bb6, unwind unreachable];
    }
}
"####⟩

def product : Body :=
  ⟨"analysis::search_product",
   "fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {", 13240, r####"fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {
    debug query => _1;
    debug left => _2;
    debug right => _3;
    debug config => _4;
    let mut _0: analysis::BackendResult;
    let _5: std::time::Instant;
    let mut _7: u64;
    let mut _9: std::vec::Vec<usize>;
    let mut _10: std::vec::Vec<usize>;
    let mut _12: std::boxed::Box<std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>>;
    let mut _13: analysis::SearchNode<analysis::ProductKey>;
    let mut _14: analysis::ProductKey;
    let mut _15: &analysis::ProductKey;
    let mut _16: std::option::Option<(usize, char)>;
    let _18: bool;
    let mut _19: &mut std::collections::HashSet<analysis::ProductKey>;
    let mut _21: [usize; 1];
    let mut _23: std::option::Option<usize>;
    let mut _24: &mut std::collections::VecDeque<usize>;
    let mut _25: isize;
    let mut _27: bool;
    let mut _28: &std::time::Duration;
    let _29: std::time::Duration;
    let mut _30: &std::time::Instant;
    let mut _31: &std::time::Duration;
    let mut _32: analysis::BackendStatus;
    let mut _33: usize;
    let mut _34: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _35: usize;
    let _37: &[usize];
    let _38: &std::vec::Vec<usize>;
    let _39: &analysis::SearchNode<analysis::ProductKey>;
    let mut _40: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let _42: &[usize];
    let _43: &std::vec::Vec<usize>;
    let _44: &analysis::SearchNode<analysis::ProductKey>;
    let mut _45: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _46: std::option::Option<&str>;
    let mut _47: isize;
    let mut _50: &std::time::Duration;
    let _51: std::time::Duration;
    let mut _52: &std::time::Instant;
    let _55: &[analysis::SearchNode<analysis::ProductKey>];
    let _56: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _58: &std::time::Duration;
    let _59: std::time::Duration;
    let mut _60: &std::time::Instant;
    let mut _61: analysis::BackendStatus;
    let mut _62: std::option::Option<std::string::String>;
    let mut _63: std::option::Option<std::string::String>;
    let mut _64: std::string::String;
    let mut _65: usize;
    let mut _66: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _67: usize;
    let mut _69: std::iter::Chain<std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>, std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>;
    let mut _70: std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>;
    let _71: &[usize];
    let _72: &std::vec::Vec<usize>;
    let _73: &analysis::SearchNode<analysis::ProductKey>;
    let mut _74: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _75: std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>;
    let _76: &[usize];
    let _77: &std::vec::Vec<usize>;
    let _78: &analysis::SearchNode<analysis::ProductKey>;
    let mut _79: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let _81: &[&charset::CharSet];
    let _82: &std::vec::Vec<&charset::CharSet>;
    let mut _83: std::vec::IntoIter<char>;
    let mut _85: std::option::Option<char>;
    let mut _86: &mut std::vec::IntoIter<char>;
    let mut _87: isize;
    let mut _89: bool;
    let mut _90: &std::time::Duration;
    let _91: std::time::Duration;
    let mut _92: &std::time::Instant;
    let mut _93: &std::time::Duration;
    let mut _94: analysis::BackendStatus;
    let mut _95: usize;
    let mut _96: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _97: usize;
    let mut _98: (usize, bool);
    let mut _100: std::vec::Vec<usize>;
    let _101: &[usize];
    let _102: &std::vec::Vec<usize>;
    let _103: &analysis::SearchNode<analysis::ProductKey>;
    let mut _104: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _105: std::vec::Vec<usize>;
    let _106: &[usize];
    let _107: &std::vec::Vec<usize>;
    let _108: &analysis::SearchNode<analysis::ProductKey>;
    let mut _109: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _110: bool;
    let mut _111: &mut std::collections::HashSet<analysis::ProductKey>;
    let mut _112: analysis::ProductKey;
    let mut _113: &analysis::ProductKey;
    let mut _114: bool;
    let mut _115: usize;
    let mut _116: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _117: usize;
    let mut _118: analysis::BackendStatus;
    let mut _119: usize;
    let mut _120: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _121: usize;
    let mut _123: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let _124: ();
    let mut _125: &mut std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _126: analysis::SearchNode<analysis::ProductKey>;
    let mut _127: analysis::ProductKey;
    let mut _128: std::option::Option<(usize, char)>;
    let mut _129: (usize, char);
    let _130: ();
    let mut _131: &mut std::collections::VecDeque<usize>;
    let mut _132: analysis::BackendStatus;
    let mut _133: usize;
    let mut _134: &std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
    let mut _135: usize;
    let mut _136: *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>;
    scope 1 {
        debug started => _5;
        let _6: std::time::Duration;
        scope 2 {
            debug deadline => _6;
            let _8: analysis::ProductKey;
            scope 3 {
                debug initial => _8;
                let mut _11: std::vec::Vec<analysis::SearchNode<analysis::ProductKey>>;
                let mut _137: *const ();
                let mut _138: usize;
                let mut _139: usize;
                let mut _140: usize;
                let mut _141: bool;
                let mut _142: *const ();
                let mut _143: usize;
                let mut _144: bool;
                let mut _145: bool;
                let mut _146: bool;
                let mut _147: bool;
                scope 4 {
                    debug nodes => _11;
                    let mut _17: std::collections::HashSet<analysis::ProductKey>;
                    scope 5 {
                        debug visited => _17;
                        let mut _20: std::collections::VecDeque<usize>;
                        scope 6 {
                            debug queue => _20;
                            let mut _22: usize;
                            scope 7 {
                                debug generated_transitions => _22;
                                scope 8 {
                                    debug node_id => _26;
                                    let _26: usize;
                                    let _36: bool;
                                    scope 9 {
                                        debug left_accepts => _36;
                                        let _41: bool;
                                        scope 10 {
                                            debug right_accepts => _41;
                                            let _68: std::vec::Vec<&charset::CharSet>;
                                            scope 11 {
                                                debug relation => _48;
                                                let _48: &str;
                                                let _49: u128;
                                                scope 12 {
                                                    debug analysis_ms => _49;
                                                    let _53: std::time::Instant;
                                                    scope 13 {
                                                        debug witness_started => _53;
                                                        let _54: std::string::String;
                                                        scope 14 {
                                                            debug witness => _54;
                                                            let _57: u128;
                                                            scope 15 {
                                                                debug witness_extraction_ms => _57;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                            scope 16 {
                                                debug sets => _68;
                                                let _80: std::vec::Vec<char>;
                                                scope 17 {
                                                    debug representatives => _80;
                                                    let mut _84: std::vec::IntoIter<char>;
                                                    scope 18 {
                                                        debug iter => _84;
                                                        let _88: char;
                                                        scope 19 {
                                                            debug ch => _88;
                                                            let _99: analysis::ProductKey;
                                                            scope 20 {
                                                                debug next => _99;
                                                                let _122: usize;
                                                                scope 21 {
                                                                    debug next_id => _122;
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    bb0: {
        _5 = Instant::now() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _7 = copy ((*_4).2: u64);
        _6 = Duration::from_millis(move _7) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _9 = Nfa::start_subset(copy _2) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _10 = Nfa::start_subset(copy _3) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _8 = analysis::ProductKey { left: move _9, right: move _10 };
        _12 = Box::<[analysis::SearchNode<analysis::ProductKey>; 1]>::new_uninit() -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _15 = &_8;
        _14 = <analysis::ProductKey as Clone>::clone(move _15) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _16 = std::option::Option::<(usize, char)>::None;
        _13 = analysis::SearchNode::<analysis::ProductKey> { key: move _14, parent: move _16 };
        _136 = copy (_12.0: std::ptr::Unique<std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>>) as *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> (BoxDerefTransmute);
        _137 = copy _136 as *const () (PtrToPtr);
        _138 = copy _137 as usize (Transmute);
        _139 = Sub(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _140 = BitAnd(copy _138, copy _139);
        _141 = Eq(copy _140, const 0_usize);
        assert(copy _141, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _138) -> [success: bb88, unwind unreachable];
    }

    bb7: {
        _17 = HashSet::<analysis::ProductKey>::new() -> [return: bb8, unwind unreachable];
    }

    bb8: {
        _19 = &mut _17;
        _18 = HashSet::<analysis::ProductKey>::insert(move _19, copy _8) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _21 = [const 0_usize];
        _20 = <VecDeque<usize> as From<[usize; 1]>>::from(move _21) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _22 = const 0_usize;
        goto -> bb11;
    }

    bb11: {
        _24 = &mut _20;
        _23 = VecDeque::<usize>::pop_front(move _24) -> [return: bb12, unwind unreachable];
    }

    bb12: {
        _25 = discriminant(_23);
        switchInt(move _25) -> [1: bb13, 0: bb77, otherwise: bb50];
    }

    bb13: {
        _26 = copy ((_23 as Some).0: usize);
        _30 = &_5;
        _29 = Instant::elapsed(move _30) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        _28 = &_29;
        _31 = &_6;
        _27 = <Duration as PartialOrd>::ge(move _28, move _31) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        switchInt(move _27) -> [0: bb18, otherwise: bb16];
    }

    bb16: {
        _32 = BackendStatus::Timeout;
        _34 = &_11;
        _33 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _34) -> [return: bb17, unwind unreachable];
    }

    bb17: {
        _35 = copy _22;
        _0 = analysis::stopped_result(move _32, move _33, move _35, copy _5) -> [return: bb84, unwind unreachable];
    }

    bb18: {
        _40 = &_11;
        _39 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _40, copy _26) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        _38 = &(((*_39).0: analysis::ProductKey).0: std::vec::Vec<usize>);
        _37 = <Vec<usize> as Deref>::deref(copy _38) -> [return: bb20, unwind unreachable];
    }

    bb20: {
        _36 = Nfa::is_accepting(copy _2, copy _37) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        _45 = &_11;
        _44 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _45, copy _26) -> [return: bb22, unwind unreachable];
    }

    bb22: {
        _43 = &(((*_44).0: analysis::ProductKey).1: std::vec::Vec<usize>);
        _42 = <Vec<usize> as Deref>::deref(copy _43) -> [return: bb23, unwind unreachable];
    }

    bb23: {
        _41 = Nfa::is_accepting(copy _3, copy _42) -> [return: bb24, unwind unreachable];
    }

    bb24: {
        _46 = analysis::classify_relation(copy _1, copy _36, copy _41) -> [return: bb25, unwind unreachable];
    }

    bb25: {
        _47 = discriminant(_46);
        switchInt(move _47) -> [1: bb26, 0: bb36, otherwise: bb50];
    }

    bb26: {
        _48 = copy ((_46 as Some).0: &str);
        _52 = &_5;
        _51 = Instant::elapsed(move _52) -> [return: bb27, unwind unreachable];
    }

    bb27: {
        _50 = &_51;
        _49 = Duration::as_millis(move _50) -> [return: bb28, unwind unreachable];
    }

    bb28: {
        _53 = Instant::now() -> [return: bb29, unwind unreachable];
    }

    bb29: {
        _56 = &_11;
        _55 = <Vec<analysis::SearchNode<analysis::ProductKey>> as Deref>::deref(copy _56) -> [return: bb30, unwind unreachable];
    }

    bb30: {
        _54 = analysis::reconstruct::<analysis::ProductKey>(copy _55, copy _26) -> [return: bb31, unwind unreachable];
    }

    bb31: {
        _60 = &_53;
        _59 = Instant::elapsed(move _60) -> [return: bb32, unwind unreachable];
    }

    bb32: {
        _58 = &_59;
        _57 = Duration::as_millis(move _58) -> [return: bb33, unwind unreachable];
    }

    bb33: {
        _61 = BackendStatus::Found;
        _62 = std::option::Option::<std::string::String>::Some(copy _54);
        _64 = <str as ToOwned>::to_owned(copy _48) -> [return: bb34, unwind unreachable];
    }

    bb34: {
        _63 = std::option::Option::<std::string::String>::Some(move _64);
        _66 = &_11;
        _65 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _66) -> [return: bb35, unwind unreachable];
    }

    bb35: {
        _67 = copy _22;
        _0 = BackendResult { status: move _61, witness: move _62, relation: move _63, visited_states: move _65, generated_transitions: move _67, analysis_ms: copy _49, witness_extraction_ms: copy _57 };
        goto -> bb84;
    }

    bb36: {
        _74 = &_11;
        _73 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _74, copy _26) -> [return: bb37, unwind unreachable];
    }

    bb37: {
        _72 = &(((*_73).0: analysis::ProductKey).0: std::vec::Vec<usize>);
        _71 = <Vec<usize> as Deref>::deref(copy _72) -> [return: bb38, unwind unreachable];
    }

    bb38: {
        _70 = Nfa::outgoing_sets(copy _2, copy _71) -> [return: bb39, unwind unreachable];
    }

    bb39: {
        _79 = &_11;
        _78 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _79, copy _26) -> [return: bb40, unwind unreachable];
    }

    bb40: {
        _77 = &(((*_78).0: analysis::ProductKey).1: std::vec::Vec<usize>);
        _76 = <Vec<usize> as Deref>::deref(copy _77) -> [return: bb41, unwind unreachable];
    }

    bb41: {
        _75 = Nfa::outgoing_sets(copy _3, copy _76) -> [return: bb42, unwind unreachable];
    }

    bb42: {
        _69 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::chain::<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>(move _70, move _75) -> [return: bb43, unwind unreachable];
    }

    bb43: {
        _68 = <std::iter::Chain<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>, FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>> as Iterator>::collect::<Vec<&CharSet>>(move _69) -> [return: bb44, unwind unreachable];
    }

    bb44: {
        _82 = &_68;
        _81 = <Vec<&CharSet> as Deref>::deref(copy _82) -> [return: bb45, unwind unreachable];
    }

    bb45: {
        _80 = representative_chars::<&CharSet>(copy _81) -> [return: bb46, unwind unreachable];
    }

    bb46: {
        _83 = <Vec<char> as IntoIterator>::into_iter(copy _80) -> [return: bb47, unwind unreachable];
    }

    bb47: {
        _84 = move _83;
        goto -> bb48;
    }

    bb48: {
        _86 = &mut _84;
        _85 = <std::vec::IntoIter<char> as Iterator>::next(copy _86) -> [return: bb49, unwind unreachable];
    }

    bb49: {
        _87 = discriminant(_85);
        switchInt(move _87) -> [0: bb52, 1: bb51, otherwise: bb50];
    }

    bb50: {
        unreachable;
    }

    bb51: {
        _88 = copy ((_85 as Some).0: char);
        _92 = &_5;
        _91 = Instant::elapsed(move _92) -> [return: bb53, unwind unreachable];
    }

    bb52: {
        drop(_84) -> [return: bb76, unwind unreachable];
    }

    bb53: {
        _90 = &_91;
        _93 = &_6;
        _89 = <Duration as PartialOrd>::ge(move _90, move _93) -> [return: bb54, unwind unreachable];
    }

    bb54: {
        switchInt(move _89) -> [0: bb57, otherwise: bb55];
    }

    bb55: {
        _94 = BackendStatus::Timeout;
        _96 = &_11;
        _95 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _96) -> [return: bb56, unwind unreachable];
    }

    bb56: {
        _97 = copy _22;
        _0 = analysis::stopped_result(move _94, move _95, move _97, copy _5) -> [return: bb82, unwind unreachable];
    }

    bb57: {
        _98 = AddWithOverflow(copy _22, const 1_usize);
        assert(!move (_98.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _22, const 1_usize) -> [success: bb58, unwind unreachable];
    }

    bb58: {
        _22 = move (_98.0: usize);
        _104 = &_11;
        _103 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _104, copy _26) -> [return: bb59, unwind unreachable];
    }

    bb59: {
        _102 = &(((*_103).0: analysis::ProductKey).0: std::vec::Vec<usize>);
        _101 = <Vec<usize> as Deref>::deref(copy _102) -> [return: bb60, unwind unreachable];
    }

    bb60: {
        _100 = Nfa::step(copy _2, copy _101, copy _88) -> [return: bb61, unwind unreachable];
    }

    bb61: {
        _109 = &_11;
        _108 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _109, copy _26) -> [return: bb62, unwind unreachable];
    }

    bb62: {
        _107 = &(((*_108).0: analysis::ProductKey).1: std::vec::Vec<usize>);
        _106 = <Vec<usize> as Deref>::deref(copy _107) -> [return: bb63, unwind unreachable];
    }

    bb63: {
        _105 = Nfa::step(copy _3, copy _106, copy _88) -> [return: bb64, unwind unreachable];
    }

    bb64: {
        _99 = analysis::ProductKey { left: move _100, right: move _105 };
        _111 = &mut _17;
        _113 = &_99;
        _112 = <analysis::ProductKey as Clone>::clone(move _113) -> [return: bb65, unwind unreachable];
    }

    bb65: {
        _110 = HashSet::<analysis::ProductKey>::insert(move _111, move _112) -> [return: bb66, unwind unreachable];
    }

    bb66: {
        switchInt(move _110) -> [0: bb68, otherwise: bb67];
    }

    bb67: {
        _116 = &_11;
        _115 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _116) -> [return: bb69, unwind unreachable];
    }

    bb68: {
        drop(_99) -> [return: bb48, unwind unreachable];
    }

    bb69: {
        _117 = copy ((*_4).1: usize);
        _114 = Ge(move _115, move _117);
        switchInt(move _114) -> [0: bb73, otherwise: bb70];
    }

    bb70: {
        _118 = BackendStatus::StateLimit;
        _120 = &_11;
        _119 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _120) -> [return: bb71, unwind unreachable];
    }

    bb71: {
        _121 = copy _22;
        _0 = analysis::stopped_result(move _118, move _119, move _121, copy _5) -> [return: bb72, unwind unreachable];
    }

    bb72: {
        drop(_99) -> [return: bb82, unwind unreachable];
    }

    bb73: {
        _123 = &_11;
        _122 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _123) -> [return: bb74, unwind unreachable];
    }

    bb74: {
        _125 = &mut _11;
        _127 = move _99;
        _129 = (copy _26, copy _88);
        _128 = std::option::Option::<(usize, char)>::Some(move _129);
        _126 = analysis::SearchNode::<analysis::ProductKey> { key: move _127, parent: move _128 };
        _124 = Vec::<analysis::SearchNode<analysis::ProductKey>>::push(move _125, move _126) -> [return: bb75, unwind unreachable];
    }

    bb75: {
        _131 = &mut _20;
        _130 = VecDeque::<usize>::push_back(move _131, copy _122) -> [return: bb48, unwind unreachable];
    }

    bb76: {
        drop(_68) -> [return: bb11, unwind unreachable];
    }

    bb77: {
        _132 = BackendStatus::Exhausted;
        _134 = &_11;
        _133 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _134) -> [return: bb78, unwind unreachable];
    }

    bb78: {
        _135 = copy _22;
        _0 = analysis::stopped_result(move _132, move _133, move _135, copy _5) -> [return: bb79, unwind unreachable];
    }

    bb79: {
        drop(_20) -> [return: bb80, unwind unreachable];
    }

    bb80: {
        drop(_17) -> [return: bb81, unwind unreachable];
    }

    bb81: {
        drop(_11) -> [return: bb87, unwind unreachable];
    }

    bb82: {
        drop(_84) -> [return: bb83, unwind unreachable];
    }

    bb83: {
        drop(_68) -> [return: bb84, unwind unreachable];
    }

    bb84: {
        drop(_20) -> [return: bb85, unwind unreachable];
    }

    bb85: {
        drop(_17) -> [return: bb86, unwind unreachable];
    }

    bb86: {
        drop(_11) -> [return: bb87, unwind unreachable];
    }

    bb87: {
        return;
    }

    bb88: {
        _142 = copy _136 as *const () (PtrToPtr);
        _143 = copy _142 as usize (Transmute);
        _144 = Ne(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _145 = Eq(copy _143, const 0_usize);
        _146 = BitAnd(copy _145, copy _144);
        _147 = Not(copy _146);
        assert(copy _147, "null pointer dereference occurred") -> [success: bb89, unwind unreachable];
    }

    bb89: {
        (((*_136).1: std::mem::ManuallyDrop<[analysis::SearchNode<analysis::ProductKey>; 1]>).0: [analysis::SearchNode<analysis::ProductKey>; 1]) = [move _13];
        _11 = std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<analysis::ProductKey>, 1>(copy _12) -> [return: bb7, unwind unreachable];
    }
}
"####⟩

def stopped_result : Body :=
  ⟨"analysis::stopped_result",
   "fn analysis::stopped_result(_1: BackendStatus, _2: usize, _3: usize, _4: Instant) -> BackendResult {", 14477, r####"fn analysis::stopped_result(_1: BackendStatus, _2: usize, _3: usize, _4: Instant) -> BackendResult {
    debug status => _1;
    debug visited_states => _2;
    debug generated_transitions => _3;
    debug started => _4;
    let mut _0: analysis::BackendResult;
    let mut _5: std::option::Option<std::string::String>;
    let mut _6: std::option::Option<std::string::String>;
    let mut _7: u128;
    let mut _8: &std::time::Duration;
    let _9: std::time::Duration;
    let mut _10: &std::time::Instant;

    bb0: {
        _5 = std::option::Option::<std::string::String>::None;
        _6 = std::option::Option::<std::string::String>::None;
        _10 = &_4;
        _9 = Instant::elapsed(move _10) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _8 = &_9;
        _7 = Duration::as_millis(move _8) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _0 = BackendResult { status: copy _1, witness: move _5, relation: move _6, visited_states: copy _2, generated_transitions: copy _3, analysis_ms: move _7, witness_extraction_ms: const 0_u128 };
        return;
    }
}
"####⟩

def classify_relation : Body :=
  ⟨"analysis::classify_relation",
   "fn analysis::classify_relation(_1: Query, _2: bool, _3: bool) -> std::option::Option<&str> {", 14508, r####"fn analysis::classify_relation(_1: Query, _2: bool, _3: bool) -> std::option::Option<&str> {
    debug query => _1;
    debug left_accepts => _2;
    debug right_accepts => _3;
    let mut _0: std::option::Option<&str>;
    let mut _4: isize;
    let mut _5: &str;
    let mut _6: &str;
    let mut _7: &str;
    let mut _8: &str;

    bb0: {
        _4 = discriminant(_1);
        switchInt(move _4) -> [1: bb5, 2: bb4, 3: bb3, otherwise: bb1];
    }

    bb1: {
        _0 = std::option::Option::<&str>::None;
        goto -> bb14;
    }

    bb2: {
        switchInt(copy _2) -> [0: bb12, otherwise: bb1];
    }

    bb3: {
        switchInt(copy _2) -> [0: bb2, otherwise: bb10];
    }

    bb4: {
        switchInt(copy _2) -> [0: bb1, otherwise: bb8];
    }

    bb5: {
        switchInt(copy _2) -> [0: bb1, otherwise: bb6];
    }

    bb6: {
        switchInt(copy _3) -> [0: bb1, otherwise: bb7];
    }

    bb7: {
        _5 = const report::relation::IN_BOTH;
        _0 = std::option::Option::<&str>::Some(move _5);
        goto -> bb14;
    }

    bb8: {
        switchInt(copy _3) -> [0: bb9, otherwise: bb1];
    }

    bb9: {
        _6 = const report::relation::LEFT_ONLY;
        _0 = std::option::Option::<&str>::Some(move _6);
        goto -> bb14;
    }

    bb10: {
        switchInt(copy _3) -> [0: bb11, otherwise: bb2];
    }

    bb11: {
        _7 = const report::relation::LEFT_ONLY;
        _0 = std::option::Option::<&str>::Some(move _7);
        goto -> bb14;
    }

    bb12: {
        switchInt(copy _3) -> [0: bb1, otherwise: bb13];
    }

    bb13: {
        _8 = const report::relation::RIGHT_ONLY;
        _0 = std::option::Option::<&str>::Some(move _8);
        goto -> bb14;
    }

    bb14: {
        return;
    }
}
"####⟩

def reconstruct : Body :=
  ⟨"analysis::reconstruct",
   "fn analysis::reconstruct(_1: &[analysis::SearchNode<K>], _2: usize) -> std::string::String {", 14590, r####"fn analysis::reconstruct(_1: &[analysis::SearchNode<K>], _2: usize) -> std::string::String {
    debug nodes => _1;
    debug node_id => _2;
    let mut _0: std::string::String;
    let mut _3: std::vec::Vec<char>;
    let _4: usize;
    let mut _5: usize;
    let mut _6: bool;
    let mut _7: isize;
    let _10: ();
    let mut _11: &mut std::vec::Vec<char>;
    let _12: ();
    let mut _13: &mut [char];
    let mut _14: &mut std::vec::Vec<char>;
    let mut _15: std::vec::IntoIter<char>;
    let mut _16: std::vec::Vec<char>;
    scope 1 {
        debug reversed => _3;
        scope 2 {
            debug parent => _8;
            debug ch => _9;
            let _8: usize;
            let _9: char;
        }
    }

    bb0: {
        _3 = Vec::<char>::new() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = copy _2;
        _5 = PtrMetadata(copy _1);
        _6 = Lt(copy _4, copy _5);
        assert(move _6, "index out of bounds: the length is {} but the index is {}", move _5, copy _4) -> [success: bb2, unwind unreachable];
    }

    bb2: {
        _7 = discriminant(((*_1)[_4].1: std::option::Option<(usize, char)>));
        switchInt(move _7) -> [1: bb3, 0: bb5, otherwise: bb10];
    }

    bb3: {
        _8 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).0: usize);
        _9 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).1: char);
        _11 = &mut _3;
        _10 = Vec::<char>::push(move _11, copy _9) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _2 = copy _8;
        goto -> bb1;
    }

    bb5: {
        _14 = &mut _3;
        _13 = <Vec<char> as DerefMut>::deref_mut(move _14) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _12 = core::slice::<impl [char]>::reverse(copy _13) -> [return: bb7, unwind unreachable];
    }

    bb7: {
        _16 = move _3;
        _15 = <Vec<char> as IntoIterator>::into_iter(move _16) -> [return: bb8, unwind unreachable];
    }

    bb8: {
        _0 = <std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>(move _15) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        return;
    }

    bb10: {
        unreachable;
    }
}
"####⟩

def representative_chars : Body :=
  ⟨"representative_chars",
   "fn representative_chars(_1: &[T]) -> Vec<char> {", 31687, r####"fn representative_chars(_1: &[T]) -> Vec<char> {
    debug sets => _1;
    let mut _0: std::vec::Vec<char>;
    let mut _2: std::iter::Filter<std::iter::FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {std::char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}>;
    let mut _3: std::iter::FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {std::char::methods::<impl char>::from_u32}>;
    let mut _4: std::vec::IntoIter<u32>;
    let mut _5: std::vec::Vec<u32>;
    let mut _6: {closure@src/charset.rs:316:17: 316:21};

    bb0: {
        _5 = alphabet_boundaries::<T>(copy _1) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = <Vec<u32> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _3 = <std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>(move _4, char::methods::<impl char>::from_u32) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _6 = {closure@src/charset.rs:316:17: 316:21} { sets: copy _1 };
        _2 = <FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>(move _3, move _6) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _0 = <Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>(move _2) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        return;
    }
}
"####⟩

def alphabet_boundaries : Body :=
  ⟨"alphabet_boundaries",
   "fn alphabet_boundaries(_1: &[T]) -> Vec<u32> {", 31508, r####"fn alphabet_boundaries(_1: &[T]) -> Vec<u32> {
    debug sets => _1;
    let mut _0: std::vec::Vec<u32>;
    let mut _2: std::vec::Vec<u32>;
    let mut _3: std::boxed::Box<std::mem::MaybeUninit<[u32; 2]>>;
    let mut _4: std::slice::Iter<'_, T>;
    let mut _6: std::option::Option<&T>;
    let mut _7: &mut std::slice::Iter<'_, T>;
    let mut _8: isize;
    let mut _10: std::slice::Iter<'_, charset::Interval>;
    let mut _11: &[charset::Interval];
    let _12: &charset::CharSet;
    let mut _14: std::option::Option<&charset::Interval>;
    let mut _15: &mut std::slice::Iter<'_, charset::Interval>;
    let mut _16: isize;
    let _18: ();
    let mut _19: &mut std::vec::Vec<u32>;
    let mut _20: u32;
    let _21: ();
    let mut _22: &mut std::vec::Vec<u32>;
    let mut _23: u32;
    let mut _24: u32;
    let mut _25: (u32, bool);
    let _26: ();
    let mut _27: &mut [u32];
    let mut _28: &mut std::vec::Vec<u32>;
    let _29: ();
    let mut _30: &mut std::vec::Vec<u32>;
    let mut _31: *const std::mem::MaybeUninit<[u32; 2]>;
    let mut _32: *const ();
    let mut _33: usize;
    let mut _34: usize;
    let mut _35: usize;
    let mut _36: bool;
    let mut _37: *const ();
    let mut _38: usize;
    let mut _39: bool;
    let mut _40: bool;
    let mut _41: bool;
    let mut _42: bool;
    scope 1 {
        debug boundaries => _2;
        let mut _5: std::slice::Iter<'_, T>;
        scope 2 {
            debug iter => _5;
            let _9: &T;
            scope 3 {
                debug set => _9;
                let mut _13: std::slice::Iter<'_, charset::Interval>;
                scope 4 {
                    debug iter => _13;
                    let _17: &charset::Interval;
                    scope 5 {
                        debug interval => _17;
                    }
                }
            }
        }
    }

    bb0: {
        _3 = Box::<[u32; 2]>::new_uninit() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _31 = copy (_3.0: std::ptr::Unique<std::mem::MaybeUninit<[u32; 2]>>) as *const std::mem::MaybeUninit<[u32; 2]> (BoxDerefTransmute);
        _32 = copy _31 as *const () (PtrToPtr);
        _33 = copy _32 as usize (Transmute);
        _34 = Sub(const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _35 = BitAnd(copy _33, copy _34);
        _36 = Eq(copy _35, const 0_usize);
        assert(copy _36, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _33) -> [success: bb20, unwind unreachable];
    }

    bb2: {
        _4 = <&[T] as IntoIterator>::into_iter(copy _1) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _5 = move _4;
        goto -> bb4;
    }

    bb4: {
        _7 = &mut _5;
        _6 = <std::slice::Iter<'_, T> as Iterator>::next(copy _7) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _8 = discriminant(_6);
        switchInt(move _8) -> [0: bb8, 1: bb7, otherwise: bb6];
    }

    bb6: {
        unreachable;
    }

    bb7: {
        _9 = copy ((_6 as Some).0: &T);
        _12 = <T as Borrow<CharSet>>::borrow(copy _9) -> [return: bb9, unwind unreachable];
    }

    bb8: {
        _28 = &mut _2;
        _27 = <Vec<u32> as DerefMut>::deref_mut(move _28) -> [return: bb17, unwind unreachable];
    }

    bb9: {
        _11 = CharSet::intervals(copy _12) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _10 = <&[Interval] as IntoIterator>::into_iter(move _11) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _13 = move _10;
        goto -> bb12;
    }

    bb12: {
        _15 = &mut _13;
        _14 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _15) -> [return: bb13, unwind unreachable];
    }

    bb13: {
        _16 = discriminant(_14);
        switchInt(move _16) -> [0: bb4, 1: bb14, otherwise: bb6];
    }

    bb14: {
        _17 = copy ((_14 as Some).0: &charset::Interval);
        _19 = &mut _2;
        _20 = copy ((*_17).0: u32);
        _18 = Vec::<u32>::push(move _19, move _20) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _22 = &mut _2;
        _24 = copy ((*_17).1: u32);
        _25 = AddWithOverflow(copy _24, const 1_u32);
        assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", move _24, const 1_u32) -> [success: bb16, unwind unreachable];
    }

    bb16: {
        _23 = move (_25.0: u32);
        _21 = Vec::<u32>::push(move _22, move _23) -> [return: bb12, unwind unreachable];
    }

    bb17: {
        _26 = core::slice::<impl [u32]>::sort_unstable(copy _27) -> [return: bb18, unwind unreachable];
    }

    bb18: {
        _30 = &mut _2;
        _29 = Vec::<u32>::dedup(move _30) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        _0 = move _2;
        return;
    }

    bb20: {
        _37 = copy _31 as *const () (PtrToPtr);
        _38 = copy _37 as usize (Transmute);
        _39 = Ne(const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _40 = Eq(copy _38, const 0_usize);
        _41 = BitAnd(copy _40, copy _39);
        _42 = Not(copy _41);
        assert(copy _42, "null pointer dereference occurred") -> [success: bb21, unwind unreachable];
    }

    bb21: {
        (((*_31).1: std::mem::ManuallyDrop<[u32; 2]>).0: [u32; 2]) = [const 55296_u32, const 57344_u32];
        _2 = std::boxed::box_assume_init_into_vec_unsafe::<u32, 2>(copy _3) -> [return: bb2, unwind unreachable];
    }
}
"####⟩

def intervals : Body :=
  ⟨"charset::<impl at src/charset.rs:26:1: 26:13>::intervals",
   "fn charset::<impl at src/charset.rs:26:1: 26:13>::intervals(_1: &CharSet) -> &[Interval] {", 29936, r####"fn charset::<impl at src/charset.rs:26:1: 26:13>::intervals(_1: &CharSet) -> &[Interval] {
    debug self => _1;
    let mut _0: &[charset::Interval];
    let _2: &std::vec::Vec<charset::Interval>;

    bb0: {
        _2 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _0 = <Vec<Interval> as Deref>::deref(copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"####⟩

def contains : Body :=
  ⟨"charset::<impl at src/charset.rs:26:1: 26:13>::contains",
   "fn charset::<impl at src/charset.rs:26:1: 26:13>::contains(_1: &CharSet, _2: char) -> bool {", 29951, r####"fn charset::<impl at src/charset.rs:26:1: 26:13>::contains(_1: &CharSet, _2: char) -> bool {
    debug self => _1;
    debug ch => _2;
    let mut _0: bool;
    let _3: u32;
    let _5: &[charset::Interval];
    let mut _6: &std::vec::Vec<charset::Interval>;
    let mut _7: {closure@src/charset.rs:104:30: 104:40};
    let mut _8: &u32;
    let mut _9: bool;
    let mut _10: u32;
    let mut _11: &charset::Interval;
    let mut _12: &std::vec::Vec<charset::Interval>;
    let mut _13: usize;
    let mut _14: (usize, bool);
    scope 1 {
        debug value => _3;
        let _4: usize;
        scope 2 {
            debug insertion => _4;
        }
    }

    bb0: {
        _3 = copy _2 as u32 (IntToInt);
        _6 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _5 = <Vec<Interval> as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _8 = &_3;
        _7 = {closure@src/charset.rs:104:30: 104:40} { value: move _8 };
        _4 = core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>(copy _5, move _7) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _9 = Gt(copy _4, const 0_usize);
        switchInt(move _9) -> [0: bb4, otherwise: bb3];
    }

    bb3: {
        _12 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _14 = SubWithOverflow(copy _4, const 1_usize);
        assert(!move (_14.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _4, const 1_usize) -> [success: bb5, unwind unreachable];
    }

    bb4: {
        _0 = const false;
        goto -> bb7;
    }

    bb5: {
        _13 = move (_14.0: usize);
        _11 = <Vec<Interval> as std::ops::Index<usize>>::index(move _12, move _13) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _10 = copy ((*_11).1: u32);
        _0 = Ge(move _10, copy _3);
        goto -> bb7;
    }

    bb7: {
        return;
    }
}
"####⟩

def ProductKeyEq_eq : Body :=
  ⟨"analysis::<impl at src/analysis.rs:61:34: 61:43>::eq",
   "fn analysis::<impl at src/analysis.rs:61:34: 61:43>::eq(_1: &analysis::ProductKey, _2: &analysis::ProductKey) -> bool {", 6022, r####"fn analysis::<impl at src/analysis.rs:61:34: 61:43>::eq(_1: &analysis::ProductKey, _2: &analysis::ProductKey) -> bool {
    debug self => _1;
    debug other => _2;
    let mut _0: bool;
    let mut _3: bool;
    let mut _4: &std::vec::Vec<usize>;
    let mut _5: &std::vec::Vec<usize>;
    let mut _6: &std::vec::Vec<usize>;
    let mut _7: &std::vec::Vec<usize>;

    bb0: {
        _4 = &((*_1).0: std::vec::Vec<usize>);
        _5 = &((*_2).0: std::vec::Vec<usize>);
        _3 = <Vec<usize> as PartialEq>::eq(move _4, move _5) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _6 = &((*_1).1: std::vec::Vec<usize>);
        _7 = &((*_2).1: std::vec::Vec<usize>);
        _0 = <Vec<usize> as PartialEq>::eq(move _6, move _7) -> [return: bb4, unwind unreachable];
    }

    bb3: {
        _0 = const false;
        goto -> bb4;
    }

    bb4: {
        return;
    }
}
"####⟩

def ProductKeyHash_hash : Body :=
  ⟨"analysis::<impl at src/analysis.rs:61:28: 61:32>::hash",
   "fn analysis::<impl at src/analysis.rs:61:28: 61:32>::hash(_1: &analysis::ProductKey, _2: &mut __H) -> () {", 5999, r####"fn analysis::<impl at src/analysis.rs:61:28: 61:32>::hash(_1: &analysis::ProductKey, _2: &mut __H) -> () {
    debug self => _1;
    debug state => _2;
    let mut _0: ();
    let _3: ();
    let _4: &std::vec::Vec<usize>;
    let _5: &std::vec::Vec<usize>;

    bb0: {
        _4 = &((*_1).0: std::vec::Vec<usize>);
        _3 = <Vec<usize> as Hash>::hash::<__H>(copy _4, copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = &((*_1).1: std::vec::Vec<usize>);
        _0 = <Vec<usize> as Hash>::hash::<__H>(copy _5, copy _2) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"####⟩

def ProductKeyClone_clone : Body :=
  ⟨"analysis::<impl at src/analysis.rs:61:10: 61:15>::clone",
   "fn analysis::<impl at src/analysis.rs:61:10: 61:15>::clone(_1: &analysis::ProductKey) -> analysis::ProductKey {", 5920, r####"fn analysis::<impl at src/analysis.rs:61:10: 61:15>::clone(_1: &analysis::ProductKey) -> analysis::ProductKey {
    debug self => _1;
    let mut _0: analysis::ProductKey;
    let mut _2: std::vec::Vec<usize>;
    let _3: &std::vec::Vec<usize>;
    let mut _4: std::vec::Vec<usize>;
    let _5: &std::vec::Vec<usize>;

    bb0: {
        _3 = &((*_1).0: std::vec::Vec<usize>);
        _2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = &((*_1).1: std::vec::Vec<usize>);
        _4 = <Vec<usize> as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _0 = analysis::ProductKey { left: move _2, right: move _4 };
        return;
    }
}
"####⟩

def SubsetKeyEq_eq : Body :=
  ⟨"analysis::<impl at src/analysis.rs:67:34: 67:43>::eq",
   "fn analysis::<impl at src/analysis.rs:67:34: 67:43>::eq(_1: &SubsetKey, _2: &SubsetKey) -> bool {", 6128, r####"fn analysis::<impl at src/analysis.rs:67:34: 67:43>::eq(_1: &SubsetKey, _2: &SubsetKey) -> bool {
    debug self => _1;
    debug other => _2;
    let mut _0: bool;
    let mut _3: &std::vec::Vec<usize>;
    let mut _4: &std::vec::Vec<usize>;

    bb0: {
        _3 = &((*_1).0: std::vec::Vec<usize>);
        _4 = &((*_2).0: std::vec::Vec<usize>);
        _0 = <Vec<usize> as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"####⟩

def SubsetKeyHash_hash : Body :=
  ⟨"analysis::<impl at src/analysis.rs:67:28: 67:32>::hash",
   "fn analysis::<impl at src/analysis.rs:67:28: 67:32>::hash(_1: &SubsetKey, _2: &mut __H) -> () {", 6112, r####"fn analysis::<impl at src/analysis.rs:67:28: 67:32>::hash(_1: &SubsetKey, _2: &mut __H) -> () {
    debug self => _1;
    debug state => _2;
    let mut _0: ();
    let _3: &std::vec::Vec<usize>;

    bb0: {
        _3 = &((*_1).0: std::vec::Vec<usize>);
        _0 = <Vec<usize> as Hash>::hash::<__H>(copy _3, copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"####⟩

def SubsetKeyClone_clone : Body :=
  ⟨"analysis::<impl at src/analysis.rs:67:10: 67:15>::clone",
   "fn analysis::<impl at src/analysis.rs:67:10: 67:15>::clone(_1: &SubsetKey) -> SubsetKey {", 6058, r####"fn analysis::<impl at src/analysis.rs:67:10: 67:15>::clone(_1: &SubsetKey) -> SubsetKey {
    debug self => _1;
    let mut _0: analysis::SubsetKey;
    let mut _2: std::vec::Vec<usize>;
    let _3: &std::vec::Vec<usize>;

    bb0: {
        _3 = &((*_1).0: std::vec::Vec<usize>);
        _2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _0 = SubsetKey(move _2);
        return;
    }
}
"####⟩

def representativeFilter : Body :=
  ⟨"representative_chars::{closure#0}",
   "fn representative_chars::{closure#0}(_1: &mut {closure@src/charset.rs:316:17: 316:21}, _2: &char) -> bool {", 31722, r####"fn representative_chars::{closure#0}(_1: &mut {closure@src/charset.rs:316:17: 316:21}, _2: &char) -> bool {
    debug ch => _2;
    debug sets => (*((*_1).0: &[T]));
    let mut _0: bool;
    let mut _3: &mut std::slice::Iter<'_, T>;
    let mut _4: std::slice::Iter<'_, T>;
    let mut _5: {closure@src/charset.rs:316:38: 316:43};
    let mut _6: &[T];

    bb0: {
        _6 = no_retag copy ((*_1).0: &[T]);
        _4 = core::slice::<impl [T]>::iter(copy _6) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _3 = &mut _4;
        _5 = {closure@src/charset.rs:316:38: 316:43} { ch: copy _2 };
        _0 = <std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>(move _3, move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"####⟩

def representativeContains : Body :=
  ⟨"representative_chars::{closure#0}::{closure#0}",
   "fn representative_chars::{closure#0}::{closure#0}(_1: &mut {closure@src/charset.rs:316:38: 316:43}, _2: &T) -> bool {", 31747, r####"fn representative_chars::{closure#0}::{closure#0}(_1: &mut {closure@src/charset.rs:316:38: 316:43}, _2: &T) -> bool {
    debug set => _2;
    debug ch => (*((*_1).0: &char));
    let mut _0: bool;
    let _3: &charset::CharSet;
    let mut _4: char;
    let mut _5: &char;

    bb0: {
        _3 = <T as Borrow<CharSet>>::borrow(copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = no_retag copy ((*_1).0: &char);
        _4 = copy (*_5);
        _0 = CharSet::contains(copy _3, move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"####⟩

def start_subset : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::start_subset",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::start_subset(_1: &Nfa) -> Vec<usize> {", 51490, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::start_subset(_1: &Nfa) -> Vec<usize> {
    debug self => _1;
    let mut _0: std::vec::Vec<usize>;
    let mut _2: [usize; 1];
    let mut _3: usize;

    bb0: {
        _3 = copy ((*_1).1: usize);
        _2 = [move _3];
        _0 = Nfa::epsilon_closure::<[usize; 1]>(copy _1, move _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"####⟩

def step : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::step",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::step(_1: &Nfa, _2: &[usize], _3: char) -> Vec<usize> {", 51507, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::step(_1: &Nfa, _2: &[usize], _3: char) -> Vec<usize> {
    debug self => _1;
    debug subset => _2;
    debug ch => _3;
    let mut _0: std::vec::Vec<usize>;
    let mut _4: std::vec::Vec<bool>;
    let mut _5: usize;
    let mut _6: &std::vec::Vec<nfa::State>;
    let mut _8: std::slice::Iter<'_, usize>;
    let mut _10: std::option::Option<&usize>;
    let mut _11: &mut std::slice::Iter<'_, usize>;
    let mut _12: isize;
    let mut _14: std::slice::Iter<'_, nfa::Transition>;
    let mut _15: &std::vec::Vec<nfa::Transition>;
    let _16: &nfa::State;
    let mut _17: &std::vec::Vec<nfa::State>;
    let mut _18: usize;
    let mut _20: std::option::Option<&nfa::Transition>;
    let mut _21: &mut std::slice::Iter<'_, nfa::Transition>;
    let mut _22: isize;
    let mut _24: bool;
    let mut _25: &charset::CharSet;
    let mut _26: bool;
    let mut _27: &bool;
    let mut _28: &std::vec::Vec<bool>;
    let mut _29: usize;
    let mut _30: &mut bool;
    let mut _31: &mut std::vec::Vec<bool>;
    let mut _32: usize;
    let _33: ();
    let mut _34: &mut std::vec::Vec<usize>;
    let mut _35: usize;
    let mut _36: std::vec::Vec<usize>;
    scope 1 {
        debug seen => _4;
        let mut _7: std::vec::Vec<usize>;
        scope 2 {
            debug targets => _7;
            let mut _9: std::slice::Iter<'_, usize>;
            scope 3 {
                debug iter => _9;
                let _13: &usize;
                scope 4 {
                    debug state_id => _13;
                    let mut _19: std::slice::Iter<'_, nfa::Transition>;
                    scope 5 {
                        debug iter => _19;
                        let _23: &nfa::Transition;
                        scope 6 {
                            debug transition => _23;
                        }
                    }
                }
            }
        }
    }

    bb0: {
        _6 = &((*_1).0: std::vec::Vec<nfa::State>);
        _5 = Vec::<State>::len(move _6) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = std::vec::from_elem::<bool>(const false, move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _7 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _8 = <&[usize] as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _9 = move _8;
        goto -> bb5;
    }

    bb5: {
        _11 = &mut _9;
        _10 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _11) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _12 = discriminant(_10);
        switchInt(move _12) -> [0: bb9, 1: bb8, otherwise: bb7];
    }

    bb7: {
        unreachable;
    }

    bb8: {
        _13 = copy ((_10 as Some).0: &usize);
        _17 = &((*_1).0: std::vec::Vec<nfa::State>);
        _18 = copy (*_13);
        _16 = <Vec<State> as std::ops::Index<usize>>::index(move _17, move _18) -> [return: bb10, unwind unreachable];
    }

    bb9: {
        _36 = move _7;
        _0 = Nfa::epsilon_closure::<Vec<usize>>(copy _1, move _36) -> [return: bb20, unwind unreachable];
    }

    bb10: {
        _15 = &((*_16).1: std::vec::Vec<nfa::Transition>);
        _14 = <&Vec<Transition> as IntoIterator>::into_iter(move _15) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _19 = move _14;
        goto -> bb12;
    }

    bb12: {
        _21 = &mut _19;
        _20 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _21) -> [return: bb13, unwind unreachable];
    }

    bb13: {
        _22 = discriminant(_20);
        switchInt(move _22) -> [0: bb5, 1: bb14, otherwise: bb7];
    }

    bb14: {
        _23 = copy ((_20 as Some).0: &nfa::Transition);
        _25 = &((*_23).0: charset::CharSet);
        _24 = CharSet::contains(move _25, copy _3) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        switchInt(move _24) -> [0: bb12, otherwise: bb16];
    }

    bb16: {
        _28 = &_4;
        _29 = copy ((*_23).1: usize);
        _27 = <Vec<bool> as std::ops::Index<usize>>::index(move _28, move _29) -> [return: bb17, unwind unreachable];
    }

    bb17: {
        _26 = copy (*_27);
        switchInt(move _26) -> [0: bb18, otherwise: bb12];
    }

    bb18: {
        _31 = &mut _4;
        _32 = copy ((*_23).1: usize);
        _30 = <Vec<bool> as IndexMut<usize>>::index_mut(move _31, move _32) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        (*_30) = const true;
        _34 = &mut _7;
        _35 = copy ((*_23).1: usize);
        _33 = Vec::<usize>::push(move _34, move _35) -> [return: bb12, unwind unreachable];
    }

    bb20: {
        drop(_4) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        return;
    }
}
"####⟩

def outgoing_sets : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets(_1: &Nfa, _2: &[usize]) -> FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> {", 51764, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets(_1: &Nfa, _2: &[usize]) -> FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> {
    debug self => _1;
    debug subset => _2;
    let mut _0: std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>;
    let mut _3: std::slice::Iter<'_, usize>;
    let mut _4: {closure@src/nfa.rs:99:32: 99:47};

    bb0: {
        _3 = core::slice::<impl [usize]>::iter(copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = {closure@src/nfa.rs:99:32: 99:47} { self: copy _1 };
        _0 = <std::slice::Iter<'_, usize> as Iterator>::flat_map::<std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>(move _3, move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"####⟩

def outgoingStates : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}(_1: &mut {closure@src/nfa.rs:99:32: 99:47}, _2: &usize) -> std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}> {", 51785, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}(_1: &mut {closure@src/nfa.rs:99:32: 99:47}, _2: &usize) -> std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}> {
    debug state_id => _2;
    debug self => ((*_1).0: &nfa::Nfa);
    let mut _0: std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>;
    let mut _3: std::slice::Iter<'_, nfa::Transition>;
    let _4: &[nfa::Transition];
    let mut _5: &std::vec::Vec<nfa::Transition>;
    let _6: &nfa::State;
    let mut _7: &std::vec::Vec<nfa::State>;
    let mut _8: usize;
    let mut _9: &nfa::Nfa;

    bb0: {
        _9 = no_retag copy ((*_1).0: &nfa::Nfa);
        _7 = &((*_9).0: std::vec::Vec<nfa::State>);
        _8 = copy (*_2);
        _6 = <Vec<State> as std::ops::Index<usize>>::index(move _7, move _8) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = &((*_6).1: std::vec::Vec<nfa::Transition>);
        _4 = <Vec<Transition> as Deref>::deref(move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _3 = core::slice::<impl [Transition]>::iter(copy _4) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _0 = <std::slice::Iter<'_, Transition> as Iterator>::map::<&CharSet, {closure@src/nfa.rs:103:22: 103:34}>(move _3, const ZeroSized: {closure@src/nfa.rs:103:22: 103:34}) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        return;
    }
}
"####⟩

def outgoingTransitions : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}(_1: &mut {closure@src/nfa.rs:103:22: 103:34}, _2: &Transition) -> &CharSet {", 51822, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}(_1: &mut {closure@src/nfa.rs:103:22: 103:34}, _2: &Transition) -> &CharSet {
    debug transition => _2;
    let mut _0: &charset::CharSet;

    bb0: {
        _0 = &((*_2).0: charset::CharSet);
        return;
    }
}
"####⟩

def is_accepting : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting(_1: &Nfa, _2: &[usize]) -> bool {", 51675, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting(_1: &Nfa, _2: &[usize]) -> bool {
    debug self => _1;
    debug subset => _2;
    let mut _0: bool;
    let mut _3: bool;
    let mut _4: &mut std::slice::Windows<'_, usize>;
    let mut _5: std::slice::Windows<'_, usize>;
    let _6: !;
    let mut _7: std::fmt::Arguments<'_>;
    let mut _8: &std::result::Result<usize, usize>;
    let _9: std::result::Result<usize, usize>;
    let _10: &usize;

    bb0: {
        _5 = core::slice::<impl [usize]>::windows(copy _2, const 2_usize) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = &mut _5;
        _3 = <Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>(move _4, const ZeroSized: {closure@src/nfa.rs:92:35: 92:43}) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        switchInt(move _3) -> [0: bb3, otherwise: bb5];
    }

    bb3: {
        _7 = Arguments::<'_>::from_str(const "NFA subsets must be sorted and duplicate-free") -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _6 = panic_fmt(move _7) -> unwind unreachable;
    }

    bb5: {
        _10 = &((*_1).2: usize);
        _9 = core::slice::<impl [usize]>::binary_search(copy _2, copy _10) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _8 = &_9;
        _0 = Result::<usize, usize>::is_ok(move _8) -> [return: bb7, unwind unreachable];
    }

    bb7: {
        return;
    }
}
"####⟩

def subsetSorted : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}(_1: &mut {closure@src/nfa.rs:92:35: 92:43}, _2: &[usize]) -> bool {", 51730, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}(_1: &mut {closure@src/nfa.rs:92:35: 92:43}, _2: &[usize]) -> bool {
    debug window => _2;
    let mut _0: bool;
    let mut _3: usize;
    let _4: usize;
    let mut _5: usize;
    let mut _6: bool;
    let mut _7: usize;
    let _8: usize;
    let mut _9: usize;
    let mut _10: bool;

    bb0: {
        _4 = const 0_usize;
        _5 = PtrMetadata(copy _2);
        _6 = Lt(copy _4, copy _5);
        assert(move _6, "index out of bounds: the length is {} but the index is {}", move _5, copy _4) -> [success: bb1, unwind unreachable];
    }

    bb1: {
        _3 = copy (*_2)[_4];
        _8 = const 1_usize;
        _9 = PtrMetadata(copy _2);
        _10 = Lt(copy _8, copy _9);
        assert(move _10, "index out of bounds: the length is {} but the index is {}", move _9, copy _8) -> [success: bb2, unwind unreachable];
    }

    bb2: {
        _7 = copy (*_2)[_8];
        _0 = Lt(move _3, move _7);
        return;
    }
}
"####⟩

def epsilon_closure : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure(_1: &Nfa, _2: I) -> Vec<usize> {", 51939, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure(_1: &Nfa, _2: I) -> Vec<usize> {
    debug self => _1;
    debug initial => _2;
    let mut _0: std::vec::Vec<usize>;
    let mut _3: std::vec::Vec<bool>;
    let mut _4: usize;
    let mut _5: &std::vec::Vec<nfa::State>;
    let mut _7: <I as std::iter::IntoIterator>::IntoIter;
    let mut _9: std::option::Option<usize>;
    let mut _10: &mut <I as std::iter::IntoIterator>::IntoIter;
    let mut _11: isize;
    let mut _13: bool;
    let mut _14: &bool;
    let mut _15: &std::vec::Vec<bool>;
    let mut _16: &mut bool;
    let mut _17: &mut std::vec::Vec<bool>;
    let _18: ();
    let mut _19: &mut std::vec::Vec<usize>;
    let mut _20: std::option::Option<usize>;
    let mut _21: &mut std::vec::Vec<usize>;
    let mut _22: isize;
    let mut _24: std::slice::Iter<'_, usize>;
    let mut _25: &std::vec::Vec<usize>;
    let _26: &nfa::State;
    let mut _27: &std::vec::Vec<nfa::State>;
    let mut _29: std::option::Option<&usize>;
    let mut _30: &mut std::slice::Iter<'_, usize>;
    let mut _31: isize;
    let mut _33: bool;
    let mut _34: &bool;
    let mut _35: &std::vec::Vec<bool>;
    let mut _36: usize;
    let mut _37: &mut bool;
    let mut _38: &mut std::vec::Vec<bool>;
    let mut _39: usize;
    let _40: ();
    let mut _41: &mut std::vec::Vec<usize>;
    let mut _42: usize;
    let mut _43: std::iter::FilterMap<std::iter::Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}>;
    let mut _44: std::iter::Enumerate<std::vec::IntoIter<bool>>;
    let mut _45: std::vec::IntoIter<bool>;
    let mut _46: std::vec::Vec<bool>;
    scope 1 {
        debug visited => _3;
        let mut _6: std::vec::Vec<usize>;
        scope 2 {
            debug stack => _6;
            let mut _8: <I as std::iter::IntoIterator>::IntoIter;
            scope 3 {
                debug iter => _8;
                let _12: usize;
                scope 4 {
                    debug state => _12;
                }
            }
            scope 5 {
                debug state => _23;
                let _23: usize;
                let mut _28: std::slice::Iter<'_, usize>;
                scope 6 {
                    debug iter => _28;
                    let _32: &usize;
                    scope 7 {
                        debug target => _32;
                    }
                }
            }
        }
    }

    bb0: {
        _5 = &((*_1).0: std::vec::Vec<nfa::State>);
        _4 = Vec::<State>::len(move _5) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _3 = std::vec::from_elem::<bool>(const false, move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _6 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _7 = <I as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _8 = move _7;
        goto -> bb5;
    }

    bb5: {
        _10 = &mut _8;
        _9 = <<I as IntoIterator>::IntoIter as Iterator>::next(copy _10) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _11 = discriminant(_9);
        switchInt(move _11) -> [0: bb9, 1: bb8, otherwise: bb7];
    }

    bb7: {
        unreachable;
    }

    bb8: {
        _12 = copy ((_9 as Some).0: usize);
        _15 = &_3;
        _14 = <Vec<bool> as std::ops::Index<usize>>::index(move _15, copy _12) -> [return: bb10, unwind unreachable];
    }

    bb9: {
        drop(_8) -> [return: bb13, unwind unreachable];
    }

    bb10: {
        _13 = copy (*_14);
        switchInt(move _13) -> [0: bb11, otherwise: bb5];
    }

    bb11: {
        _17 = &mut _3;
        _16 = <Vec<bool> as IndexMut<usize>>::index_mut(move _17, copy _12) -> [return: bb12, unwind unreachable];
    }

    bb12: {
        (*_16) = const true;
        _19 = &mut _6;
        _18 = Vec::<usize>::push(move _19, copy _12) -> [return: bb5, unwind unreachable];
    }

    bb13: {
        _21 = &mut _6;
        _20 = Vec::<usize>::pop(move _21) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        _22 = discriminant(_20);
        switchInt(move _22) -> [1: bb15, 0: bb24, otherwise: bb7];
    }

    bb15: {
        _23 = copy ((_20 as Some).0: usize);
        _27 = &((*_1).0: std::vec::Vec<nfa::State>);
        _26 = <Vec<State> as std::ops::Index<usize>>::index(move _27, copy _23) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        _25 = &((*_26).0: std::vec::Vec<usize>);
        _24 = <&Vec<usize> as IntoIterator>::into_iter(move _25) -> [return: bb17, unwind unreachable];
    }

    bb17: {
        _28 = move _24;
        goto -> bb18;
    }

    bb18: {
        _30 = &mut _28;
        _29 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _30) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        _31 = discriminant(_29);
        switchInt(move _31) -> [0: bb13, 1: bb20, otherwise: bb7];
    }

    bb20: {
        _32 = copy ((_29 as Some).0: &usize);
        _35 = &_3;
        _36 = copy (*_32);
        _34 = <Vec<bool> as std::ops::Index<usize>>::index(move _35, move _36) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        _33 = copy (*_34);
        switchInt(move _33) -> [0: bb22, otherwise: bb18];
    }

    bb22: {
        _38 = &mut _3;
        _39 = copy (*_32);
        _37 = <Vec<bool> as IndexMut<usize>>::index_mut(move _38, move _39) -> [return: bb23, unwind unreachable];
    }

    bb23: {
        (*_37) = const true;
        _41 = &mut _6;
        _42 = copy (*_32);
        _40 = Vec::<usize>::push(move _41, move _42) -> [return: bb18, unwind unreachable];
    }

    bb24: {
        _46 = move _3;
        _45 = <Vec<bool> as IntoIterator>::into_iter(move _46) -> [return: bb25, unwind unreachable];
    }

    bb25: {
        _44 = <std::vec::IntoIter<bool> as Iterator>::enumerate(move _45) -> [return: bb26, unwind unreachable];
    }

    bb26: {
        _43 = <Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>(move _44, const ZeroSized: {closure@src/nfa.rs:141:25: 141:44}) -> [return: bb27, unwind unreachable];
    }

    bb27: {
        _0 = <FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>(move _43) -> [return: bb28, unwind unreachable];
    }

    bb28: {
        drop(_6) -> [return: bb29, unwind unreachable];
    }

    bb29: {
        return;
    }
}
"####⟩

def containsPartition : Body :=
  ⟨"charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}",
   "fn charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}(_1: &mut {closure@src/charset.rs:104:30: 104:40}, _2: &Interval) -> bool {", 30018, r####"fn charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}(_1: &mut {closure@src/charset.rs:104:30: 104:40}, _2: &Interval) -> bool {
    debug interval => _2;
    debug value => (*((*_1).0: &u32));
    let mut _0: bool;
    let mut _3: u32;
    let mut _4: u32;
    let mut _5: &u32;

    bb0: {
        _3 = copy ((*_2).0: u32);
        _5 = no_retag copy ((*_1).0: &u32);
        _4 = copy (*_5);
        _0 = Le(move _3, move _4);
        return;
    }
}
"####⟩

def closureIncluded : Body :=
  ⟨"nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}",
   "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}(_1: &mut {closure@src/nfa.rs:141:25: 141:44}, _2: (usize, bool)) -> std::option::Option<usize> {", 52158, r####"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}(_1: &mut {closure@src/nfa.rs:141:25: 141:44}, _2: (usize, bool)) -> std::option::Option<usize> {
    let mut _0: std::option::Option<usize>;
    let _3: usize;
    let _4: bool;
    scope 1 {
        debug state => _3;
        debug included => _4;
    }

    bb0: {
        _3 = copy (_2.0: usize);
        _4 = copy (_2.1: bool);
        _0 = core::bool::<impl bool>::then_some::<usize>(copy _4, copy _3) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"####⟩

def bodies : List Body := [
  single,
  product,
  stopped_result,
  classify_relation,
  reconstruct,
  representative_chars,
  alphabet_boundaries,
  intervals,
  contains,
  ProductKeyEq_eq,
  ProductKeyHash_hash,
  ProductKeyClone_clone,
  SubsetKeyEq_eq,
  SubsetKeyHash_hash,
  SubsetKeyClone_clone,
  representativeFilter,
  representativeContains,
  start_subset,
  step,
  outgoing_sets,
  outgoingStates,
  outgoingTransitions,
  is_accepting,
  subsetSorted,
  epsilon_closure,
  containsPartition,
  closureIncluded
]

def check (mir : String) : Bool :=
  let imageRows := rows mir
  let definitions := imageRows.filter (·.startsWith "fn ")
  bodies.all (fun body => body.check imageRows definitions)

theorem checked_body {mir : String} (ok : check mir = true)
    {body : Body} (member : body ∈ bodies) :
    body.select (rows mir) = some body.text ∧
      ((rows mir).filter (·.startsWith "fn ")).filter body.named = [body.header] :=
  Body.check_sound (List.all_eq_true.mp ok _ member)

theorem rejects_missing_or_changed_body {mir : String}
    {body : Body} (member : body ∈ bodies)
    (changed : body.select (rows mir) ≠ some body.text) :
    check mir = false := by
  cases h : check mir
  · rfl
  · exact False.elim (changed (checked_body h member).1)

/-- Decoding the captured definition gives exactly the same result as decoding
the recorded bytes. This applies equally to terminator, block, and operand
decoders over this slice. -/
theorem checked_decoding {Graph : Type} (decode : String → Option Graph)
    {mir : String} (ok : check mir = true)
    {body : Body} (member : body ∈ bodies) :
    (body.select (rows mir) >>= decode) = decode body.text := by
  rw [(checked_body ok member).1]
  rfl

theorem checked_single {mir : String} (ok : check mir = true) :
    single.select (rows mir) = some single.text :=
  (checked_body ok (by simp [bodies])).1

theorem checked_product {mir : String} (ok : check mir = true) :
    product.select (rows mir) = some product.text :=
  (checked_body ok (by simp [bodies])).1

/-- The discriminant of a valid Rust Option at the inventoried switches. -/
def optionTag {α : Type} : Option α → Nat
  | none => 0
  | some _ => 1

theorem option_otherwise_unreachable {α : Type} (value : Option α)
    (excludesNone : optionTag value ≠ 0) (excludesSome : optionTag value ≠ 1) :
    False := by
  cases value with
  | none => exact excludesNone rfl
  | some _ => exact excludesSome rfl

end RegexRel.SourceRelation.Checked.Inventory
