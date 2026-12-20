module

public import RegexRel.SourceMatch.PublicPinSpec

/-! Each entry records the MIR signature and the ordered statements and terminator of every basic block. -/

@[expose] public section
namespace RegexRel.SourceMatch.PublicPin

set_option maxRecDepth 4096

def pin4705 : Body :=
  ⟨4705, 4709, 4713, r###"fn abstraction::<impl at src/abstraction.rs:703:1: 703:47>::with_inner(_1: B) -> AbstractionBackend<B> {"###, 1, [
    ⟨[r###"_0 = AbstractionBackend::<B> { inner: copy _1, max_abstractions: const 8_usize };"###], r###"return;"###⟩]⟩

def pin5461 : Body :=
  ⟨5461, 5468, 5474, r###"fn analysis::<impl at src/analysis.rs:15:34: 15:43>::eq(_1: &Query, _2: &Query) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###, r###"_4 = discriminant((*_2));"###, r###"_0 = Eq(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin5613 : Body :=
  ⟨5613, 5620, 5626, r###"fn analysis::<impl at src/analysis.rs:31:43: 31:52>::eq(_1: &Orientation, _2: &Orientation) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###, r###"_4 = discriminant((*_2));"###, r###"_0 = Eq(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin5678 : Body :=
  ⟨5678, 5683, 5710, r###"fn analysis::<impl at src/analysis.rs:43:1: 43:17>::as_str(_1: Orientation) -> &str {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = const "auto";"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = const "reversed";"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = const "forward";"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin5910 : Body :=
  ⟨5910, 5914, 5918, r###"fn analysis::<impl at src/analysis.rs:56:13: 56:17>::from(_1: FrontendError) -> AnalyzeError {"###, 1, [
    ⟨[r###"_0 = AnalyzeError::Input(copy _1);"###], r###"return;"###⟩]⟩

def pin6470 : Body :=
  ⟨6470, 6477, 6483, r###"fn analysis::<impl at src/analysis.rs:87:34: 87:43>::eq(_1: &BackendStatus, _2: &BackendStatus) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###, r###"_4 = discriminant((*_2));"###, r###"_0 = Eq(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin6485 : Body :=
  ⟨6485, 6489, 6493, r###"fn RelationBackend::orientation(_1: &Self) -> &str {"###, 1, [
    ⟨[r###"_0 = const "forward";"###], r###"return;"###⟩]⟩

def pin6499 : Body :=
  ⟨6499, 6503, 6507, r###"fn RelationBackend::orientation_selection(_1: &Self) -> std::option::Option<OrientationSelection> {"###, 1, [
    ⟨[r###"_0 = std::option::Option::<OrientationSelection>::None;"###], r###"return;"###⟩]⟩

def pin6509 : Body :=
  ⟨6509, 6513, 6517, r###"fn RelationBackend::witness_order(_1: &Self) -> &str {"###, 1, [
    ⟨[r###"_0 = const "shortest_codepoint_length_then_lowest_scalar_value";"###], r###"return;"###⟩]⟩

def pin6526 : Body :=
  ⟨6526, 6530, 6534, r###"fn RelationBackend::reversed_witness_order(_1: &Self) -> &str {"###, 1, [
    ⟨[r###"_0 = const "shortest_codepoint_length_then_orientation_specific_tie_break";"###], r###"return;"###⟩]⟩

def pin6592 : Body :=
  ⟨6592, 6600, 6607, r###"fn RelationBackend::match_input(_1: &Self, _2: &Expr, _3: &Nfa, _4: &str, _5: &Config) -> BackendResult {"###, 1, [
    ⟨[], r###"_0 = nfa_match_input(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin6609 : Body :=
  ⟨6609, 6722, 6976, r###"fn nfa_match_input(_1: &Nfa, _2: &str, _3: &Config) -> BackendResult {"###, 1, [
    ⟨[], r###"_4 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = copy ((*_3).2: u64);"###], r###"_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = HashSet::<Vec<usize>>::new() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_10 = &mut _8;"###, r###"_12 = &_7;"###], r###"_11 = <Vec<usize> as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = HashSet::<Vec<usize>>::insert(move _10, move _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_13 = const 0_usize;"###], r###"_15 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_16 = move _14;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_18 = &mut _16;"###], r###"_17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_19 = discriminant(_17);"###], r###"switchInt(move _19) -> [0: bb13, 1: bb12, otherwise: bb11];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_20 = copy ((_17 as Some).0: char);"###, r###"_24 = &_4;"###], r###"_23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_65 = &_4;"###], r###"_64 = Instant::elapsed(move _65) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_22 = &_23;"###, r###"_25 = &_5;"###], r###"_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _21) -> [0: bb20, otherwise: bb16];"###⟩,
    ⟨[r###"_26 = BackendStatus::Timeout;"###, r###"_27 = std::option::Option::<std::string::String>::None;"###, r###"_28 = std::option::Option::<std::string::String>::None;"###, r###"_30 = &_8;"###], r###"_29 = HashSet::<Vec<usize>>::len(move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_31 = copy _13;"###, r###"_35 = &_4;"###], r###"_34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_33 = &_34;"###], r###"_32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb47;"###⟩,
    ⟨[r###"_36 = AddWithOverflow(copy _13, const 1_usize);"###], r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, const 1_usize) -> [success: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_13 = move (_36.0: usize);"###, r###"_39 = &_7;"###], r###"_38 = <Vec<usize> as Deref>::deref(copy _39) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = Nfa::step(copy _1, copy _38, copy _20) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_41 = &_8;"###, r###"_42 = &_37;"###], r###"_40 = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _41, copy _42) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _40) -> [0: bb25, otherwise: bb33];"###⟩,
    ⟨[r###"_45 = &_8;"###], r###"_44 = HashSet::<Vec<usize>>::len(move _45) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_46 = copy ((*_3).1: usize);"###, r###"_43 = Ge(move _44, move _46);"###], r###"switchInt(move _43) -> [0: bb31, otherwise: bb27];"###⟩,
    ⟨[r###"_47 = BackendStatus::StateLimit;"###, r###"_48 = std::option::Option::<std::string::String>::None;"###, r###"_49 = std::option::Option::<std::string::String>::None;"###, r###"_51 = &_8;"###], r###"_50 = HashSet::<Vec<usize>>::len(move _51) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_52 = copy _13;"###, r###"_56 = &_4;"###], r###"_55 = Instant::elapsed(move _56) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_54 = &_55;"###], r###"_53 = Duration::as_millis(move _54) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_0 = BackendResult { status: move _47, witness: move _48, relation: move _49, visited_states: move _50, generated_transitions: move _52, analysis_ms: move _53, witness_extraction_ms: const 0_u128 };"###], r###"drop(_37) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_58 = &mut _8;"###, r###"_60 = &_37;"###], r###"_59 = <Vec<usize> as Clone>::clone(move _60) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_57 = HashSet::<Vec<usize>>::insert(move _58, move _59) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_61 = move _37;"###], r###"drop(_7) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move _61;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_63 = &_64;"###], r###"_62 = Duration::as_millis(move _63) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_68 = &_7;"###], r###"_67 = <Vec<usize> as Deref>::deref(copy _68) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"_66 = Nfa::is_accepting(copy _1, copy _67) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _66) -> [0: bb43, otherwise: bb39];"###⟩,
    ⟨[r###"_69 = BackendStatus::Found;"###], r###"_71 = <str as ToOwned>::to_owned(copy _2) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_70 = std::option::Option::<std::string::String>::Some(move _71);"###, r###"_74 = const report::relation::IN_LANGUAGE;"###], r###"_73 = <str as ToOwned>::to_owned(move _74) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_72 = std::option::Option::<std::string::String>::Some(move _73);"###, r###"_76 = &_8;"###], r###"_75 = HashSet::<Vec<usize>>::len(move _76) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_77 = copy _13;"###, r###"_0 = BackendResult { status: move _69, witness: move _70, relation: move _72, visited_states: move _75, generated_transitions: move _77, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb45;"###⟩,
    ⟨[r###"_78 = BackendStatus::Exhausted;"###, r###"_79 = std::option::Option::<std::string::String>::None;"###, r###"_80 = std::option::Option::<std::string::String>::None;"###, r###"_82 = &_8;"###], r###"_81 = HashSet::<Vec<usize>>::len(move _82) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_83 = copy _13;"###, r###"_0 = BackendResult { status: move _78, witness: move _79, relation: move _80, visited_states: move _81, generated_transitions: move _83, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb45;"###⟩,
    ⟨[], r###"drop(_8) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_8) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin7015 : Body :=
  ⟨7015, 7019, 7023, r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::name(_1: &AutomataBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "in_process_automata";"###], r###"return;"###⟩]⟩

def pin7030 : Body :=
  ⟨7030, 7034, 7038, r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::version(_1: &AutomataBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin7080 : Body :=
  ⟨7080, 7084, 7091, r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::reversed_witness_order(_1: &AutomataBackend) -> &str {"###, 1, [
    ⟨[], r###"_0 = <AutomataBackend as RelationBackend>::witness_order(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin7247 : Body :=
  ⟨7247, 7254, 7263, r###"fn analysis::<impl at src/analysis.rs:398:1: 398:29>::new(_1: &dyn RelationBackend, _2: Orientation) -> OrientedBackend<'_> {"###, 1, [
    ⟨[r###"_4 = std::option::Option::<OrientationSelection>::None;"###], r###"_3 = RefCell::<std::option::Option<OrientationSelection>>::new(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = OrientedBackend::<'_> { inner: copy _1, orientation: copy _2, selection: move _3 };"###], r###"return;"###⟩]⟩

def pin7265 : Body :=
  ⟨7265, 7269, 7273, r###"fn analysis::<impl at src/analysis.rs:398:1: 398:29>::inner(_1: &OrientedBackend<'_>) -> &dyn RelationBackend {"###, 1, [
    ⟨[r###"_0 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"return;"###⟩]⟩

def pin7275 : Body :=
  ⟨7275, 7279, 7283, r###"fn analysis::<impl at src/analysis.rs:398:1: 398:29>::selected_orientation(_1: &OrientedBackend<'_>) -> Orientation {"###, 1, [
    ⟨[r###"_0 = copy ((*_1).1: analysis::Orientation);"###], r###"return;"###⟩]⟩

def pin7285 : Body :=
  ⟨7285, 7294, 7317, r###"fn analysis::<impl at src/analysis.rs:398:1: 398:29>::clear_selection(_1: &OrientedBackend<'_>) -> () {"###, 1, [
    ⟨[r###"_2 = std::option::Option::<OrientationSelection>::None;"###, r###"_6 = &((*_1).2: std::cell::RefCell<std::option::Option<report::OrientationSelection>>);"###], r###"_5 = RefCell::<std::option::Option<OrientationSelection>>::borrow_mut(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &mut _5;"###], r###"_3 = <RefMut<'_, std::option::Option<OrientationSelection>> as DerefMut>::deref_mut(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"drop((*_3)) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"(*_3) = move _2;"###], r###"drop(_5) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin8599 : Body :=
  ⟨8599, 8604, 8612, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::name(_1: &OrientedBackend<'_>) -> &str {"###, 1, [
    ⟨[r###"_2 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::name(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin8614 : Body :=
  ⟨8614, 8619, 8627, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::version(_1: &OrientedBackend<'_>) -> &str {"###, 1, [
    ⟨[r###"_2 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::version(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin8629 : Body :=
  ⟨8629, 8635, 8662, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation(_1: &OrientedBackend<'_>) -> &str {"###, 1, [
    ⟨[r###"_2 = discriminant(((*_1).1: analysis::Orientation));"###], r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = const "auto";"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = const "reversed";"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_3 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::orientation(copy _3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin8672 : Body :=
  ⟨8672, 8680, 8701, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation_selection(_1: &OrientedBackend<'_>) -> std::option::Option<OrientationSelection> {"###, 1, [
    ⟨[r###"_5 = &((*_1).2: std::cell::RefCell<std::option::Option<report::OrientationSelection>>);"###], r###"_4 = RefCell::<std::option::Option<OrientationSelection>>::borrow(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_3 = &_4;"###], r###"_2 = <Ref<'_, std::option::Option<OrientationSelection>> as Deref>::deref(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <std::option::Option<OrientationSelection> as Clone>::clone(copy _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin8703 : Body :=
  ⟨8703, 8718, 8770, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::witness_order(_1: &OrientedBackend<'_>) -> &str {"###, 1, [
    ⟨[r###"_2 = discriminant(((*_1).1: analysis::Orientation));"###], r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_8 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_5 = <dyn RelationBackend as RelationBackend>::witness_order(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_9 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::reversed_witness_order(copy _9) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_10 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _10) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &_5;"###, r###"_11 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_7 = <dyn RelationBackend as RelationBackend>::reversed_witness_order(copy _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_6 = &_7;"###], r###"_3 = <&str as PartialEq>::eq(move _4, move _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _3) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨[r###"_12 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _12) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_0 = const "shortest_codepoint_length_then_orientation_specific_tie_break";"###], r###"goto -> bb10;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin9032 : Body :=
  ⟨9032, 9064, 9135, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::match_input(_1: &OrientedBackend<'_>, _2: &Expr, _3: &Nfa, _4: &str, _5: &Config) -> BackendResult {"###, 1, [
    ⟨[r###"_7 = &((*_1).1: analysis::Orientation);"###, r###"_8 = const <analysis::OrientedBackend<'_> as analysis::RelationBackend>::match_input::promoted[0];"###], r###"_6 = <Orientation as PartialEq>::eq(move _7, move _8) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _6) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[], r###"_9 = OrientedBackend::<'_>::clear_selection(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_10 = discriminant(((*_1).1: analysis::Orientation));"###], r###"switchInt(move _10) -> [0: bb5, 1: bb6, 2: bb5, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_19 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###], r###"_0 = <dyn RelationBackend as RelationBackend>::match_input(copy _19, copy _2, copy _3, copy _4, copy _5) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Expr::reversed(copy _2) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = Nfa::reversed(copy _3) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = reverse_string(copy _4) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_20 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"###, r###"_15 = &_11;"###, r###"_16 = &_12;"###, r###"_18 = &_13;"###], r###"_17 = <std::string::String as Deref>::deref(copy _18) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <dyn RelationBackend as RelationBackend>::match_input(copy _20, copy _15, copy _16, copy _17, copy _5) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = map_reversed_result(move _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_13) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_12) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_11) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin9137 : Body :=
  ⟨9137, 9141, 9146, r###"const analysis::<impl at src/analysis.rs:661:1: 661:45>::match_input::promoted[0]: &Orientation = {"###, 1, [
    ⟨[r###"_1 = Orientation::Auto;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin14671 : Body :=
  ⟨14671, 14734, 14870, r###"fn validate_match_witness(_1: &mut report::Report, _2: &Nfa, _3: &str) -> Result<(), AnalyzeError> {"###, 1, [
    ⟨[r###"_5 = discriminant(((*_1).4: report::Verdict));"###], r###"switchInt(move _5) -> [0: bb2, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[r###"_4 = const false;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_4 = const true;"###], r###"goto -> bb3;"###⟩,
    ⟨[], r###"switchInt(move _4) -> [0: bb4, otherwise: bb5];"###⟩,
    ⟨[r###"_0 = Result::<(), AnalyzeError>::Ok(const ());"###], r###"goto -> bb25;"###⟩,
    ⟨[], r###"_6 = Instant::now() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = Nfa::matches(copy _2, copy _3) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &((*_1).4: report::Verdict);"###, r###"_10 = const analysis::validate_match_witness::promoted[0];"###], r###"_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_11 = Ne(copy _7, copy _8);"###], r###"switchInt(move _11) -> [0: bb16, otherwise: bb9];"###⟩,
    ⟨[r###"_17 = &_3;"###, r###"_18 = &_8;"###, r###"_19 = &_7;"###, r###"_16 = (move _17, move _18, move _19);"###, r###"_38 = no_retag copy (_16.0: &&str);"###], r###"_21 = core::fmt::rt::Argument::<'_>::new_debug::<&str>(copy _38) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_39 = no_retag copy (_16.1: &bool);"###], r###"_22 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _39) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_40 = no_retag copy (_16.2: &bool);"###], r###"_23 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _40) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_20 = [move _21, move _22, move _23];"###, r###"_24 = const b"\x06match(\xc0\x0b) reported \xc0! but independent NFA replay says \xc0\x00";"###, r###"_25 = &_20;"###], r###"_15 = Arguments::<'_>::new::<57, 3>(move _24, copy _25) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = format(move _15) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = must_use::<std::string::String>(move _14) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_12 = AnalyzeError::Internal(move _13);"###, r###"_0 = Result::<(), AnalyzeError>::Err(move _12);"###], r###"goto -> bb25;"###⟩,
    ⟨[r###"_27 = &mut ((*_1).5: std::option::Option<report::Witness>);"###], r###"_26 = std::option::Option::<Witness>::as_mut(move _27) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_26);"###], r###"switchInt(move _28) -> [1: bb18, 0: bb21, otherwise: bb26];"###⟩,
    ⟨[r###"_29 = move ((_26 as Some).0: &mut report::Witness);"###, r###"_31 = const report::relation::IN_LANGUAGE;"###], r###"_30 = <str as ToOwned>::to_owned(move _31) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"drop(((*_29).1: std::string::String)) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"((*_29).1: std::string::String) = move _30;"###], r###"goto -> bb21;"###⟩,
    ⟨[r###"_35 = &_6;"###], r###"_34 = Instant::elapsed(move _35) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_33 = &_34;"###], r###"_32 = Duration::as_millis(move _33) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _32;"###, r###"_37 = &mut (((*_1).7: report::Statistics).7: report::Timings);"###], r###"_36 = Timings::refresh_total(move _37) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(), AnalyzeError>::Ok(const ());"###], r###"goto -> bb25;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def pin14879 : Body :=
  ⟨14879, 14883, 14888, r###"const validate_match_witness::promoted[0]: &Verdict = {"###, 1, [
    ⟨[r###"_1 = Verdict::Yes;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin14890 : Body :=
  ⟨14890, 14898, 14907, r###"fn analyze_match(_1: &str, _2: &str, _3: &Config) -> Result<report::Report, AnalyzeError> {"###, 1, [
    ⟨[r###"_5 = const analysis::analyze_match::promoted[0];"###, r###"_4 = copy _5 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"_0 = analyze_match_with_backend(copy _1, copy _2, copy _3, move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin14909 : Body :=
  ⟨14909, 14913, 14918, r###"const analyze_match::promoted[0]: &AutomataBackend = {"###, 1, [
    ⟨[r###"_1 = AutomataBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin14920 : Body :=
  ⟨14920, 15007, 15139, r###"fn analyze_match_with_backend(_1: &str, _2: &str, _3: &Config, _4: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"###, 1, [
    ⟨[], r###"_5 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = parse(copy _1, copy _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_7);"###], r###"switchInt(move _8) -> [0: bb5, 1: bb4, otherwise: bb3];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_11 = &((_7 as Err).0: parser::FrontendError);"###, r###"_13 = &((*_11).0: parser::FrontendErrorKind);"###, r###"_14 = const analysis::analyze_match_with_backend::promoted[0];"###], r###"_12 = <FrontendErrorKind as PartialEq>::eq(move _13, move _14) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move ((_7 as Ok).0: ast::Expr);"###, r###"_6 = move _9;"###, r###"_23 = &_5;"###], r###"_22 = Instant::elapsed(move _23) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _12) -> [0: bb8, otherwise: bb7];"###⟩,
    ⟨[r###"_10 = move ((_7 as Err).0: parser::FrontendError);"###, r###"_16 = Query::Match;"###, r###"_17 = const "regex";"###, r###"_19 = &_5;"###], r###"_18 = Instant::elapsed(move _19) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_20 = move ((_7 as Err).0: parser::FrontendError);"###], r###"_21 = <FrontendError as Into<AnalyzeError>>::into(copy _20) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<report::Report, AnalyzeError>::Ok(move _15);"###], r###"goto -> bb26;"###⟩,
    ⟨[r###"_0 = Result::<report::Report, AnalyzeError>::Err(move _21);"###], r###"goto -> bb26;"###⟩,
    ⟨[], r###"_24 = Instant::now() -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_26 = &_6;"###], r###"_25 = Nfa::from_expr(copy _26) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_28 = &_24;"###], r###"_27 = Instant::elapsed(move _28) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_30 = &_6;"###, r###"_31 = &_25;"###], r###"_29 = <dyn RelationBackend as RelationBackend>::match_input(copy _4, copy _30, copy _31, copy _2, copy _3) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_33 = &_25;"###], r###"_32 = report_from_match_outcome(copy _33, copy _2, copy _29, copy _3, copy _22, copy _27, copy _4) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_36 = &mut _32;"###, r###"_37 = &_25;"###], r###"_35 = validate_match_witness(copy _36, copy _37, copy _2) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = <Result<(), AnalyzeError> as Try>::branch(move _35) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_38 = discriminant(_34);"###], r###"switchInt(move _38) -> [0: bb20, 1: bb21, otherwise: bb3];"###⟩,
    ⟨[r###"_40 = move _32;"###, r###"_0 = Result::<report::Report, AnalyzeError>::Ok(move _40);"###], r###"drop(_25) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_39 = move ((_34 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"###], r###"_0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _39) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_32) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_6) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_25) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_6) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin15145 : Body :=
  ⟨15145, 15149, 15154, r###"const analyze_match_with_backend::promoted[0]: &FrontendErrorKind = {"###, 1, [
    ⟨[r###"_1 = FrontendErrorKind::Unsupported;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin15156 : Body :=
  ⟨15156, 15203, 15298, r###"fn report_from_match_outcome(_1: &Nfa, _2: &str, _3: BackendResult, _4: &Config, _5: Duration, _6: Duration, _7: &dyn RelationBackend) -> report::Report {"###, 1, [
    ⟨[r###"_13 = discriminant((_3.0: analysis::BackendStatus));"###], r###"switchInt(move _13) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_24 = Verdict::Unknown;"###, r###"_25 = std::option::Option::<Witness>::None;"###, r###"_12 = (move _24, move _25, const "match.unsupported", const "this backend does not implement this entry point directly (internal error)");"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_22 = Verdict::Unknown;"###, r###"_23 = std::option::Option::<Witness>::None;"###, r###"_12 = (move _22, move _23, const "match.timeout", const "analysis reached the configured timeout");"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_20 = Verdict::Unknown;"###, r###"_21 = std::option::Option::<Witness>::None;"###, r###"_12 = (move _20, move _21, const "match.state_limit", const "analysis reached the configured product-state limit");"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_18 = Verdict::No;"###, r###"_19 = std::option::Option::<Witness>::None;"###, r###"_12 = (move _18, move _19, const "match.no", const "input does not belong to the language");"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_14 = Verdict::Yes;"###, r###"_17 = &(_3.1: std::option::Option<std::string::String>);"###], r###"_16 = <std::option::Option<std::string::String> as Clone>::clone(move _17) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>(move _16, const ZeroSized: {closure@src/analysis.rs:1852:22: 1852:25}) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_12 = (move _14, move _15, const "match.yes", const "input belongs to the language");"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_8 = copy (_12.0: report::Verdict);"###, r###"_9 = move (_12.1: std::option::Option<report::Witness>);"###, r###"_10 = copy (_12.2: &str);"###, r###"_11 = copy (_12.3: &str);"###, r###"_27 = Query::Match;"###, r###"_29 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_28 = Vec::<State>::len(move _29) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_30 = std::option::Option::<usize>::None;"###], r###"_26 = base_report(move _27, copy _8, copy _9, copy _10, copy _11, move _28, move _30, copy _3, copy _4, copy _5, copy _6, copy _7) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_32 = &(_26.4: report::Verdict);"###, r###"_33 = const analysis::report_from_match_outcome::promoted[0];"###], r###"_31 = <Verdict as PartialEq>::eq(move _32, move _33) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _31) -> [0: bb16, otherwise: bb13];"###⟩,
    ⟨[], r###"_35 = <str as ToOwned>::to_owned(copy _2) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_34 = std::option::Option::<std::string::String>::Some(move _35);"###], r###"drop(((_26.6: report::Diagnostic).2: std::option::Option<std::string::String>)) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"((_26.6: report::Diagnostic).2: std::option::Option<std::string::String>) = move _34;"###], r###"goto -> bb16;"###⟩,
    ⟨[r###"_0 = move _26;"###], r###"return;"###⟩]⟩

def pin15354 : Body :=
  ⟨15354, 15358, 15363, r###"const report_from_match_outcome::promoted[0]: &Verdict = {"###, 1, [
    ⟨[r###"_1 = Verdict::No;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin15365 : Body :=
  ⟨15365, 15369, 15376, r###"fn report_from_match_outcome::{closure#0}(_1: {closure@src/analysis.rs:1852:22: 1852:25}, _2: std::string::String) -> Witness {"###, 1, [
    ⟨[], r###"_0 = Witness::new::<&str>(copy _2, const report::relation::IN_LANGUAGE) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin15872 : Body :=
  ⟨15872, 15922, 16007, r###"fn base_report(_1: Query, _2: Verdict, _3: std::option::Option<Witness>, _4: &str, _5: &str, _6: usize, _7: std::option::Option<usize>, _8: BackendResult, _9: &Config, _10: Duration, _11: Duration, _12: &dyn RelationBackend) -> report::Report {"###, 1, [
    ⟨[r###"_15 = &_10;"###], r###"_14 = Duration::as_millis(move _15) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_17 = &_11;"###], r###"_16 = Duration::as_millis(move _17) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_18 = copy (_8.5: u128);"###, r###"_19 = copy (_8.6: u128);"###], r###"_20 = <Timings as Default>::default() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_13 = Timings { parsing_ms: move _14, automata_build_ms: move _16, backend_ms: move _18, witness_extraction_ms: move _19, witness_validation_ms: copy (_20.4: u128), rendering_ms: copy (_20.5: u128), total_ms: copy (_20.6: u128) };"###, r###"_22 = &mut _13;"###], r###"_21 = Timings::refresh_total(move _22) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = <dyn RelationBackend as RelationBackend>::name(copy _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = <str as ToOwned>::to_owned(copy _25) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = <dyn RelationBackend as RelationBackend>::version(copy _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = <str as ToOwned>::to_owned(copy _27) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = <dyn RelationBackend as RelationBackend>::orientation(copy _12) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = <str as ToOwned>::to_owned(copy _29) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = <dyn RelationBackend as RelationBackend>::orientation_selection(copy _12) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_23 = BackendInfo { name: move _24, version: move _26, orientation: move _28, orientation_selection: move _30 };"###], r###"_32 = <str as ToOwned>::to_owned(copy _4) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_33 = <str as ToOwned>::to_owned(copy _5) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_34 = std::option::Option::<std::string::String>::None;"###, r###"_35 = std::option::Option::<FrontendError>::None;"###], r###"_36 = assumptions(copy _9) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_31 = Diagnostic { id: move _32, message: move _33, input: move _34, error: move _35, assumptions: move _36 };"###, r###"_38 = copy (_8.3: usize);"###, r###"_39 = copy (_8.4: usize);"###, r###"_40 = copy ((*_9).1: usize);"###, r###"_41 = copy ((*_9).2: u64);"###, r###"_42 = copy ((*_9).0: config::Alphabet);"###, r###"_43 = move _13;"###, r###"_37 = Statistics { left_nfa_states: copy _6, right_nfa_states: copy _7, visited_product_states: move _38, generated_transitions: move _39, max_product_states: move _40, timeout_ms: move _41, alphabet: move _42, timings: move _43 };"###], r###"_44 = semantics(copy _9, copy _12) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_0 = report::Report { schema_version: const "1", tool_version: const "0.1.2", backend: move _23, query: copy _1, verdict: copy _2, witness: copy _3, diagnostic: move _31, statistics: move _37, semantics: move _44 };"###], r###"drop(_8) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin16017 : Body :=
  ⟨16017, 16061, 16139, r###"fn unsupported_report(_1: Query, _2: &str, _3: FrontendError, _4: &Config, _5: Duration, _6: &dyn RelationBackend) -> report::Report {"###, 1, [
    ⟨[], r###"_9 = <dyn RelationBackend as RelationBackend>::name(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = <str as ToOwned>::to_owned(copy _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = <dyn RelationBackend as RelationBackend>::version(copy _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = <str as ToOwned>::to_owned(copy _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = <dyn RelationBackend as RelationBackend>::orientation(copy _6) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = <str as ToOwned>::to_owned(copy _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_14 = std::option::Option::<OrientationSelection>::None;"###, r###"_7 = BackendInfo { name: move _8, version: move _10, orientation: move _12, orientation_selection: move _14 };"###, r###"_15 = Verdict::Unsupported;"###, r###"_16 = std::option::Option::<Witness>::None;"###, r###"_19 = const "RR_UNSUPPORTED";"###], r###"_18 = <str as ToOwned>::to_owned(move _19) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_21 = &(_3.1: std::string::String);"###], r###"_20 = <std::string::String as Clone>::clone(move _21) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = <str as ToOwned>::to_owned(copy _2) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_22 = std::option::Option::<std::string::String>::Some(move _23);"###, r###"_24 = std::option::Option::<FrontendError>::Some(copy _3);"###], r###"_25 = assumptions(copy _4) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_17 = Diagnostic { id: move _18, message: move _20, input: move _22, error: move _24, assumptions: move _25 };"###, r###"_27 = std::option::Option::<usize>::None;"###, r###"_28 = copy ((*_4).1: usize);"###, r###"_29 = copy ((*_4).2: u64);"###, r###"_30 = copy ((*_4).0: config::Alphabet);"###, r###"_34 = &_5;"###], r###"_33 = Duration::as_millis(move _34) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = <Timings as Default>::default() -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_32 = Timings { parsing_ms: move _33, automata_build_ms: copy (_35.1: u128), backend_ms: copy (_35.2: u128), witness_extraction_ms: copy (_35.3: u128), witness_validation_ms: copy (_35.4: u128), rendering_ms: copy (_35.5: u128), total_ms: copy (_35.6: u128) };"###, r###"_37 = &mut _32;"###], r###"_36 = Timings::refresh_total(move _37) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_31 = move _32;"###, r###"_26 = Statistics { left_nfa_states: const 0_usize, right_nfa_states: move _27, visited_product_states: const 0_usize, generated_transitions: const 0_usize, max_product_states: move _28, timeout_ms: move _29, alphabet: move _30, timings: move _31 };"###], r###"_38 = semantics(copy _4, copy _6) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_0 = report::Report { schema_version: const "1", tool_version: const "0.1.2", backend: move _7, query: copy _1, verdict: move _15, witness: move _16, diagnostic: move _17, statistics: move _26, semantics: move _38 };"###], r###"return;"###⟩]⟩

def pin16153 : Body :=
  ⟨16153, 16255, 16415, r###"fn assumptions(_1: &Config) -> Vec<std::string::String> {"###, 1, [
    ⟨[], r###"_2 = Box::<[std::string::String; 6]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = const "regexes use full-string matching semantics";"###], r###"_3 = <str as ToOwned>::to_owned(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_12 = &((*_1).0: config::Alphabet);"###, r###"_11 = (move _12,);"###, r###"_53 = no_retag copy (_11.0: &config::Alphabet);"###], r###"_14 = core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>(copy _53) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_13 = [move _14];"###, r###"_15 = const b"\x11alphabet mode is \xc0\x00";"###, r###"_16 = &_13;"###], r###"_10 = Arguments::<'_>::new::<20, 1>(move _15, copy _16) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = format(move _10) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = must_use::<std::string::String>(move _9) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &_8;"###], r###"_6 = <std::string::String as Deref>::deref(move _7) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = std::str::<impl str>::to_lowercase(copy _6) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_21 = &((*_1).1: usize);"###, r###"_20 = (move _21,);"###, r###"_54 = no_retag copy (_20.0: &usize);"###], r###"_23 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _54) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_22 = [move _23];"###, r###"_24 = const b"\x17product-state limit is \xc0\x00";"###, r###"_25 = &_22;"###], r###"_19 = Arguments::<'_>::new::<26, 1>(move _24, copy _25) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = format(move _19) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = must_use::<std::string::String>(move _18) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_30 = &((*_1).2: u64);"###, r###"_29 = (move _30,);"###, r###"_55 = no_retag copy (_29.0: &u64);"###], r###"_32 = core::fmt::rt::Argument::<'_>::new_display::<u64>(copy _55) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_31 = [move _32];"###, r###"_33 = const b"\x0btimeout is \xc0\x03 ms\x00";"###, r###"_34 = &_31;"###], r###"_28 = Arguments::<'_>::new::<18, 1>(move _33, copy _34) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = format(move _28) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = must_use::<std::string::String>(move _27) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_39 = &((*_1).3: usize);"###, r###"_38 = (move _39,);"###, r###"_56 = no_retag copy (_38.0: &usize);"###], r###"_41 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _56) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_40 = [move _41];"###, r###"_42 = const b"\x0emax_repeat is \xc0\x00";"###, r###"_43 = &_40;"###], r###"_37 = Arguments::<'_>::new::<17, 1>(move _42, copy _43) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = format(move _37) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = must_use::<std::string::String>(move _36) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_48 = &((*_1).4: bool);"###, r###"_47 = (move _48,);"###, r###"_57 = no_retag copy (_47.0: &bool);"###], r###"_50 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _57) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_49 = [move _50];"###, r###"_51 = const b"\x17dot_matches_newline is \xc0\x00";"###, r###"_52 = &_49;"###], r###"_46 = Arguments::<'_>::new::<26, 1>(move _51, copy _52) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = format(move _46) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = must_use::<std::string::String>(move _45) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_58 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[std::string::String; 6]>>) as *const std::mem::MaybeUninit<[std::string::String; 6]> (BoxDerefTransmute);"###, r###"_59 = copy _58 as *const () (PtrToPtr);"###, r###"_60 = copy _59 as usize (Transmute);"###, r###"_61 = Sub(const <std::mem::MaybeUninit<[std::string::String; 6]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_62 = BitAnd(copy _60, copy _61);"###, r###"_63 = Eq(copy _62, const 0_usize);"###], r###"assert(copy _63, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[std::string::String; 6]> as std::mem::SizedTypeProperties>::ALIGN, copy _60) -> [success: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_8) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_64 = copy _58 as *const () (PtrToPtr);"###, r###"_65 = copy _64 as usize (Transmute);"###, r###"_66 = Ne(const <std::mem::MaybeUninit<[std::string::String; 6]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_67 = Eq(copy _65, const 0_usize);"###, r###"_68 = BitAnd(copy _67, copy _66);"###, r###"_69 = Not(copy _68);"###], r###"assert(copy _69, "null pointer dereference occurred") -> [success: bb28, unwind unreachable];"###⟩,
    ⟨[r###"(((*_58).1: std::mem::ManuallyDrop<[std::string::String; 6]>).0: [std::string::String; 6]) = [move _3, move _5, move _17, move _26, move _35, move _44];"###], r###"_0 = std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>(copy _2) -> [return: bb25, unwind unreachable];"###⟩]⟩

def pin16448 : Body :=
  ⟨16448, 16455, 16464, r###"fn semantics(_1: &Config, _2: &dyn RelationBackend) -> Semantics {"###, 1, [
    ⟨[], r###"_3 = <dyn RelationBackend as RelationBackend>::witness_order(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = copy ((*_1).4: bool);"###, r###"_0 = Semantics { match_mode: const "full_string", witness_order: move _3, shorthand_classes: const "ascii_defined", dot_matches_newline: move _4, bounded: const false };"###], r###"return;"###⟩]⟩

def pin27708 : Body :=
  ⟨27708, 27714, 27718, r###"fn ast::<impl at src/ast.rs:4:10: 4:15>::clone(_1: &Span) -> Span {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def pin27974 : Body :=
  ⟨27974, 27979, 27983, r###"fn ast::<impl at src/ast.rs:10:1: 10:10>::new(_1: usize, _2: usize) -> Span {"###, 1, [
    ⟨[r###"_0 = Span { start: copy _1, end: copy _2 };"###], r###"return;"###⟩]⟩

def pin27985 : Body :=
  ⟨27985, 27996, 28012, r###"fn ast::<impl at src/ast.rs:10:1: 10:10>::join(_1: Span, _2: Span) -> Span {"###, 1, [
    ⟨[r###"_4 = copy (_1.0: usize);"###, r###"_5 = copy (_2.0: usize);"###], r###"_3 = <usize as Ord>::min(move _4, move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = copy (_1.1: usize);"###, r###"_8 = copy (_2.1: usize);"###], r###"_6 = <usize as Ord>::max(move _7, move _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Span { start: move _3, end: move _6 };"###], r###"return;"###⟩]⟩

def pin28317 : Body :=
  ⟨28317, 28322, 28326, r###"fn ast::<impl at src/ast.rs:34:1: 34:10>::new(_1: ExprKind, _2: Span) -> Expr {"###, 1, [
    ⟨[r###"_0 = Expr { kind: copy _1, span: copy _2 };"###], r###"return;"###⟩]⟩

def pin28851 : Body :=
  ⟨28851, 28857, 28861, r###"fn charset::<impl at src/charset.rs:4:10: 4:15>::clone(_1: &Interval) -> Interval {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def pin29140 : Body :=
  ⟨29140, 29147, 29160, r###"fn charset::<impl at src/charset.rs:10:1: 10:14>::new(_1: u32, _2: u32) -> Interval {"###, 1, [
    ⟨[r###"_3 = Le(copy _1, copy _2);"###], r###"switchInt(move _3) -> [0: bb1, otherwise: bb2];"###⟩,
    ⟨[], r###"_4 = panic(const "assertion failed: start <= end") -> unwind unreachable;"###⟩,
    ⟨[r###"_0 = Interval { start: copy _1, end: copy _2 };"###], r###"return;"###⟩]⟩

def pin29194 : Body :=
  ⟨29194, 29200, 29209, r###"fn charset::<impl at src/charset.rs:21:10: 21:15>::clone(_1: &CharSet) -> CharSet {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_2 = <Vec<Interval> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = CharSet { intervals: move _2 };"###], r###"return;"###⟩]⟩

def pin29407 : Body :=
  ⟨29407, 29411, 29419, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::empty() -> CharSet {"###, 1, [
    ⟨[], r###"_1 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = CharSet { intervals: move _1 };"###], r###"return;"###⟩]⟩

def pin29421 : Body :=
  ⟨29421, 29444, 29482, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::singleton(_1: char) -> CharSet {"###, 1, [
    ⟨[r###"_2 = copy _1 as u32 (IntToInt);"###], r###"_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = Interval::new(copy _2, copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_6 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);"###, r###"_7 = copy _6 as *const () (PtrToPtr);"###, r###"_8 = copy _7 as usize (Transmute);"###, r###"_9 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_10 = BitAnd(copy _8, copy _9);"###, r###"_11 = Eq(copy _10, const 0_usize);"###], r###"assert(copy _11, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _8) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = CharSet { intervals: move _3 };"###], r###"return;"###⟩,
    ⟨[r###"_12 = copy _6 as *const () (PtrToPtr);"###, r###"_13 = copy _12 as usize (Transmute);"###, r###"_14 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_15 = Eq(copy _13, const 0_usize);"###, r###"_16 = BitAnd(copy _15, copy _14);"###, r###"_17 = Not(copy _16);"###], r###"assert(copy _17, "null pointer dereference occurred") -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"(((*_6).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];"###], r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];"###⟩]⟩

def pin29484 : Body :=
  ⟨29484, 29506, 29548, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::from_interval(_1: char, _2: char) -> CharSet {"###, 1, [
    ⟨[], r###"_4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = copy _1 as u32 (IntToInt);"###, r###"_7 = copy _2 as u32 (IntToInt);"###], r###"_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_8 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 1]>>) as *const std::mem::MaybeUninit<[charset::Interval; 1]> (BoxDerefTransmute);"###, r###"_9 = copy _8 as *const () (PtrToPtr);"###, r###"_10 = copy _9 as usize (Transmute);"###, r###"_11 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_12 = BitAnd(copy _10, copy _11);"###, r###"_13 = Eq(copy _12, const 0_usize);"###], r###"assert(copy _13, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _10) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = CharSet::from_u32_intervals(move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_14 = copy _8 as *const () (PtrToPtr);"###, r###"_15 = copy _14 as usize (Transmute);"###, r###"_16 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_17 = Eq(copy _15, const 0_usize);"###, r###"_18 = BitAnd(copy _17, copy _16);"###, r###"_19 = Not(copy _18);"###], r###"assert(copy _19, "null pointer dereference occurred") -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"(((*_8).1: std::mem::ManuallyDrop<[charset::Interval; 1]>).0: [charset::Interval; 1]) = [move _5];"###], r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];"###⟩]⟩

def pin29550 : Body :=
  ⟨29550, 29594, 29688, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::from_u32_intervals(_1: Vec<Interval>) -> CharSet {"###, 1, [
    ⟨[r###"_4 = &mut _1;"###], r###"_3 = <Vec<Interval> as DerefMut>::deref_mut(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>(copy _3, const ZeroSized: {closure@src/charset.rs:54:31: 54:41}) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &_1;"###], r###"_6 = Vec::<Interval>::len(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = Vec::<Interval>::with_capacity(move _6) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _1;"###], r###"_8 = <Vec<Interval> as IntoIterator>::into_iter(move _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move _8;"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_12 = &mut _10;"###], r###"_11 = <std::vec::IntoIter<Interval> as Iterator>::next(copy _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant(_11);"###], r###"switchInt(move _13) -> [0: bb10, 1: bb9, otherwise: bb8];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_14 = copy ((_11 as Some).0: charset::Interval);"###, r###"_17 = &mut _5;"###], r###"_16 = <Vec<Interval> as DerefMut>::deref_mut(move _17) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_10) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = core::slice::<impl [Interval]>::last_mut(copy _16) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_18 = discriminant(_15);"###], r###"switchInt(move _18) -> [1: bb13, 0: bb17, otherwise: bb8];"###⟩,
    ⟨[r###"_19 = move ((_15 as Some).0: &mut charset::Interval);"###, r###"_21 = copy (_14.0: u32);"###, r###"_23 = copy ((*_19).1: u32);"###], r###"_22 = core::num::<impl u32>::saturating_add(move _23, const 1_u32) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_20 = Le(move _21, move _22);"###], r###"switchInt(move _20) -> [0: bb17, otherwise: bb15];"###⟩,
    ⟨[r###"_25 = copy ((*_19).1: u32);"###, r###"_26 = copy (_14.1: u32);"###], r###"_24 = <u32 as Ord>::max(move _25, move _26) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"((*_19).1: u32) = move _24;"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_28 = &mut _5;"###], r###"_27 = Vec::<Interval>::push(move _28, copy _14) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_29 = move _5;"###, r###"_0 = CharSet { intervals: move _29 };"###], r###"return;"###⟩]⟩

def pin29690 : Body :=
  ⟨29690, 29696, 29702, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::from_u32_intervals::{closure#0}(_1: &mut {closure@src/charset.rs:54:31: 54:41}, _2: &Interval) -> (u32, u32) {"###, 1, [
    ⟨[r###"_3 = copy ((*_2).0: u32);"###, r###"_4 = copy ((*_2).1: u32);"###, r###"_0 = (move _3, move _4);"###], r###"return;"###⟩]⟩

def pin29704 : Body :=
  ⟨29704, 29707, 29714, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::ascii_digits() -> CharSet {"###, 1, [
    ⟨[], r###"_0 = CharSet::from_interval(const '0', const '9') -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin29716 : Body :=
  ⟨29716, 29745, 29805, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::ascii_word() -> CharSet {"###, 1, [
    ⟨[], r###"_2 = Box::<[Interval; 4]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = const '0' as u32 (IntToInt);"###, r###"_5 = const '9' as u32 (IntToInt);"###], r###"_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = const 'A' as u32 (IntToInt);"###, r###"_8 = const 'Z' as u32 (IntToInt);"###], r###"_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_10 = const '_' as u32 (IntToInt);"###, r###"_11 = const '_' as u32 (IntToInt);"###], r###"_9 = Interval::new(move _10, move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_13 = const 'a' as u32 (IntToInt);"###, r###"_14 = const 'z' as u32 (IntToInt);"###], r###"_12 = Interval::new(move _13, move _14) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_15 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 4]>>) as *const std::mem::MaybeUninit<[charset::Interval; 4]> (BoxDerefTransmute);"###, r###"_16 = copy _15 as *const () (PtrToPtr);"###, r###"_17 = copy _16 as usize (Transmute);"###, r###"_18 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_19 = BitAnd(copy _17, copy _18);"###, r###"_20 = Eq(copy _19, const 0_usize);"###], r###"assert(copy _20, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::ALIGN, copy _17) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = CharSet::from_u32_intervals(move _1) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_21 = copy _15 as *const () (PtrToPtr);"###, r###"_22 = copy _21 as usize (Transmute);"###, r###"_23 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 4]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_24 = Eq(copy _22, const 0_usize);"###, r###"_25 = BitAnd(copy _24, copy _23);"###, r###"_26 = Not(copy _25);"###], r###"assert(copy _26, "null pointer dereference occurred") -> [success: bb9, unwind unreachable];"###⟩,
    ⟨[r###"(((*_15).1: std::mem::ManuallyDrop<[charset::Interval; 4]>).0: [charset::Interval; 4]) = [move _3, move _6, move _9, move _12];"###], r###"_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 4>(copy _2) -> [return: bb6, unwind unreachable];"###⟩]⟩

def pin29807 : Body :=
  ⟨29807, 29830, 29878, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::ascii_space() -> CharSet {"###, 1, [
    ⟨[], r###"_2 = Box::<[Interval; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = const '\t' as u32 (IntToInt);"###, r###"_5 = const '\r' as u32 (IntToInt);"###], r###"_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = const ' ' as u32 (IntToInt);"###, r###"_8 = const ' ' as u32 (IntToInt);"###], r###"_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_9 = copy (_2.0: std::ptr::Unique<std::mem::MaybeUninit<[charset::Interval; 2]>>) as *const std::mem::MaybeUninit<[charset::Interval; 2]> (BoxDerefTransmute);"###, r###"_10 = copy _9 as *const () (PtrToPtr);"###, r###"_11 = copy _10 as usize (Transmute);"###, r###"_12 = Sub(const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_13 = BitAnd(copy _11, copy _12);"###, r###"_14 = Eq(copy _13, const 0_usize);"###], r###"assert(copy _14, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _11) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = CharSet::from_u32_intervals(move _1) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_15 = copy _9 as *const () (PtrToPtr);"###, r###"_16 = copy _15 as usize (Transmute);"###, r###"_17 = Ne(const <std::mem::MaybeUninit<[charset::Interval; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_18 = Eq(copy _16, const 0_usize);"###, r###"_19 = BitAnd(copy _18, copy _17);"###, r###"_20 = Not(copy _19);"###], r###"assert(copy _20, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"(((*_9).1: std::mem::ManuallyDrop<[charset::Interval; 2]>).0: [charset::Interval; 2]) = [move _3, move _6];"###], r###"_1 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 2>(copy _2) -> [return: bb4, unwind unreachable];"###⟩]⟩

def pin29880 : Body :=
  ⟨29880, 29895, 29934, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::any(_1: Alphabet, _2: bool) -> CharSet {"###, 1, [
    ⟨[], r###"_5 = Alphabet::scalar_intervals(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb4, otherwise: bb8];"###⟩,
    ⟨[r###"_7 = &_3;"###], r###"_9 = CharSet::singleton(const '\n') -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &_9;"###], r###"_6 = CharSet::subtract(move _7, copy _8) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_3 = move _6;"###], r###"drop(_9) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_0 = move _3;"###], r###"return;"###⟩]⟩

def pin29936 : Body :=
  ⟨29936, 29941, 29949, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::intervals(_1: &CharSet) -> &[Interval] {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_0 = <Vec<Interval> as Deref>::deref(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin29951 : Body :=
  ⟨29951, 29974, 30016, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::contains(_1: &CharSet, _2: char) -> bool {"###, 1, [
    ⟨[r###"_3 = copy _2 as u32 (IntToInt);"###, r###"_6 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_5 = <Vec<Interval> as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &_3;"###, r###"_7 = {closure@src/charset.rs:104:30: 104:40} { value: move _8 };"###], r###"_4 = core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>(copy _5, move _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = Gt(copy _4, const 0_usize);"###], r###"switchInt(move _9) -> [0: bb4, otherwise: bb3];"###⟩,
    ⟨[r###"_12 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_14 = SubWithOverflow(copy _4, const 1_usize);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _4, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_13 = move (_14.0: usize);"###], r###"_11 = <Vec<Interval> as std::ops::Index<usize>>::index(move _12, move _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_10 = copy ((*_11).1: u32);"###, r###"_0 = Ge(move _10, copy _3);"###], r###"goto -> bb7;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin30018 : Body :=
  ⟨30018, 30026, 30033, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}(_1: &mut {closure@src/charset.rs:104:30: 104:40}, _2: &Interval) -> bool {"###, 1, [
    ⟨[r###"_3 = copy ((*_2).0: u32);"###, r###"_5 = no_retag copy ((*_1).0: &u32);"###, r###"_4 = copy (*_5);"###, r###"_0 = Le(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin30035 : Body :=
  ⟨30035, 30123, 30291, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::union(_1: &CharSet, _2: &CharSet) -> CharSet {"###, 1, [
    ⟨[r###"_6 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_5 = Vec::<Interval>::len(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &((*_2).0: std::vec::Vec<charset::Interval>);"###], r###"_7 = Vec::<Interval>::len(move _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = AddWithOverflow(copy _5, copy _7);"###], r###"assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _5, move _7) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_4 = move (_9.0: usize);"###], r###"_3 = Vec::<Interval>::with_capacity(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_10 = const 0_usize;"###, r###"_11 = const 0_usize;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_13 = copy _10;"###, r###"_15 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_14 = Vec::<Interval>::len(move _15) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_12 = Lt(move _13, move _14);"###], r###"switchInt(move _12) -> [0: bb7, otherwise: bb9];"###⟩,
    ⟨[r###"_17 = copy _11;"###, r###"_19 = &((*_2).0: std::vec::Vec<charset::Interval>);"###], r###"_18 = Vec::<Interval>::len(move _19) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_16 = Lt(move _17, move _18);"###], r###"switchInt(move _16) -> [0: bb28, otherwise: bb9];"###⟩,
    ⟨[r###"_22 = copy _11;"###, r###"_24 = &((*_2).0: std::vec::Vec<charset::Interval>);"###], r###"_23 = Vec::<Interval>::len(move _24) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_21 = Eq(move _22, move _23);"###], r###"switchInt(move _21) -> [0: bb12, otherwise: bb11];"###⟩,
    ⟨[r###"_20 = const true;"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_26 = copy _10;"###, r###"_28 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_27 = Vec::<Interval>::len(move _28) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_25 = Lt(move _26, move _27);"###], r###"switchInt(move _25) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨[r###"_33 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_34 = copy _10;"###], r###"_32 = <Vec<Interval> as std::ops::Index<usize>>::index(move _33, move _34) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_20 = const false;"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_31 = copy ((*_32).0: u32);"###, r###"_37 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_38 = copy _10;"###], r###"_36 = <Vec<Interval> as std::ops::Index<usize>>::index(move _37, move _38) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_35 = copy ((*_36).1: u32);"###, r###"_30 = (move _31, move _35);"###, r###"_29 = &_30;"###, r###"_43 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_44 = copy _11;"###], r###"_42 = <Vec<Interval> as std::ops::Index<usize>>::index(move _43, move _44) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_41 = copy ((*_42).0: u32);"###, r###"_47 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_48 = copy _11;"###], r###"_46 = <Vec<Interval> as std::ops::Index<usize>>::index(move _47, move _48) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_45 = copy ((*_46).1: u32);"###, r###"_40 = (move _41, move _45);"###, r###"_39 = &_40;"###], r###"_20 = <(u32, u32) as PartialOrd>::le(move _29, move _39) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_50 = copy _20;"###], r###"switchInt(move _50) -> [0: bb24, otherwise: bb21];"###⟩,
    ⟨[r###"_53 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_54 = copy _10;"###], r###"_52 = <Vec<Interval> as std::ops::Index<usize>>::index(move _53, move _54) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_51 = copy (*_52);"###, r###"_55 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_55.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _10, const 1_usize) -> [success: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_55.0: usize);"###, r###"_49 = copy _51;"###], r###"goto -> bb27;"###⟩,
    ⟨[r###"_58 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_59 = copy _11;"###], r###"_57 = <Vec<Interval> as std::ops::Index<usize>>::index(move _58, move _59) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_56 = copy (*_57);"###, r###"_60 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_60.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _11, const 1_usize) -> [success: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_60.0: usize);"###, r###"_49 = copy _56;"###], r###"goto -> bb27;"###⟩,
    ⟨[r###"_62 = &mut _3;"###, r###"_63 = copy _49;"###], r###"_61 = CharSet::push_merged(copy _62, move _63) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_64 = move _3;"###, r###"_0 = CharSet { intervals: move _64 };"###], r###"return;"###⟩]⟩

def pin30293 : Body :=
  ⟨30293, 30354, 30458, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::intersect(_1: &CharSet, _2: &CharSet) -> CharSet {"###, 1, [
    ⟨[], r###"_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = const 0_usize;"###, r###"_5 = const 0_usize;"###], r###"goto -> bb2;"###⟩,
    ⟨[r###"_7 = copy _4;"###, r###"_9 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_8 = Vec::<Interval>::len(move _9) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_6 = Lt(move _7, move _8);"###], r###"switchInt(move _6) -> [0: bb18, otherwise: bb4];"###⟩,
    ⟨[r###"_11 = copy _5;"###, r###"_13 = &((*_2).0: std::vec::Vec<charset::Interval>);"###], r###"_12 = Vec::<Interval>::len(move _13) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_10 = Lt(move _11, move _12);"###], r###"switchInt(move _10) -> [0: bb18, otherwise: bb6];"###⟩,
    ⟨[r###"_16 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_17 = copy _4;"###], r###"_15 = <Vec<Interval> as std::ops::Index<usize>>::index(move _16, move _17) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_14 = copy (*_15);"###, r###"_20 = &((*_2).0: std::vec::Vec<charset::Interval>);"###, r###"_21 = copy _5;"###], r###"_19 = <Vec<Interval> as std::ops::Index<usize>>::index(move _20, move _21) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_18 = copy (*_19);"###, r###"_23 = copy (_14.0: u32);"###, r###"_24 = copy (_18.0: u32);"###], r###"_22 = <u32 as Ord>::max(move _23, move _24) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_26 = copy (_14.1: u32);"###, r###"_27 = copy (_18.1: u32);"###], r###"_25 = <u32 as Ord>::min(move _26, move _27) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_28 = Le(copy _22, copy _25);"###], r###"switchInt(move _28) -> [0: bb13, otherwise: bb11];"###⟩,
    ⟨[r###"_30 = &mut _3;"###], r###"_31 = Interval::new(copy _22, copy _25) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = Vec::<Interval>::push(move _30, move _31) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_33 = copy (_14.1: u32);"###, r###"_34 = copy (_18.1: u32);"###, r###"_32 = Lt(move _33, move _34);"###], r###"switchInt(move _32) -> [0: bb16, otherwise: bb14];"###⟩,
    ⟨[r###"_35 = AddWithOverflow(copy _4, const 1_usize);"###], r###"assert(!move (_35.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, const 1_usize) -> [success: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_4 = move (_35.0: usize);"###], r###"goto -> bb2;"###⟩,
    ⟨[r###"_36 = AddWithOverflow(copy _5, const 1_usize);"###], r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _5, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_5 = move (_36.0: usize);"###], r###"goto -> bb2;"###⟩,
    ⟨[r###"_37 = move _3;"###, r###"_0 = CharSet { intervals: move _37 };"###], r###"return;"###⟩]⟩

def pin30460 : Body :=
  ⟨30460, 30531, 30661, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::subtract(_1: &CharSet, _2: &CharSet) -> CharSet {"###, 1, [
    ⟨[], r###"_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_4 = <&Vec<Interval> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move _4;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_8 = &mut _6;"###], r###"_7 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _8) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_7);"###], r###"switchInt(move _9) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = copy ((_7 as Some).0: &charset::Interval);"###, r###"_11 = copy ((*_10).0: u32);"###, r###"_13 = &((*_2).0: std::vec::Vec<charset::Interval>);"###], r###"_12 = <&Vec<Interval> as IntoIterator>::into_iter(move _13) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_50 = move _3;"###, r###"_0 = CharSet { intervals: move _50 };"###], r###"return;"###⟩,
    ⟨[r###"_14 = move _12;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_16 = &mut _14;"###], r###"_15 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _16) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant(_15);"###], r###"switchInt(move _17) -> [0: bb20, 1: bb11, otherwise: bb5];"###⟩,
    ⟨[r###"_18 = copy ((_15 as Some).0: &charset::Interval);"###, r###"_20 = copy ((*_18).1: u32);"###, r###"_21 = copy _11;"###, r###"_19 = Lt(move _20, move _21);"###], r###"switchInt(move _19) -> [0: bb12, otherwise: bb9];"###⟩,
    ⟨[r###"_23 = copy ((*_18).0: u32);"###, r###"_24 = copy ((*_10).1: u32);"###, r###"_22 = Gt(move _23, move _24);"###], r###"switchInt(move _22) -> [0: bb13, otherwise: bb9];"###⟩,
    ⟨[r###"_26 = copy ((*_18).0: u32);"###, r###"_27 = copy _11;"###, r###"_25 = Gt(move _26, move _27);"###], r###"switchInt(move _25) -> [0: bb17, otherwise: bb14];"###⟩,
    ⟨[r###"_29 = &mut _3;"###, r###"_31 = copy _11;"###, r###"_33 = copy ((*_18).0: u32);"###, r###"_34 = SubWithOverflow(copy _33, const 1_u32);"###], r###"assert(!move (_34.1: bool), "attempt to compute `{} - {}`, which would overflow", move _33, const 1_u32) -> [success: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_32 = move (_34.0: u32);"###], r###"_30 = Interval::new(move _31, move _32) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = Vec::<Interval>::push(move _29, move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_36 = copy _11;"###, r###"_38 = copy ((*_18).1: u32);"###], r###"_37 = core::num::<impl u32>::saturating_add(move _38, const 1_u32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = <u32 as Ord>::max(move _36, move _37) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move _35;"###, r###"_40 = copy _11;"###, r###"_41 = copy ((*_10).1: u32);"###, r###"_39 = Gt(move _40, move _41);"###], r###"switchInt(move _39) -> [0: bb9, otherwise: bb20];"###⟩,
    ⟨[r###"_43 = copy _11;"###, r###"_44 = copy ((*_10).1: u32);"###, r###"_42 = Le(move _43, move _44);"###], r###"switchInt(move _42) -> [0: bb3, otherwise: bb21];"###⟩,
    ⟨[r###"_46 = &mut _3;"###, r###"_48 = copy _11;"###, r###"_49 = copy ((*_10).1: u32);"###], r###"_47 = Interval::new(move _48, move _49) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = Vec::<Interval>::push(move _46, move _47) -> [return: bb3, unwind unreachable];"###⟩]⟩

def pin30663 : Body :=
  ⟨30663, 30675, 30699, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::complement(_1: &CharSet, _2: Alphabet) -> CharSet {"###, 1, [
    ⟨[], r###"_5 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_6 = &_3;"###], r###"_0 = CharSet::subtract(move _6, copy _1) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin30701 : Body :=
  ⟨30701, 30710, 30734, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::clipped(_1: &CharSet, _2: Alphabet) -> CharSet {"###, 1, [
    ⟨[], r###"_6 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = std::slice::<impl [Interval]>::to_vec(copy _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = CharSet::from_u32_intervals(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_3 = &_4;"###], r###"_0 = CharSet::intersect(copy _1, copy _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin30736 : Body :=
  ⟨30736, 30756, 30803, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::push_merged(_1: &mut Vec<Interval>, _2: Interval) -> () {"###, 1, [
    ⟨[], r###"_4 = <Vec<Interval> as DerefMut>::deref_mut(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = core::slice::<impl [Interval]>::last_mut(copy _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = discriminant(_3);"###], r###"switchInt(move _5) -> [1: bb3, 0: bb7, otherwise: bb9];"###⟩,
    ⟨[r###"_6 = move ((_3 as Some).0: &mut charset::Interval);"###, r###"_8 = copy (_2.0: u32);"###, r###"_10 = copy ((*_6).1: u32);"###], r###"_9 = core::num::<impl u32>::saturating_add(move _10, const 1_u32) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_7 = Le(move _8, move _9);"###], r###"switchInt(move _7) -> [0: bb7, otherwise: bb5];"###⟩,
    ⟨[r###"_12 = copy ((*_6).1: u32);"###, r###"_13 = copy (_2.1: u32);"###], r###"_11 = <u32 as Ord>::max(move _12, move _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"((*_6).1: u32) = move _11;"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"_14 = Vec::<Interval>::push(copy _1, copy _2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def pin30805 : Body :=
  ⟨30805, 30810, 30818, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::is_empty(_1: &CharSet) -> bool {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_0 = Vec::<Interval>::is_empty(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin30820 : Body :=
  ⟨30820, 30838, 30871, r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::as_singleton(_1: &CharSet) -> std::option::Option<char> {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_2 = Vec::<Interval>::as_slice(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = PtrMetadata(copy _2);"###, r###"_5 = Eq(copy _4, const 1_usize);"###], r###"switchInt(move _5) -> [0: bb2, otherwise: bb3];"###⟩,
    ⟨[r###"_0 = std::option::Option::<char>::None;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_7 = &(*_2)[0 of 1];"###, r###"_9 = copy ((*_7).0: u32);"###, r###"_10 = copy ((*_7).1: u32);"###, r###"_8 = Eq(move _9, move _10);"###], r###"switchInt(move _8) -> [0: bb2, otherwise: bb4];"###⟩,
    ⟨[r###"_6 = copy (*_2)[0 of 1];"###, r###"_11 = copy (_6.0: u32);"###], r###"_0 = char::methods::<impl char>::from_u32(move _11) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32566 : Body :=
  ⟨32566, 32569, 32573, r###"fn config::<impl at src/config.rs:7:30: 7:37>::default() -> Alphabet {"###, 1, [
    ⟨[r###"_0 = Alphabet::Ascii;"###], r###"return;"###⟩]⟩

def pin32577 : Body :=
  ⟨32577, 32581, 32588, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize(_1: __D) -> Result<Alphabet, <__D as analysis::_::_serde::Deserializer<'_>>::Error> {"###, 1, [
    ⟨[], r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_enum::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Visitor<'_>>(copy _1, const "Alphabet", const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS, const config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Visitor::<'_> {{ marker: PhantomData::<Alphabet>, lifetime: PhantomData::<&()> }}) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32594 : Body :=
  ⟨32594, 32600, 32608, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::expecting(_1: &config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, 1, [
    ⟨[r###"_3 = const "variant identifier";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32615 : Body :=
  ⟨32615, 32626, 32657, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::visit_u64(_1: config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor, _2: u64) -> Result<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E> {"###, 1, [
    ⟨[], r###"switchInt(copy _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[r###"_6 = Unexpected::<'_>::Unsigned(copy _2);"###, r###"_8 = const <config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::__FieldVisitor as analysis::_::_serde::de::Visitor<'_>>::visit_u64::<__E>::promoted[0];"###, r###"_7 = copy _8 as &dyn analysis::_::_serde::de::Expected (PointerCoercion(Unsize, Implicit));"###], r###"_5 = <__E as analysis::_::_serde::de::Error>::invalid_value(move _6, move _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_4 = config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field::__field1;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Ok(move _4);"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_3 = config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field::__field0;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Ok(move _3);"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Err(move _5);"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32659 : Body :=
  ⟨32659, 32663, 32668, r###"const config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::visit_u64::promoted[0]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "variant index 0 <= i < 2";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin32675 : Body :=
  ⟨32675, 32685, 32725, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::visit_str(_1: config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor, _2: &str) -> Result<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E> {"###, 1, [
    ⟨[], r###"_4 = <str as PartialEq>::eq(copy _2, const "ascii") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <__E as analysis::_::_serde::de::Error>::unknown_variant(copy _2, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_5 = config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field::__field0;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Ok(move _5);"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"_3 = <str as PartialEq>::eq(copy _2, const "unicode") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_6 = config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field::__field1;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Ok(move _6);"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"switchInt(move _3) -> [0: bb1, otherwise: bb4];"###⟩,
    ⟨[], r###"switchInt(move _4) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Err(move _7);"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32727 : Body :=
  ⟨32727, 32745, 32838, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::visit_bytes(_1: config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor, _2: &[u8]) -> Result<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E> {"###, 1, [
    ⟨[r###"_5 = PtrMetadata(copy _2);"###, r###"_6 = Eq(copy _5, const 5_usize);"###], r###"switchInt(move _6) -> [0: bb7, otherwise: bb2];"###⟩,
    ⟨[], r###"_10 = analysis::_::_serde::__private229::from_utf8_lossy(copy _2) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 5]) -> [97: bb3, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 5]) -> [115: bb4, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 5]) -> [99: bb5, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 5]) -> [105: bb6, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 5]) -> [105: bb16, otherwise: bb1];"###⟩,
    ⟨[r###"_3 = PtrMetadata(copy _2);"###, r###"_4 = Eq(copy _3, const 7_usize);"###], r###"switchInt(move _4) -> [0: bb1, otherwise: bb8];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 7]) -> [117: bb9, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 7]) -> [110: bb10, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 7]) -> [105: bb11, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 7]) -> [99: bb12, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 7]) -> [111: bb13, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 7]) -> [100: bb14, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 7]) -> [101: bb15, otherwise: bb1];"###⟩,
    ⟨[r###"_8 = config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field::__field1;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Ok(move _8);"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_7 = config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field::__field0;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Ok(move _7);"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_9 = &_10;"###], r###"_12 = <Cow<'_, str> as Deref>::deref(copy _9) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = <__E as analysis::_::_serde::de::Error>::unknown_variant(copy _12, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, __E>::Err(move _11);"###], r###"drop(_10) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32840 : Body :=
  ⟨32840, 32844, 32851, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::deserialize(_1: __D) -> Result<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field, <__D as analysis::_::_serde::Deserializer<'_>>::Error> {"###, 1, [
    ⟨[], r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_identifier::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor>(copy _1, const config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32853 : Body :=
  ⟨32853, 32859, 32867, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::expecting(_1: &config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Visitor<'_>, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, 1, [
    ⟨[r###"_3 = const "enum Alphabet";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32873 : Body :=
  ⟨32873, 32925, 33012, r###"fn config::_::<impl at src/config.rs:7:39: 7:50>::deserialize::<impl at src/config.rs:7:39: 7:50>::visit_enum(_1: config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Visitor<'_>, _2: __A) -> Result<Alphabet, <__A as EnumAccess<'_>>::Error> {"###, 1, [
    ⟨[], r###"_3 = <__A as EnumAccess<'_>>::variant::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field>(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = discriminant(_3);"###], r###"switchInt(move _5) -> [0: bb3, 1: bb4, otherwise: bb2];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_4 = discriminant((((_3 as Ok).0: (config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::__Field, <__A as analysis::_::_serde::de::EnumAccess<'_>>::Variant)).0: config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::__Field));"###], r###"switchInt(move _4) -> [0: bb6, 1: bb5, otherwise: bb2];"###⟩,
    ⟨[r###"_18 = move ((_3 as Err).0: <__A as analysis::_::_serde::de::EnumAccess<'_>>::Error);"###, r###"_0 = Result::<Alphabet, <__A as EnumAccess<'_>>::Error>::Err(copy _18);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_12 = move (((_3 as Ok).0: (config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::__Field, <__A as analysis::_::_serde::de::EnumAccess<'_>>::Variant)).1: <__A as analysis::_::_serde::de::EnumAccess<'_>>::Variant);"###], r###"_14 = <<__A as EnumAccess<'_>>::Variant as VariantAccess<'_>>::unit_variant(copy _12) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (((_3 as Ok).0: (config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::__Field, <__A as analysis::_::_serde::de::EnumAccess<'_>>::Variant)).1: <__A as analysis::_::_serde::de::EnumAccess<'_>>::Variant);"###], r###"_8 = <<__A as EnumAccess<'_>>::Variant as VariantAccess<'_>>::unit_variant(copy _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <Result<(), <__A as EnumAccess<'_>>::Error> as Try>::branch(move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_7);"###], r###"switchInt(move _9) -> [0: bb9, 1: bb10, otherwise: bb2];"###⟩,
    ⟨[r###"_11 = Alphabet::Ascii;"###, r###"_0 = Result::<Alphabet, <__A as EnumAccess<'_>>::Error>::Ok(move _11);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_10 = move ((_7 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::EnumAccess<'_>>::Error>);"###], r###"_0 = <Result<Alphabet, <__A as EnumAccess<'_>>::Error> as FromResidual<Result<!, <__A as EnumAccess<'_>>::Error>>>::from_residual(copy _10) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = <Result<(), <__A as EnumAccess<'_>>::Error> as Try>::branch(move _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_15 = discriminant(_13);"###], r###"switchInt(move _15) -> [0: bb13, 1: bb14, otherwise: bb2];"###⟩,
    ⟨[r###"_17 = Alphabet::Unicode;"###, r###"_0 = Result::<Alphabet, <__A as EnumAccess<'_>>::Error>::Ok(move _17);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_16 = move ((_13 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::EnumAccess<'_>>::Error>);"###], r###"_0 = <Result<Alphabet, <__A as EnumAccess<'_>>::Error> as FromResidual<Result<!, <__A as EnumAccess<'_>>::Error>>>::from_residual(copy _16) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_19 = discriminant(_3);"###], r###"switchInt(move _19) -> [0: bb17, 1: bb17, otherwise: bb2];"###⟩,
    ⟨[r###"_20 = discriminant(_3);"###], r###"switchInt(move _20) -> [0: bb17, 1: bb17, otherwise: bb2];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin33014 : Body :=
  ⟨33014, 33021, 33032, r###"const VARIANTS: &[&str] = {"###, 1, [
    ⟨[r###"StorageLive(_1);"###, r###"StorageLive(_2);"###, r###"_4 = const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS::promoted[0];"###, r###"_2 = &(*_4);"###, r###"_1 = &(*_2);"###, r###"_0 = move _1 as &[&str] (PointerCoercion(Unsize, Implicit));"###, r###"StorageDead(_2);"###, r###"StorageDead(_1);"###], r###"return;"###⟩]⟩

def pin33034 : Body :=
  ⟨33034, 33038, 33043, r###"const VARIANTS::promoted[0]: &[&str; 2] = {"###, 1, [
    ⟨[r###"_1 = [const "ascii", const "unicode"];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin33053 : Body :=
  ⟨33053, 33060, 33066, r###"fn config::<impl at src/config.rs:7:56: 7:65>::eq(_1: &Alphabet, _2: &Alphabet) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###, r###"_4 = discriminant((*_2));"###, r###"_0 = Eq(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin33110 : Body :=
  ⟨33110, 33115, 33137, r###"fn config::<impl at src/config.rs:15:1: 15:14>::scalar_intervals(_1: Alphabet) -> &[Interval] {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = const config::Alphabet::scalar_intervals::UNICODE;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_0 = const config::Alphabet::scalar_intervals::ASCII;"###], r###"goto -> bb4;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin33139 : Body :=
  ⟨33139, 33147, 33158, r###"const ASCII: &[Interval] = {"###, 1, [
    ⟨[r###"StorageLive(_1);"###, r###"StorageLive(_2);"###, r###"_5 = const config::Alphabet::scalar_intervals::ASCII::promoted[0];"###, r###"_2 = &(*_5);"###, r###"_1 = &(*_2);"###, r###"_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));"###, r###"StorageDead(_2);"###, r###"StorageDead(_1);"###], r###"return;"###⟩]⟩

def pin33160 : Body :=
  ⟨33160, 33165, 33171, r###"const ASCII::promoted[0]: &[Interval; 1] = {"###, 1, [
    ⟨[r###"_2 = Interval { start: const 0_u32, end: const 127_u32 };"###, r###"_1 = [move _2];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin33173 : Body :=
  ⟨33173, 33182, 33193, r###"const UNICODE: &[Interval] = {"###, 1, [
    ⟨[r###"StorageLive(_1);"###, r###"StorageLive(_2);"###, r###"_6 = const config::Alphabet::scalar_intervals::UNICODE::promoted[0];"###, r###"_2 = &(*_6);"###, r###"_1 = &(*_2);"###, r###"_0 = move _1 as &[charset::Interval] (PointerCoercion(Unsize, Implicit));"###, r###"StorageDead(_2);"###, r###"StorageDead(_1);"###], r###"return;"###⟩]⟩

def pin33195 : Body :=
  ⟨33195, 33201, 33208, r###"const UNICODE::promoted[0]: &[Interval; 2] = {"###, 1, [
    ⟨[r###"_2 = Interval { start: const 0_u32, end: const 55295_u32 };"###, r###"_3 = Interval { start: const 57344_u32, end: const 1114111_u32 };"###, r###"_1 = [move _2, move _3];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin33368 : Body :=
  ⟨33368, 33372, 33379, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize(_1: __D) -> Result<Config, <__D as analysis::_::_serde::Deserializer<'_>>::Error> {"###, 1, [
    ⟨[], r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_struct::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor<'_>>(copy _1, const "Config", const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS, const config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor::<'_> {{ marker: PhantomData::<Config>, lifetime: PhantomData::<&()> }}) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin33385 : Body :=
  ⟨33385, 33391, 33399, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::expecting(_1: &config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, 1, [
    ⟨[r###"_3 = const "field identifier";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin33405 : Body :=
  ⟨33405, 33420, 33475, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::visit_u64(_1: config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor, _2: u64) -> Result<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E> {"###, 1, [
    ⟨[], r###"switchInt(copy _2) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨[r###"_10 = Unexpected::<'_>::Unsigned(copy _2);"###, r###"_12 = const <config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::__FieldVisitor as analysis::_::_serde::de::Visitor<'_>>::visit_u64::<__E>::promoted[0];"###, r###"_11 = copy _12 as &dyn analysis::_::_serde::de::Expected (PointerCoercion(Unsize, Implicit));"###], r###"_9 = <__E as analysis::_::_serde::de::Error>::invalid_value(move _10, move _11) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_8 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field5;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _8);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_7 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field4;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _7);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_6 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field3;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _6);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_5 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field2;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _5);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_4 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field1;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _4);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_3 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field0;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _3);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Err(move _9);"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin33477 : Body :=
  ⟨33477, 33481, 33486, r###"const config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::visit_u64::promoted[0]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "field index 0 <= i < 6";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin33493 : Body :=
  ⟨33493, 33511, 33607, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::visit_str(_1: config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor, _2: &str) -> Result<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E> {"###, 1, [
    ⟨[], r###"_8 = <str as PartialEq>::eq(copy _2, const "alphabet") -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = <__E as analysis::_::_serde::de::Error>::unknown_field(copy _2, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_9 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field0;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _9);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"_7 = <str as PartialEq>::eq(copy _2, const "max_product_states") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_10 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field1;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _10);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"_6 = <str as PartialEq>::eq(copy _2, const "timeout_ms") -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_11 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field2;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _11);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"_5 = <str as PartialEq>::eq(copy _2, const "max_repeat") -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_12 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field3;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _12);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"_4 = <str as PartialEq>::eq(copy _2, const "dot_matches_newline") -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_13 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field4;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _13);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"_3 = <str as PartialEq>::eq(copy _2, const "ci_exit_code") -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_14 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field5;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _14);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"switchInt(move _3) -> [0: bb1, otherwise: bb12];"###⟩,
    ⟨[], r###"switchInt(move _4) -> [0: bb11, otherwise: bb10];"###⟩,
    ⟨[], r###"switchInt(move _5) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨[], r###"switchInt(move _6) -> [0: bb7, otherwise: bb6];"###⟩,
    ⟨[], r###"switchInt(move _7) -> [0: bb5, otherwise: bb4];"###⟩,
    ⟨[], r###"switchInt(move _8) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Err(move _15);"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin33609 : Body :=
  ⟨33609, 33637, 34028, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::visit_bytes(_1: config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor, _2: &[u8]) -> Result<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E> {"###, 1, [
    ⟨[r###"_11 = PtrMetadata(copy _2);"###, r###"_12 = Eq(copy _11, const 8_usize);"###], r###"switchInt(move _12) -> [0: bb10, otherwise: bb2];"###⟩,
    ⟨[], r###"_20 = analysis::_::_serde::__private229::from_utf8_lossy(copy _2) -> [return: bb88, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 8]) -> [97: bb3, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 8]) -> [108: bb4, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 8]) -> [112: bb5, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 8]) -> [104: bb6, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 8]) -> [97: bb7, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 8]) -> [98: bb8, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 8]) -> [101: bb9, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[7 of 8]) -> [116: bb87, otherwise: bb1];"###⟩,
    ⟨[r###"_9 = PtrMetadata(copy _2);"###, r###"_10 = Eq(copy _9, const 18_usize);"###], r###"switchInt(move _10) -> [0: bb29, otherwise: bb11];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 18]) -> [109: bb12, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 18]) -> [97: bb13, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 18]) -> [120: bb14, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 18]) -> [95: bb15, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 18]) -> [112: bb16, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 18]) -> [114: bb17, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 18]) -> [111: bb18, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[7 of 18]) -> [100: bb19, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[8 of 18]) -> [117: bb20, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[9 of 18]) -> [99: bb21, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[10 of 18]) -> [116: bb22, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[11 of 18]) -> [95: bb23, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[12 of 18]) -> [115: bb24, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[13 of 18]) -> [116: bb25, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[14 of 18]) -> [97: bb26, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[15 of 18]) -> [116: bb27, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[16 of 18]) -> [101: bb28, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[17 of 18]) -> [115: bb86, otherwise: bb1];"###⟩,
    ⟨[r###"_7 = PtrMetadata(copy _2);"###, r###"_8 = Eq(copy _7, const 10_usize);"###], r###"switchInt(move _8) -> [0: bb49, otherwise: bb30];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 10]) -> [116: bb31, 109: bb40, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 10]) -> [105: bb32, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 10]) -> [109: bb33, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 10]) -> [101: bb34, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 10]) -> [111: bb35, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 10]) -> [117: bb36, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 10]) -> [116: bb37, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[7 of 10]) -> [95: bb38, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[8 of 10]) -> [109: bb39, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[9 of 10]) -> [115: bb85, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 10]) -> [97: bb41, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 10]) -> [120: bb42, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 10]) -> [95: bb43, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 10]) -> [114: bb44, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 10]) -> [101: bb45, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 10]) -> [112: bb46, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[7 of 10]) -> [101: bb47, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[8 of 10]) -> [97: bb48, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[9 of 10]) -> [116: bb84, otherwise: bb1];"###⟩,
    ⟨[r###"_5 = PtrMetadata(copy _2);"###, r###"_6 = Eq(copy _5, const 19_usize);"###], r###"switchInt(move _6) -> [0: bb69, otherwise: bb50];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 19]) -> [100: bb51, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 19]) -> [111: bb52, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 19]) -> [116: bb53, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 19]) -> [95: bb54, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 19]) -> [109: bb55, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 19]) -> [97: bb56, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 19]) -> [116: bb57, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[7 of 19]) -> [99: bb58, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[8 of 19]) -> [104: bb59, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[9 of 19]) -> [101: bb60, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[10 of 19]) -> [115: bb61, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[11 of 19]) -> [95: bb62, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[12 of 19]) -> [110: bb63, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[13 of 19]) -> [101: bb64, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[14 of 19]) -> [119: bb65, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[15 of 19]) -> [108: bb66, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[16 of 19]) -> [105: bb67, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[17 of 19]) -> [110: bb68, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[18 of 19]) -> [101: bb83, otherwise: bb1];"###⟩,
    ⟨[r###"_3 = PtrMetadata(copy _2);"###, r###"_4 = Eq(copy _3, const 12_usize);"###], r###"switchInt(move _4) -> [0: bb1, otherwise: bb70];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[0 of 12]) -> [99: bb71, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[1 of 12]) -> [105: bb72, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[2 of 12]) -> [95: bb73, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[3 of 12]) -> [101: bb74, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[4 of 12]) -> [120: bb75, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[5 of 12]) -> [105: bb76, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[6 of 12]) -> [116: bb77, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[7 of 12]) -> [95: bb78, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[8 of 12]) -> [99: bb79, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[9 of 12]) -> [111: bb80, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[10 of 12]) -> [100: bb81, otherwise: bb1];"###⟩,
    ⟨[], r###"switchInt(copy (*_2)[11 of 12]) -> [101: bb82, otherwise: bb1];"###⟩,
    ⟨[r###"_18 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field5;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _18);"###], r###"goto -> bb91;"###⟩,
    ⟨[r###"_17 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field4;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _17);"###], r###"goto -> bb91;"###⟩,
    ⟨[r###"_16 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field3;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _16);"###], r###"goto -> bb91;"###⟩,
    ⟨[r###"_15 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field2;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _15);"###], r###"goto -> bb91;"###⟩,
    ⟨[r###"_14 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field1;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _14);"###], r###"goto -> bb91;"###⟩,
    ⟨[r###"_13 = config::_::<impl Deserialize<'de> for Config>::deserialize::__Field::__field0;"###, r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Ok(move _13);"###], r###"goto -> bb91;"###⟩,
    ⟨[r###"_19 = &_20;"###], r###"_22 = <Cow<'_, str> as Deref>::deref(copy _19) -> [return: bb89, unwind unreachable];"###⟩,
    ⟨[], r###"_21 = <__E as analysis::_::_serde::de::Error>::unknown_field(copy _22, const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, __E>::Err(move _21);"###], r###"drop(_20) -> [return: bb91, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin34030 : Body :=
  ⟨34030, 34034, 34041, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::deserialize(_1: __D) -> Result<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field, <__D as analysis::_::_serde::Deserializer<'_>>::Error> {"###, 1, [
    ⟨[], r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_identifier::<config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor>(copy _1, const config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin34043 : Body :=
  ⟨34043, 34049, 34057, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::expecting(_1: &config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor<'_>, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, 1, [
    ⟨[r###"_3 = const "struct Config";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin34063 : Body :=
  ⟨34063, 34229, 34472, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::visit_seq(_1: config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor<'_>, _2: __A) -> Result<Config, <__A as SeqAccess<'_>>::Error> {"###, 1, [
    ⟨[], r###"_3 = <Config as Default>::default() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &mut _2;"###], r###"_6 = <__A as SeqAccess<'_>>::next_element::<Alphabet>(copy _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <Result<std::option::Option<Alphabet>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_5);"###], r###"switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = copy ((_5 as Continue).0: std::option::Option<config::Alphabet>);"###, r###"_11 = discriminant(_10);"###], r###"switchInt(move _11) -> [0: bb7, 1: bb8, otherwise: bb4];"###⟩,
    ⟨[r###"_9 = move ((_5 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::SeqAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _9) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_4 = copy (_3.0: config::Alphabet);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_12 = copy ((_10 as Some).0: config::Alphabet);"###, r###"_4 = copy _12;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_16 = &mut _2;"###], r###"_15 = <__A as SeqAccess<'_>>::next_element::<usize>(copy _16) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Result<std::option::Option<usize>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant(_14);"###], r###"switchInt(move _17) -> [0: bb12, 1: bb13, otherwise: bb4];"###⟩,
    ⟨[r###"_19 = copy ((_14 as Continue).0: std::option::Option<usize>);"###, r###"_20 = discriminant(_19);"###], r###"switchInt(move _20) -> [0: bb14, 1: bb15, otherwise: bb4];"###⟩,
    ⟨[r###"_18 = move ((_14 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::SeqAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _18) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_13 = copy (_3.1: usize);"###], r###"goto -> bb16;"###⟩,
    ⟨[r###"_21 = copy ((_19 as Some).0: usize);"###, r###"_13 = copy _21;"###], r###"goto -> bb16;"###⟩,
    ⟨[r###"_25 = &mut _2;"###], r###"_24 = <__A as SeqAccess<'_>>::next_element::<u64>(copy _25) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = <Result<std::option::Option<u64>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _24) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_26 = discriminant(_23);"###], r###"switchInt(move _26) -> [0: bb19, 1: bb20, otherwise: bb4];"###⟩,
    ⟨[r###"_28 = copy ((_23 as Continue).0: std::option::Option<u64>);"###, r###"_29 = discriminant(_28);"###], r###"switchInt(move _29) -> [0: bb21, 1: bb22, otherwise: bb4];"###⟩,
    ⟨[r###"_27 = move ((_23 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::SeqAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _27) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_22 = copy (_3.2: u64);"###], r###"goto -> bb23;"###⟩,
    ⟨[r###"_30 = copy ((_28 as Some).0: u64);"###, r###"_22 = copy _30;"###], r###"goto -> bb23;"###⟩,
    ⟨[r###"_34 = &mut _2;"###], r###"_33 = <__A as SeqAccess<'_>>::next_element::<usize>(copy _34) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Result<std::option::Option<usize>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _33) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_35 = discriminant(_32);"###], r###"switchInt(move _35) -> [0: bb26, 1: bb27, otherwise: bb4];"###⟩,
    ⟨[r###"_37 = copy ((_32 as Continue).0: std::option::Option<usize>);"###, r###"_38 = discriminant(_37);"###], r###"switchInt(move _38) -> [0: bb28, 1: bb29, otherwise: bb4];"###⟩,
    ⟨[r###"_36 = move ((_32 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::SeqAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _36) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_31 = copy (_3.3: usize);"###], r###"goto -> bb30;"###⟩,
    ⟨[r###"_39 = copy ((_37 as Some).0: usize);"###, r###"_31 = copy _39;"###], r###"goto -> bb30;"###⟩,
    ⟨[r###"_43 = &mut _2;"###], r###"_42 = <__A as SeqAccess<'_>>::next_element::<bool>(copy _43) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_41 = <Result<std::option::Option<bool>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _42) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_44 = discriminant(_41);"###], r###"switchInt(move _44) -> [0: bb33, 1: bb34, otherwise: bb4];"###⟩,
    ⟨[r###"_46 = copy ((_41 as Continue).0: std::option::Option<bool>);"###, r###"_47 = discriminant(_46);"###], r###"switchInt(move _47) -> [0: bb35, 1: bb36, otherwise: bb4];"###⟩,
    ⟨[r###"_45 = move ((_41 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::SeqAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _45) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_40 = copy (_3.4: bool);"###], r###"goto -> bb37;"###⟩,
    ⟨[r###"_48 = copy ((_46 as Some).0: bool);"###, r###"_40 = copy _48;"###], r###"goto -> bb37;"###⟩,
    ⟨[r###"_52 = &mut _2;"###], r###"_51 = <__A as SeqAccess<'_>>::next_element::<i32>(copy _52) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_50 = <Result<std::option::Option<i32>, <__A as SeqAccess<'_>>::Error> as Try>::branch(move _51) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_53 = discriminant(_50);"###], r###"switchInt(move _53) -> [0: bb40, 1: bb41, otherwise: bb4];"###⟩,
    ⟨[r###"_55 = copy ((_50 as Continue).0: std::option::Option<i32>);"###, r###"_56 = discriminant(_55);"###], r###"switchInt(move _56) -> [0: bb42, 1: bb43, otherwise: bb4];"###⟩,
    ⟨[r###"_54 = move ((_50 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::SeqAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as SeqAccess<'_>>::Error> as FromResidual<Result<!, <__A as SeqAccess<'_>>::Error>>>::from_residual(copy _54) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_49 = copy (_3.5: i32);"###], r###"goto -> bb44;"###⟩,
    ⟨[r###"_57 = copy ((_55 as Some).0: i32);"###, r###"_49 = copy _57;"###], r###"goto -> bb44;"###⟩,
    ⟨[r###"_59 = copy _4;"###, r###"_60 = copy _13;"###, r###"_61 = copy _22;"###, r###"_62 = copy _31;"###, r###"_63 = copy _40;"###, r###"_64 = copy _49;"###, r###"_58 = Config { alphabet: move _59, max_product_states: move _60, timeout_ms: move _61, max_repeat: move _62, dot_matches_newline: move _63, ci_exit_code: move _64 };"###, r###"_0 = Result::<Config, <__A as SeqAccess<'_>>::Error>::Ok(move _58);"###], r###"drop(_2) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin34474 : Body :=
  ⟨34474, 34710, 35138, r###"fn config::_::<impl at src/config.rs:38:24: 38:35>::deserialize::<impl at src/config.rs:38:24: 38:35>::visit_map(_1: config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor<'_>, _2: __A) -> Result<Config, <__A as MapAccess<'_>>::Error> {"###, 1, [
    ⟨[r###"_3 = std::option::Option::<Alphabet>::None;"###, r###"_4 = std::option::Option::<usize>::None;"###, r###"_5 = std::option::Option::<u64>::None;"###, r###"_6 = std::option::Option::<usize>::None;"###, r###"_7 = std::option::Option::<bool>::None;"###, r###"_8 = std::option::Option::<i32>::None;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_11 = &mut _2;"###], r###"_10 = <__A as MapAccess<'_>>::next_key::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field>(copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = <Result<std::option::Option<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field>, <__A as MapAccess<'_>>::Error> as Try>::branch(move _10) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant(_9);"###], r###"switchInt(move _12) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_14 = move ((_9 as Continue).0: std::option::Option<config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::__Field>);"###, r###"_15 = discriminant(_14);"###], r###"switchInt(move _15) -> [1: bb8, 0: bb7, otherwise: bb4];"###⟩,
    ⟨[r###"_13 = move ((_9 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _13) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"_78 = <Config as Default>::default() -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[r###"_16 = copy ((_14 as Some).0: config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::__Field);"###, r###"_17 = discriminant(_16);"###], r###"switchInt(move _17) -> [0: bb14, 1: bb13, 2: bb12, 3: bb11, 4: bb10, 5: bb9, otherwise: bb4];"###⟩,
    ⟨[r###"_69 = &_8;"###], r###"_68 = std::option::Option::<i32>::is_some(copy _69) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_59 = &_7;"###], r###"_58 = std::option::Option::<bool>::is_some(copy _59) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_49 = &_6;"###], r###"_48 = std::option::Option::<usize>::is_some(copy _49) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_39 = &_5;"###], r###"_38 = std::option::Option::<u64>::is_some(copy _39) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_29 = &_4;"###], r###"_28 = std::option::Option::<usize>::is_some(copy _29) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_19 = &_3;"###], r###"_18 = std::option::Option::<Alphabet>::is_some(copy _19) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _18) -> [0: bb18, otherwise: bb16];"###⟩,
    ⟨[], r###"_20 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "alphabet") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Err(move _20);"###], r###"goto -> bb82;"###⟩,
    ⟨[r###"_24 = &mut _2;"###], r###"_23 = <__A as MapAccess<'_>>::next_value::<Alphabet>(copy _24) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = <Result<Alphabet, <__A as MapAccess<'_>>::Error> as Try>::branch(move _23) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_25 = discriminant(_22);"###], r###"switchInt(move _25) -> [0: bb21, 1: bb22, otherwise: bb4];"###⟩,
    ⟨[r###"_27 = copy ((_22 as Continue).0: config::Alphabet);"###, r###"_21 = std::option::Option::<Alphabet>::Some(copy _27);"###, r###"_3 = move _21;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_26 = move ((_22 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _26) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _28) -> [0: bb26, otherwise: bb24];"###⟩,
    ⟨[], r###"_30 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "max_product_states") -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Err(move _30);"###], r###"goto -> bb82;"###⟩,
    ⟨[r###"_34 = &mut _2;"###], r###"_33 = <__A as MapAccess<'_>>::next_value::<usize>(copy _34) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Result<usize, <__A as MapAccess<'_>>::Error> as Try>::branch(move _33) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_35 = discriminant(_32);"###], r###"switchInt(move _35) -> [0: bb29, 1: bb30, otherwise: bb4];"###⟩,
    ⟨[r###"_37 = copy ((_32 as Continue).0: usize);"###, r###"_31 = std::option::Option::<usize>::Some(copy _37);"###, r###"_4 = move _31;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_36 = move ((_32 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _36) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _38) -> [0: bb34, otherwise: bb32];"###⟩,
    ⟨[], r###"_40 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "timeout_ms") -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Err(move _40);"###], r###"goto -> bb82;"###⟩,
    ⟨[r###"_44 = &mut _2;"###], r###"_43 = <__A as MapAccess<'_>>::next_value::<u64>(copy _44) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = <Result<u64, <__A as MapAccess<'_>>::Error> as Try>::branch(move _43) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_45 = discriminant(_42);"###], r###"switchInt(move _45) -> [0: bb37, 1: bb38, otherwise: bb4];"###⟩,
    ⟨[r###"_47 = copy ((_42 as Continue).0: u64);"###, r###"_41 = std::option::Option::<u64>::Some(copy _47);"###, r###"_5 = move _41;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_46 = move ((_42 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _46) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _48) -> [0: bb42, otherwise: bb40];"###⟩,
    ⟨[], r###"_50 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "max_repeat") -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Err(move _50);"###], r###"goto -> bb82;"###⟩,
    ⟨[r###"_54 = &mut _2;"###], r###"_53 = <__A as MapAccess<'_>>::next_value::<usize>(copy _54) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_52 = <Result<usize, <__A as MapAccess<'_>>::Error> as Try>::branch(move _53) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_55 = discriminant(_52);"###], r###"switchInt(move _55) -> [0: bb45, 1: bb46, otherwise: bb4];"###⟩,
    ⟨[r###"_57 = copy ((_52 as Continue).0: usize);"###, r###"_51 = std::option::Option::<usize>::Some(copy _57);"###, r###"_6 = move _51;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_56 = move ((_52 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _56) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _58) -> [0: bb50, otherwise: bb48];"###⟩,
    ⟨[], r###"_60 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "dot_matches_newline") -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Err(move _60);"###], r###"goto -> bb82;"###⟩,
    ⟨[r###"_64 = &mut _2;"###], r###"_63 = <__A as MapAccess<'_>>::next_value::<bool>(copy _64) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_62 = <Result<bool, <__A as MapAccess<'_>>::Error> as Try>::branch(move _63) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_65 = discriminant(_62);"###], r###"switchInt(move _65) -> [0: bb53, 1: bb54, otherwise: bb4];"###⟩,
    ⟨[r###"_67 = copy ((_62 as Continue).0: bool);"###, r###"_61 = std::option::Option::<bool>::Some(copy _67);"###, r###"_7 = move _61;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_66 = move ((_62 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _66) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _68) -> [0: bb58, otherwise: bb56];"###⟩,
    ⟨[], r###"_70 = <<__A as MapAccess<'_>>::Error as analysis::_::_serde::de::Error>::duplicate_field(const "ci_exit_code") -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Err(move _70);"###], r###"goto -> bb82;"###⟩,
    ⟨[r###"_74 = &mut _2;"###], r###"_73 = <__A as MapAccess<'_>>::next_value::<i32>(copy _74) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[], r###"_72 = <Result<i32, <__A as MapAccess<'_>>::Error> as Try>::branch(move _73) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[r###"_75 = discriminant(_72);"###], r###"switchInt(move _75) -> [0: bb61, 1: bb62, otherwise: bb4];"###⟩,
    ⟨[r###"_77 = copy ((_72 as Continue).0: i32);"###, r###"_71 = std::option::Option::<i32>::Some(copy _77);"###, r###"_8 = move _71;"###], r###"goto -> bb1;"###⟩,
    ⟨[r###"_76 = move ((_72 as Break).0: std::result::Result<!, <__A as analysis::_::_serde::de::MapAccess<'_>>::Error>);"###], r###"_0 = <Result<Config, <__A as MapAccess<'_>>::Error> as FromResidual<Result<!, <__A as MapAccess<'_>>::Error>>>::from_residual(copy _76) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[r###"_80 = discriminant(_3);"###], r###"switchInt(move _80) -> [0: bb64, 1: bb65, otherwise: bb4];"###⟩,
    ⟨[r###"_79 = copy (_78.0: config::Alphabet);"###], r###"goto -> bb66;"###⟩,
    ⟨[r###"_81 = copy ((_3 as Some).0: config::Alphabet);"###, r###"_79 = copy _81;"###], r###"goto -> bb66;"###⟩,
    ⟨[r###"_83 = discriminant(_4);"###], r###"switchInt(move _83) -> [0: bb67, 1: bb68, otherwise: bb4];"###⟩,
    ⟨[r###"_82 = copy (_78.1: usize);"###], r###"goto -> bb69;"###⟩,
    ⟨[r###"_84 = copy ((_4 as Some).0: usize);"###, r###"_82 = copy _84;"###], r###"goto -> bb69;"###⟩,
    ⟨[r###"_86 = discriminant(_5);"###], r###"switchInt(move _86) -> [0: bb70, 1: bb71, otherwise: bb4];"###⟩,
    ⟨[r###"_85 = copy (_78.2: u64);"###], r###"goto -> bb72;"###⟩,
    ⟨[r###"_87 = copy ((_5 as Some).0: u64);"###, r###"_85 = copy _87;"###], r###"goto -> bb72;"###⟩,
    ⟨[r###"_89 = discriminant(_6);"###], r###"switchInt(move _89) -> [0: bb73, 1: bb74, otherwise: bb4];"###⟩,
    ⟨[r###"_88 = copy (_78.3: usize);"###], r###"goto -> bb75;"###⟩,
    ⟨[r###"_90 = copy ((_6 as Some).0: usize);"###, r###"_88 = copy _90;"###], r###"goto -> bb75;"###⟩,
    ⟨[r###"_92 = discriminant(_7);"###], r###"switchInt(move _92) -> [0: bb76, 1: bb77, otherwise: bb4];"###⟩,
    ⟨[r###"_91 = copy (_78.4: bool);"###], r###"goto -> bb78;"###⟩,
    ⟨[r###"_93 = copy ((_7 as Some).0: bool);"###, r###"_91 = copy _93;"###], r###"goto -> bb78;"###⟩,
    ⟨[r###"_95 = discriminant(_8);"###], r###"switchInt(move _95) -> [0: bb79, 1: bb80, otherwise: bb4];"###⟩,
    ⟨[r###"_94 = copy (_78.5: i32);"###], r###"goto -> bb81;"###⟩,
    ⟨[r###"_96 = copy ((_8 as Some).0: i32);"###, r###"_94 = copy _96;"###], r###"goto -> bb81;"###⟩,
    ⟨[r###"_98 = copy _79;"###, r###"_99 = copy _82;"###, r###"_100 = copy _85;"###, r###"_101 = copy _88;"###, r###"_102 = copy _91;"###, r###"_103 = copy _94;"###, r###"_97 = Config { alphabet: move _98, max_product_states: move _99, timeout_ms: move _100, max_repeat: move _101, dot_matches_newline: move _102, ci_exit_code: move _103 };"###, r###"_0 = Result::<Config, <__A as MapAccess<'_>>::Error>::Ok(move _97);"###], r###"drop(_2) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin35166 : Body :=
  ⟨35166, 35173, 35184, r###"const FIELDS: &[&str] = {"###, 1, [
    ⟨[r###"StorageLive(_1);"###, r###"StorageLive(_2);"###, r###"_4 = const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS::promoted[0];"###, r###"_2 = &(*_4);"###, r###"_1 = &(*_2);"###, r###"_0 = move _1 as &[&str] (PointerCoercion(Unsize, Implicit));"###, r###"StorageDead(_2);"###, r###"StorageDead(_1);"###], r###"return;"###⟩]⟩

def pin35186 : Body :=
  ⟨35186, 35190, 35195, r###"const FIELDS::promoted[0]: &[&str; 6] = {"###, 1, [
    ⟨[r###"_1 = [const "alphabet", const "max_product_states", const "timeout_ms", const "max_repeat", const "dot_matches_newline", const "ci_exit_code"];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin35584 : Body :=
  ⟨35584, 35588, 35593, r###"fn config::<impl at src/config.rs:49:1: 49:24>::default() -> Config {"###, 1, [
    ⟨[r###"_1 = Alphabet::Ascii;"###, r###"_0 = Config { alphabet: move _1, max_product_states: const 100000_usize, timeout_ms: const 5000_u64, max_repeat: const 1000_usize, dot_matches_newline: const false, ci_exit_code: const 10_i32 };"###], r###"return;"###⟩]⟩

def pin35792 : Body :=
  ⟨35792, 35872, 35982, r###"fn config::<impl at src/config.rs:62:17: 62:22>::fmt(_1: &ConfigError, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###], r###"switchInt(move _3) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_43 = const "timeout_ms must be greater than zero";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _43) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_42 = const "max_repeat must be greater than zero";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _42) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_41 = const "max_product_states must be greater than zero";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _41) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_40 = const "ci_exit_code must be between 1 and 255";"###], r###"_0 = Formatter::<'_>::write_str(copy _2, move _40) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_22 = &(((*_1) as Parse).0: std::string::String);"###, r###"_23 = &(((*_1) as Parse).1: toml::de::Error);"###, r###"_26 = &_22;"###], r###"_25 = <&std::string::String as thiserror::__private20::AsDisplay<'_>>::as_display(move _26) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &(((*_1) as Read).0: std::string::String);"###, r###"_5 = &(((*_1) as Read).1: std::io::Error);"###, r###"_8 = &_4;"###], r###"_7 = <&std::string::String as thiserror::__private20::AsDisplay<'_>>::as_display(move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_10 = &_5;"###], r###"_9 = <&std::io::Error as thiserror::__private20::AsDisplay<'_>>::as_display(move _10) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_6 = (move _7, move _9);"###, r###"_11 = copy (_6.0: &std::string::String);"###, r###"_12 = copy (_6.1: &std::io::Error);"###, r###"_15 = &_11;"###, r###"_16 = &_12;"###, r###"_14 = (move _15, move _16);"###, r###"_44 = no_retag copy (_14.0: &&std::string::String);"###], r###"_18 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _44) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_45 = no_retag copy (_14.1: &&std::io::Error);"###], r###"_19 = core::fmt::rt::Argument::<'_>::new_display::<&std::io::Error>(copy _45) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_17 = [move _18, move _19];"###, r###"_20 = const b"\x1dfailed to read configuration \xc0\x02: \xc0\x00";"###, r###"_21 = &_17;"###], r###"_13 = Arguments::<'_>::new::<36, 2>(move _20, copy _21) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Formatter::<'_>::write_fmt(copy _2, move _13) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_28 = &_23;"###], r###"_27 = <&toml::de::Error as thiserror::__private20::AsDisplay<'_>>::as_display(move _28) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_24 = (move _25, move _27);"###, r###"_29 = copy (_24.0: &std::string::String);"###, r###"_30 = copy (_24.1: &toml::de::Error);"###, r###"_33 = &_29;"###, r###"_34 = &_30;"###, r###"_32 = (move _33, move _34);"###, r###"_46 = no_retag copy (_32.0: &&std::string::String);"###], r###"_36 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _46) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_47 = no_retag copy (_32.1: &&toml::de::Error);"###], r###"_37 = core::fmt::rt::Argument::<'_>::new_display::<&toml::de::Error>(copy _47) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_35 = [move _36, move _37];"###, r###"_38 = const b"\x16invalid configuration \xc0\x02: \xc0\x00";"###, r###"_39 = &_35;"###], r###"_31 = Arguments::<'_>::new::<29, 2>(move _38, copy _39) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Formatter::<'_>::write_fmt(copy _2, move _31) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin36070 : Body :=
  ⟨36070, 36099, 36149, r###"fn config::<impl at src/config.rs:84:1: 84:12>::load_raw(_1: &Path) -> Result<Config, ConfigError> {"###, 1, [
    ⟨[], r###"_5 = std::fs::read_to_string::<&Path>(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = {closure@src/config.rs:94:57: 94:65} { path: copy _1 };"###], r###"_4 = Result::<std::string::String, std::io::Error>::map_err::<ConfigError, {closure@src/config.rs:94:57: 94:65}>(move _5, move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <Result<std::string::String, ConfigError> as Try>::branch(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_7 = discriminant(_3);"###], r###"switchInt(move _7) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_9 = move ((_3 as Continue).0: std::string::String);"###, r###"_2 = move _9;"###, r###"_12 = &_2;"###], r###"_11 = <std::string::String as Deref>::deref(copy _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move ((_3 as Break).0: std::result::Result<!, config::ConfigError>);"###], r###"_0 = <Result<Config, ConfigError> as FromResidual<Result<!, ConfigError>>>::from_residual(copy _8) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = toml::from_str::<Config>(copy _11) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_13 = {closure@src/config.rs:98:43: 98:51} { path: copy _1 };"###], r###"_0 = Result::<Config, toml::de::Error>::map_err::<ConfigError, {closure@src/config.rs:98:43: 98:51}>(move _10, move _13) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin36151 : Body :=
  ⟨36151, 36160, 36174, r###"fn config::<impl at src/config.rs:84:1: 84:12>::load_raw::{closure#0}(_1: {closure@src/config.rs:94:57: 94:65}, _2: std::io::Error) -> ConfigError {"###, 1, [
    ⟨[r###"_6 = no_retag copy (_1.0: &std::path::Path);"###], r###"_5 = Path::display(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &_5;"###], r###"_3 = <std::path::Display<'_> as ToString>::to_string(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = ConfigError::Read { path: move _3, source: copy _2 };"###], r###"return;"###⟩]⟩

def pin36176 : Body :=
  ⟨36176, 36185, 36199, r###"fn config::<impl at src/config.rs:84:1: 84:12>::load_raw::{closure#1}(_1: {closure@src/config.rs:98:43: 98:51}, _2: toml::de::Error) -> ConfigError {"###, 1, [
    ⟨[r###"_6 = no_retag copy (_1.0: &std::path::Path);"###], r###"_5 = Path::display(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &_5;"###], r###"_3 = <std::path::Display<'_> as ToString>::to_string(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = ConfigError::Parse { path: move _3, source: copy _2 };"###], r###"return;"###⟩]⟩

def pin36201 : Body :=
  ⟨36201, 36218, 36278, r###"fn config::<impl at src/config.rs:84:1: 84:12>::validate(_1: Config) -> Result<Config, ConfigError> {"###, 1, [
    ⟨[r###"_3 = const config::Config::validate::promoted[0];"###, r###"_4 = &(_1.5: i32);"###], r###"_2 = std::ops::RangeInclusive::<i32>::contains::<i32>(move _3, copy _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _2) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_7 = copy (_1.1: usize);"###, r###"_6 = Eq(move _7, const 0_usize);"###], r###"switchInt(move _6) -> [0: bb5, otherwise: bb4];"###⟩,
    ⟨[r###"_5 = ConfigError::InvalidExitCode;"###, r###"_0 = Result::<Config, ConfigError>::Err(move _5);"###], r###"goto -> bb10;"###⟩,
    ⟨[r###"_8 = ConfigError::InvalidStateLimit;"###, r###"_0 = Result::<Config, ConfigError>::Err(move _8);"###], r###"goto -> bb10;"###⟩,
    ⟨[r###"_10 = copy (_1.3: usize);"###, r###"_9 = Eq(move _10, const 0_usize);"###], r###"switchInt(move _9) -> [0: bb7, otherwise: bb6];"###⟩,
    ⟨[r###"_11 = ConfigError::InvalidRepeatLimit;"###, r###"_0 = Result::<Config, ConfigError>::Err(move _11);"###], r###"goto -> bb10;"###⟩,
    ⟨[r###"_13 = copy (_1.2: u64);"###, r###"_12 = Eq(move _13, const 0_u64);"###], r###"switchInt(move _12) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨[r###"_14 = ConfigError::InvalidTimeout;"###, r###"_0 = Result::<Config, ConfigError>::Err(move _14);"###], r###"goto -> bb10;"###⟩,
    ⟨[r###"_0 = Result::<Config, ConfigError>::Ok(copy _1);"###], r###"goto -> bb10;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin36280 : Body :=
  ⟨36280, 36284, 36292, r###"const config::<impl at src/config.rs:84:1: 84:12>::validate::promoted[0]: &std::ops::RangeInclusive<i32> = {"###, 1, [
    ⟨[], r###"_1 = std::ops::RangeInclusive::<i32>::new(const 1_i32, const 255_i32) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin51103 : Body :=
  ⟨51103, 51108, 51120, r###"fn nfa::<impl at src/nfa.rs:10:24: 10:31>::default() -> State {"###, 1, [
    ⟨[], r###"_1 = <Vec<usize> as Default>::default() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = <Vec<Transition> as Default>::default() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = State { epsilon: move _1, transitions: move _2 };"###], r###"return;"###⟩]⟩

def pin51253 : Body :=
  ⟨51253, 51270, 51287, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::from_expr(_1: &Expr) -> Nfa {"###, 1, [
    ⟨[], r###"_3 = Vec::<State>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_2 = nfa::Builder { states: move _3 };"###, r###"_5 = &mut _2;"###], r###"_4 = nfa::Builder::build(move _5, copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_2.0: std::vec::Vec<nfa::State>);"###, r###"_7 = copy (_4.0: usize);"###, r###"_8 = copy (_4.1: usize);"###, r###"_0 = Nfa { states: move _6, start: move _7, accept: move _8 };"###], r###"return;"###⟩]⟩

def pin51490 : Body :=
  ⟨51490, 51496, 51505, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::start_subset(_1: &Nfa) -> Vec<usize> {"###, 1, [
    ⟨[r###"_3 = copy ((*_1).1: usize);"###, r###"_2 = [move _3];"###], r###"_0 = Nfa::epsilon_closure::<[usize; 1]>(copy _1, move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin51507 : Body :=
  ⟨51507, 51564, 51673, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::step(_1: &Nfa, _2: &[usize], _3: char) -> Vec<usize> {"###, 1, [
    ⟨[r###"_6 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_5 = Vec::<State>::len(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = std::vec::from_elem::<bool>(const false, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = <&[usize] as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _8;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_11 = &mut _9;"###], r###"_10 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant(_10);"###], r###"switchInt(move _12) -> [0: bb9, 1: bb8, otherwise: bb7];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_13 = copy ((_10 as Some).0: &usize);"###, r###"_17 = &((*_1).0: std::vec::Vec<nfa::State>);"###, r###"_18 = copy (*_13);"###], r###"_16 = <Vec<State> as std::ops::Index<usize>>::index(move _17, move _18) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_36 = move _7;"###], r###"_0 = Nfa::epsilon_closure::<Vec<usize>>(copy _1, move _36) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_15 = &((*_16).1: std::vec::Vec<nfa::Transition>);"###], r###"_14 = <&Vec<Transition> as IntoIterator>::into_iter(move _15) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_19 = move _14;"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_21 = &mut _19;"###], r###"_20 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _21) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_22 = discriminant(_20);"###], r###"switchInt(move _22) -> [0: bb5, 1: bb14, otherwise: bb7];"###⟩,
    ⟨[r###"_23 = copy ((_20 as Some).0: &nfa::Transition);"###, r###"_25 = &((*_23).0: charset::CharSet);"###], r###"_24 = CharSet::contains(move _25, copy _3) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _24) -> [0: bb12, otherwise: bb16];"###⟩,
    ⟨[r###"_28 = &_4;"###, r###"_29 = copy ((*_23).1: usize);"###], r###"_27 = <Vec<bool> as std::ops::Index<usize>>::index(move _28, move _29) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_26 = copy (*_27);"###], r###"switchInt(move _26) -> [0: bb18, otherwise: bb12];"###⟩,
    ⟨[r###"_31 = &mut _4;"###, r###"_32 = copy ((*_23).1: usize);"###], r###"_30 = <Vec<bool> as IndexMut<usize>>::index_mut(move _31, move _32) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"(*_30) = const true;"###, r###"_34 = &mut _7;"###, r###"_35 = copy ((*_23).1: usize);"###], r###"_33 = Vec::<usize>::push(move _34, move _35) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin51675 : Body :=
  ⟨51675, 51688, 51722, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting(_1: &Nfa, _2: &[usize]) -> bool {"###, 1, [
    ⟨[], r###"_5 = core::slice::<impl [usize]>::windows(copy _2, const 2_usize) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &mut _5;"###], r###"_3 = <Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>(move _4, const ZeroSized: {closure@src/nfa.rs:92:35: 92:43}) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _3) -> [0: bb3, otherwise: bb5];"###⟩,
    ⟨[], r###"_7 = Arguments::<'_>::from_str(const "NFA subsets must be sorted and duplicate-free") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = panic_fmt(move _7) -> unwind unreachable;"###⟩,
    ⟨[r###"_10 = &((*_1).2: usize);"###], r###"_9 = core::slice::<impl [usize]>::binary_search(copy _2, copy _10) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &_9;"###], r###"_0 = Result::<usize, usize>::is_ok(move _8) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin51730 : Body :=
  ⟨51730, 51742, 51762, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}(_1: &mut {closure@src/nfa.rs:92:35: 92:43}, _2: &[usize]) -> bool {"###, 1, [
    ⟨[r###"_4 = const 0_usize;"###, r###"_5 = PtrMetadata(copy _2);"###, r###"_6 = Lt(copy _4, copy _5);"###], r###"assert(move _6, "index out of bounds: the length is {} but the index is {}", move _5, copy _4) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_3 = copy (*_2)[_4];"###, r###"_8 = const 1_usize;"###, r###"_9 = PtrMetadata(copy _2);"###, r###"_10 = Lt(copy _8, copy _9);"###], r###"assert(move _10, "index out of bounds: the length is {} but the index is {}", move _9, copy _8) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = copy (*_2)[_8];"###, r###"_0 = Lt(move _3, move _7);"###], r###"return;"###⟩]⟩

def pin51832 : Body :=
  ⟨51832, 51861, 51937, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::matches(_1: &Nfa, _2: &str) -> bool {"###, 1, [
    ⟨[], r###"_3 = Nfa::start_subset(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = core::str::<impl str>::chars(copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Chars<'_> as IntoIterator>::into_iter(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move _4;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_8 = &mut _6;"###], r###"_7 = <Chars<'_> as Iterator>::next(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_7);"###], r###"switchInt(move _9) -> [0: bb8, 1: bb7, otherwise: bb6];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = copy ((_7 as Some).0: char);"###, r###"_13 = &_3;"###], r###"_12 = <Vec<usize> as Deref>::deref(copy _13) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_17 = &_3;"###], r###"_16 = <Vec<usize> as Deref>::deref(copy _17) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Nfa::step(copy _1, copy _12, copy _10) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_3 = move _11;"###, r###"_15 = &_3;"###], r###"_14 = Vec::<usize>::is_empty(move _15) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _14) -> [0: bb4, otherwise: bb13];"###⟩,
    ⟨[r###"_0 = const false;"###], r###"drop(_3) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Nfa::is_accepting(copy _1, copy _16) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin51939 : Body :=
  ⟨51939, 52009, 52156, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure(_1: &Nfa, _2: I) -> Vec<usize> {"###, 1, [
    ⟨[r###"_5 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_4 = Vec::<State>::len(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = std::vec::from_elem::<bool>(const false, move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <I as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move _7;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_10 = &mut _8;"###], r###"_9 = <<I as IntoIterator>::IntoIter as Iterator>::next(copy _10) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_11 = discriminant(_9);"###], r###"switchInt(move _11) -> [0: bb9, 1: bb8, otherwise: bb7];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_12 = copy ((_9 as Some).0: usize);"###, r###"_15 = &_3;"###], r###"_14 = <Vec<bool> as std::ops::Index<usize>>::index(move _15, copy _12) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_8) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_13 = copy (*_14);"###], r###"switchInt(move _13) -> [0: bb11, otherwise: bb5];"###⟩,
    ⟨[r###"_17 = &mut _3;"###], r###"_16 = <Vec<bool> as IndexMut<usize>>::index_mut(move _17, copy _12) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"(*_16) = const true;"###, r###"_19 = &mut _6;"###], r###"_18 = Vec::<usize>::push(move _19, copy _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_21 = &mut _6;"###], r###"_20 = Vec::<usize>::pop(move _21) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_22 = discriminant(_20);"###], r###"switchInt(move _22) -> [1: bb15, 0: bb24, otherwise: bb7];"###⟩,
    ⟨[r###"_23 = copy ((_20 as Some).0: usize);"###, r###"_27 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_26 = <Vec<State> as std::ops::Index<usize>>::index(move _27, copy _23) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_25 = &((*_26).0: std::vec::Vec<usize>);"###], r###"_24 = <&Vec<usize> as IntoIterator>::into_iter(move _25) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_28 = move _24;"###], r###"goto -> bb18;"###⟩,
    ⟨[r###"_30 = &mut _28;"###], r###"_29 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _30) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_31 = discriminant(_29);"###], r###"switchInt(move _31) -> [0: bb13, 1: bb20, otherwise: bb7];"###⟩,
    ⟨[r###"_32 = copy ((_29 as Some).0: &usize);"###, r###"_35 = &_3;"###, r###"_36 = copy (*_32);"###], r###"_34 = <Vec<bool> as std::ops::Index<usize>>::index(move _35, move _36) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_33 = copy (*_34);"###], r###"switchInt(move _33) -> [0: bb22, otherwise: bb18];"###⟩,
    ⟨[r###"_38 = &mut _3;"###, r###"_39 = copy (*_32);"###], r###"_37 = <Vec<bool> as IndexMut<usize>>::index_mut(move _38, move _39) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"(*_37) = const true;"###, r###"_41 = &mut _6;"###, r###"_42 = copy (*_32);"###], r###"_40 = Vec::<usize>::push(move _41, move _42) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_46 = move _3;"###], r###"_45 = <Vec<bool> as IntoIterator>::into_iter(move _46) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = <std::vec::IntoIter<bool> as Iterator>::enumerate(move _45) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = <Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>(move _44, const ZeroSized: {closure@src/nfa.rs:141:25: 141:44}) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>(move _43) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_6) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin52158 : Body :=
  ⟨52158, 52167, 52176, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}(_1: &mut {closure@src/nfa.rs:141:25: 141:44}, _2: (usize, bool)) -> std::option::Option<usize> {"###, 1, [
    ⟨[r###"_3 = copy (_2.0: usize);"###, r###"_4 = copy (_2.1: bool);"###], r###"_0 = core::bool::<impl bool>::then_some::<usize>(copy _4, copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin52178 : Body :=
  ⟨52178, 52189, 52206, r###"fn nfa::<impl at src/nfa.rs:150:1: 150:13>::state(_1: &mut nfa::Builder) -> usize {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_0 = Vec::<State>::len(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &mut ((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_5 = <State as Default>::default() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = Vec::<State>::push(move _4, move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin52208 : Body :=
  ⟨52208, 52218, 52231, r###"fn nfa::<impl at src/nfa.rs:150:1: 150:13>::epsilon(_1: &mut nfa::Builder, _2: usize, _3: usize) -> () {"###, 1, [
    ⟨[r###"_7 = &mut ((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_6 = <Vec<State> as IndexMut<usize>>::index_mut(move _7, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &mut ((*_6).0: std::vec::Vec<usize>);"###], r###"_4 = Vec::<usize>::push(move _5, copy _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin52233 : Body :=
  ⟨52233, 52249, 52284, r###"fn nfa::<impl at src/nfa.rs:150:1: 150:13>::transition(_1: &mut nfa::Builder, _2: usize, _3: usize, _4: CharSet) -> () {"###, 1, [
    ⟨[r###"_13 = const false;"###, r###"_13 = const true;"###, r###"_6 = &_4;"###], r###"_5 = CharSet::is_empty(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _5) -> [0: bb2, otherwise: bb4];"###⟩,
    ⟨[r###"_10 = &mut ((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_9 = <Vec<State> as IndexMut<usize>>::index_mut(move _10, copy _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &mut ((*_9).1: std::vec::Vec<nfa::Transition>);"###, r###"_13 = const false;"###, r###"_12 = move _4;"###, r###"_11 = Transition { set: move _12, target: copy _3 };"###], r###"_7 = Vec::<Transition>::push(move _8, move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _13) -> [0: bb5, otherwise: bb6];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin52286 : Body :=
  ⟨52286, 52299, 52315, r###"fn nfa::<impl at src/nfa.rs:150:1: 150:13>::empty(_1: &mut nfa::Builder) -> Fragment {"###, 1, [
    ⟨[], r###"_2 = nfa::Builder::state(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = nfa::Builder::state(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = nfa::Builder::epsilon(copy _1, copy _2, copy _3) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Fragment { start: copy _2, end: copy _3 };"###], r###"return;"###⟩]⟩

def pin52317 : Body :=
  ⟨52317, 52449, 52659, r###"fn nfa::<impl at src/nfa.rs:150:1: 150:13>::build(_1: &mut nfa::Builder, _2: &Expr) -> Fragment {"###, 1, [
    ⟨[r###"_3 = &((*_2).0: ast::ExprKind);"###, r###"_4 = discriminant((*_3));"###], r###"switchInt(move _4) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, 6: bb7, 7: bb7, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_50 = &(((*_3) as Repeat).0: std::boxed::Box<ast::Expr>);"###, r###"_51 = &(((*_3) as Repeat).1: usize);"###, r###"_52 = &(((*_3) as Repeat).2: std::option::Option<usize>);"###, r###"_56 = no_retag copy (*_50);"###, r###"_57 = copy (_56.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);"###, r###"_58 = copy _57 as *const () (PtrToPtr);"###, r###"_59 = copy _58 as usize (Transmute);"###, r###"_60 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_61 = BitAnd(copy _59, copy _60);"###, r###"_62 = Eq(copy _61, const 0_usize);"###], r###"assert(copy _62, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _59) -> [success: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_36 = &(((*_3) as Alt).0: std::vec::Vec<ast::Expr>);"###], r###"_37 = nfa::Builder::state(copy _1) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_16 = &(((*_3) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"_18 = <Vec<Expr> as Deref>::deref(copy _16) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_11 = &(((*_3) as CharSet).0: charset::CharSet);"###], r###"_12 = nfa::Builder::state(copy _1) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &(((*_3) as Literal).0: char);"###], r###"_6 = nfa::Builder::state(copy _1) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = nfa::Builder::empty(copy _1) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = nfa::Builder::state(copy _1) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_10 = copy (*_5);"###], r###"_9 = CharSet::singleton(move _10) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = nfa::Builder::transition(copy _1, copy _6, copy _7, move _9) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Fragment { start: copy _6, end: copy _7 };"###], r###"goto -> bb38;"###⟩,
    ⟨[], r###"_13 = nfa::Builder::state(copy _1) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = <CharSet as Clone>::clone(copy _11) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = nfa::Builder::transition(copy _1, copy _12, copy _13, move _15) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Fragment { start: copy _12, end: copy _13 };"###], r###"goto -> bb38;"###⟩,
    ⟨[], r###"_17 = core::slice::<impl [Expr]>::iter(copy _18) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_21 = &mut _17;"###], r###"_20 = <std::slice::Iter<'_, Expr> as Iterator>::next(move _21) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_22 = discriminant(_20);"###], r###"switchInt(move _22) -> [1: bb19, 0: bb20, otherwise: bb1];"###⟩,
    ⟨[r###"_19 = copy ((_20 as Some).0: &ast::Expr);"###], r###"_23 = nfa::Builder::build(copy _1, copy _19) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = nfa::Builder::empty(copy _1) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_25 = move _17;"###], r###"_24 = <std::slice::Iter<'_, Expr> as IntoIterator>::into_iter(move _25) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_26 = move _24;"###], r###"goto -> bb23;"###⟩,
    ⟨[r###"_28 = &mut _26;"###], r###"_27 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _28) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_29 = discriminant(_27);"###], r###"switchInt(move _29) -> [0: bb26, 1: bb25, otherwise: bb1];"###⟩,
    ⟨[r###"_30 = copy ((_27 as Some).0: &ast::Expr);"###], r###"_31 = nfa::Builder::build(copy _1, copy _30) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_0 = copy _23;"###], r###"goto -> bb38;"###⟩,
    ⟨[r###"_33 = copy (_23.1: usize);"###, r###"_34 = copy (_31.0: usize);"###], r###"_32 = nfa::Builder::epsilon(copy _1, move _33, move _34) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_35 = copy (_31.1: usize);"###, r###"(_23.1: usize) = move _35;"###], r###"goto -> bb23;"###⟩,
    ⟨[], r###"_38 = nfa::Builder::state(copy _1) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_39 = <&Vec<Expr> as IntoIterator>::into_iter(copy _36) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_40 = move _39;"###], r###"goto -> bb32;"###⟩,
    ⟨[r###"_42 = &mut _40;"###], r###"_41 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _42) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_43 = discriminant(_41);"###], r###"switchInt(move _43) -> [0: bb35, 1: bb34, otherwise: bb1];"###⟩,
    ⟨[r###"_44 = copy ((_41 as Some).0: &ast::Expr);"###], r###"_45 = nfa::Builder::build(copy _1, copy _44) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Fragment { start: copy _37, end: copy _38 };"###], r###"goto -> bb38;"###⟩,
    ⟨[r###"_47 = copy (_45.0: usize);"###], r###"_46 = nfa::Builder::epsilon(copy _1, copy _37, move _47) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_49 = copy (_45.1: usize);"###], r###"_48 = nfa::Builder::epsilon(copy _1, move _49, copy _38) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_63 = copy _57 as *const () (PtrToPtr);"###, r###"_64 = copy _63 as usize (Transmute);"###, r###"_65 = Eq(copy _64, const 0_usize);"###, r###"_66 = BitAnd(copy _65, const true);"###, r###"_67 = Not(copy _66);"###], r###"assert(copy _67, "null reference produced") -> [success: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_53 = &(*_57);"###, r###"_54 = copy (*_51);"###, r###"_55 = copy (*_52);"###], r###"_0 = nfa::Builder::repeat(copy _1, move _53, move _54, move _55) -> [return: bb38, unwind unreachable];"###⟩]⟩

def pin52661 : Body :=
  ⟨52661, 52751, 52920, r###"fn nfa::<impl at src/nfa.rs:150:1: 150:13>::repeat(_1: &mut nfa::Builder, _2: &Expr, _3: usize, _4: std::option::Option<usize>) -> Fragment {"###, 1, [
    ⟨[], r###"_5 = nfa::Builder::empty(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = std::option::Option::<Fragment>::None;"###, r###"_8 = std::ops::Range::<usize> { start: const 0_usize, end: copy _3 };"###], r###"_7 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _7;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_11 = &mut _9;"###], r###"_10 = <std::ops::Range<usize> as Iterator>::next(copy _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant(_10);"###], r###"switchInt(move _12) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[], r###"_13 = nfa::Builder::build(copy _1, copy _2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_19 = discriminant(_4);"###], r###"switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb5];"###⟩,
    ⟨[r###"_15 = copy (_5.1: usize);"###, r###"_16 = copy (_13.0: usize);"###], r###"_14 = nfa::Builder::epsilon(copy _1, move _15, move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_17 = copy (_13.1: usize);"###, r###"(_5.1: usize) = move _17;"###, r###"_18 = std::option::Option::<Fragment>::Some(copy _13);"###, r###"_6 = move _18;"###], r###"goto -> bb3;"###⟩,
    ⟨[], r###"_36 = nfa::Builder::state(copy _1) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_20 = copy ((_4 as Some).0: usize);"###, r###"_22 = std::ops::Range::<usize> { start: copy _3, end: copy _20 };"###], r###"_21 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _22) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_23 = move _21;"###], r###"goto -> bb13;"###⟩,
    ⟨[r###"_25 = &mut _23;"###], r###"_24 = <std::ops::Range<usize> as Iterator>::next(copy _25) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_26 = discriminant(_24);"###], r###"switchInt(move _26) -> [0: bb16, 1: bb15, otherwise: bb5];"###⟩,
    ⟨[], r###"_27 = nfa::Builder::state(copy _1) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_0 = copy _5;"###], r###"goto -> bb32;"###⟩,
    ⟨[], r###"_28 = nfa::Builder::build(copy _1, copy _2) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_30 = copy (_5.1: usize);"###], r###"_29 = nfa::Builder::epsilon(copy _1, move _30, copy _27) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_32 = copy (_5.1: usize);"###, r###"_33 = copy (_28.0: usize);"###], r###"_31 = nfa::Builder::epsilon(copy _1, move _32, move _33) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_35 = copy (_28.1: usize);"###], r###"_34 = nfa::Builder::epsilon(copy _1, move _35, copy _27) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"(_5.1: usize) = copy _27;"###], r###"goto -> bb13;"###⟩,
    ⟨[r###"_37 = discriminant(_6);"###], r###"switchInt(move _37) -> [0: bb23, 1: bb24, otherwise: bb5];"###⟩,
    ⟨[], r###"_44 = nfa::Builder::build(copy _1, copy _2) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_38 = copy ((_6 as Some).0: nfa::Fragment);"###, r###"_40 = copy (_5.1: usize);"###], r###"_39 = nfa::Builder::epsilon(copy _1, move _40, copy _36) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_42 = copy (_38.1: usize);"###, r###"_43 = copy (_38.0: usize);"###], r###"_41 = nfa::Builder::epsilon(copy _1, move _42, move _43) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"(_5.1: usize) = copy _36;"###, r###"_0 = copy _5;"###], r###"goto -> bb32;"###⟩,
    ⟨[r###"_46 = copy (_5.1: usize);"###], r###"_45 = nfa::Builder::epsilon(copy _1, move _46, copy _36) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_48 = copy (_5.1: usize);"###, r###"_49 = copy (_44.0: usize);"###], r###"_47 = nfa::Builder::epsilon(copy _1, move _48, move _49) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_51 = copy (_44.1: usize);"###], r###"_50 = nfa::Builder::epsilon(copy _1, move _51, copy _36) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_53 = copy (_44.1: usize);"###, r###"_54 = copy (_44.0: usize);"###], r###"_52 = nfa::Builder::epsilon(copy _1, move _53, move _54) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"(_5.1: usize) = copy _36;"###, r###"_0 = copy _5;"###], r###"goto -> bb32;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin52922 : Body :=
  ⟨52922, 52926, 52930, r###"fn parser::<impl at src/parser.rs:7:10: 7:15>::clone(_1: &FrontendErrorKind) -> FrontendErrorKind {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def pin52975 : Body :=
  ⟨52975, 52982, 52988, r###"fn parser::<impl at src/parser.rs:7:34: 7:43>::eq(_1: &FrontendErrorKind, _2: &FrontendErrorKind) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###, r###"_4 = discriminant((*_2));"###, r###"_0 = Eq(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin53033 : Body :=
  ⟨53033, 53047, 53070, r###"fn parser::<impl at src/parser.rs:14:10: 14:15>::clone(_1: &FrontendError) -> FrontendError {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: parser::FrontendErrorKind);"###], r###"_2 = <FrontendErrorKind as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).1: std::string::String);"###], r###"_4 = <std::string::String as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &((*_1).2: usize);"###, r###"_6 = copy (*_7);"###, r###"_9 = &((*_1).3: usize);"###, r###"_8 = copy (*_9);"###, r###"_11 = &((*_1).4: std::option::Option<std::string::String>);"###], r###"_10 = <std::option::Option<std::string::String> as Clone>::clone(copy _11) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_0 = FrontendError { kind: move _2, message: move _4, span_start: move _6, span_end: move _8, hint: move _10 };"###], r###"return;"###⟩]⟩

def pin53573 : Body :=
  ⟨53573, 53583, 53594, r###"fn parser::<impl at src/parser.rs:24:1: 24:19>::new(_1: FrontendErrorKind, _2: impl Into<String>, _3: Span) -> FrontendError {"###, 1, [
    ⟨[], r###"_4 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = copy (_3.0: usize);"###, r###"_6 = copy (_3.1: usize);"###, r###"_7 = std::option::Option::<std::string::String>::None;"###, r###"_0 = FrontendError { kind: copy _1, message: move _4, span_start: move _5, span_end: move _6, hint: move _7 };"###], r###"return;"###⟩]⟩

def pin53596 : Body :=
  ⟨53596, 53602, 53610, r###"fn parser::<impl at src/parser.rs:24:1: 24:19>::syntax(_1: impl Into<String>, _2: Span) -> FrontendError {"###, 1, [
    ⟨[r###"_3 = FrontendErrorKind::Syntax;"###], r###"_0 = FrontendError::new::<impl Into<String>>(move _3, copy _1, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53612 : Body :=
  ⟨53612, 53618, 53626, r###"fn parser::<impl at src/parser.rs:24:1: 24:19>::unsupported(_1: impl Into<String>, _2: Span) -> FrontendError {"###, 1, [
    ⟨[r###"_3 = FrontendErrorKind::Unsupported;"###], r###"_0 = FrontendError::new::<impl Into<String>>(move _3, copy _1, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53628 : Body :=
  ⟨53628, 53635, 53649, r###"fn parser::<impl at src/parser.rs:24:1: 24:19>::with_hint(_1: FrontendError, _2: impl Into<String>) -> FrontendError {"###, 1, [
    ⟨[], r###"_4 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_3 = std::option::Option::<std::string::String>::Some(move _4);"###], r###"drop((_1.4: std::option::Option<std::string::String>)) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"(_1.4: std::option::Option<std::string::String>) = move _3;"###, r###"_0 = move _1;"###], r###"return;"###⟩]⟩

def pin53651 : Body :=
  ⟨53651, 53660, 53688, r###"fn parser::<impl at src/parser.rs:24:1: 24:19>::with_default_hint(_1: FrontendError) -> FrontendError {"###, 1, [
    ⟨[r###"_3 = &(_1.4: std::option::Option<std::string::String>);"###], r###"_2 = std::option::Option::<std::string::String>::is_none(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _2) -> [0: bb5, otherwise: bb2];"###⟩,
    ⟨[r###"_6 = const "run 'regexrel syntax' for the supported subset";"###], r###"_5 = <str as ToOwned>::to_owned(move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_4 = std::option::Option::<std::string::String>::Some(move _5);"###], r###"drop((_1.4: std::option::Option<std::string::String>)) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"(_1.4: std::option::Option<std::string::String>) = move _4;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = move _1;"###], r###"return;"###⟩]⟩

def pin53696 : Body :=
  ⟨53696, 53702, 53711, r###"fn parser::<impl at src/parser.rs:24:1: 24:19>::span(_1: &FrontendError) -> Span {"###, 1, [
    ⟨[r###"_2 = copy ((*_1).2: usize);"###, r###"_3 = copy ((*_1).3: usize);"###], r###"_0 = Span::new(move _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53713 : Body :=
  ⟨53713, 53719, 53730, r###"fn parse(_1: &str, _2: &Config) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[], r###"_3 = parse_inner(copy _1, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>(move _3, FrontendError::with_default_hint) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53732 : Body :=
  ⟨53732, 53807, 53929, r###"fn parse_inner(_1: &str, _2: &Config) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[], r###"_3 = Parser::<'_>::new(copy _1, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &mut _3;"###], r###"_6 = Parser::<'_>::parse_alt(move _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <Result<Expr, FrontendError> as Try>::branch(move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_5);"###], r###"switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = move ((_5 as Continue).0: ast::Expr);"###, r###"_4 = move _10;"###, r###"_12 = &_3;"###], r###"_11 = Parser::<'_>::peek(move _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move ((_5 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _9) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant(_11);"###], r###"switchInt(move _13) -> [1: bb8, 0: bb17, otherwise: bb4];"###⟩,
    ⟨[r###"_14 = copy (((_11 as Some).0: (usize, char)).0: usize);"###, r###"_15 = copy (((_11 as Some).0: (usize, char)).1: char);"###, r###"_21 = &_15;"###, r###"_20 = (move _21,);"###, r###"_36 = no_retag copy (_20.0: &char);"###], r###"_23 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _36) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_22 = [move _23];"###, r###"_24 = const b"\x15unexpected character \xc0\x00";"###, r###"_25 = &_22;"###], r###"_19 = Arguments::<'_>::new::<24, 1>(move _24, copy _25) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = format(move _19) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = must_use::<std::string::String>(move _18) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = char::methods::<impl char>::len_utf8(copy _15) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_29 = AddWithOverflow(copy _14, copy _28);"###], r###"assert(!move (_29.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _14, move _28) -> [success: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_27 = move (_29.0: usize);"###], r###"_26 = Span::new(copy _14, move _27) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = FrontendError::syntax::<std::string::String>(move _17, move _26) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _16);"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_32 = &_4;"###], r###"_31 = validate_anchors(copy _32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = <Result<(), FrontendError> as Try>::branch(move _31) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_33 = discriminant(_30);"###], r###"switchInt(move _33) -> [0: bb20, 1: bb21, otherwise: bb4];"###⟩,
    ⟨[r###"_35 = move _4;"###, r###"_0 = Result::<Expr, FrontendError>::Ok(move _35);"###], r###"drop(_3) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_34 = move ((_30 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _34) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53936 : Body :=
  ⟨53936, 53943, 53955, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::new(_1: &str, _2: &Config) -> Parser<'_> {"###, 1, [
    ⟨[], r###"_4 = core::str::<impl str>::char_indices(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const 0_usize, config: copy _2 };"###], r###"return;"###⟩]⟩

def pin53957 : Body :=
  ⟨53957, 53965, 53982, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::peek(_1: &Parser<'_>) -> std::option::Option<(usize, char)> {"###, 1, [
    ⟨[r###"_4 = &((*_1).1: std::vec::Vec<(usize, char)>);"###], r###"_3 = <Vec<(usize, char)> as Deref>::deref(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = copy ((*_1).2: usize);"###], r###"_2 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _3, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = std::option::Option::<&(usize, char)>::copied(move _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53984 : Body :=
  ⟨53984, 53995, 54018, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::peek_n(_1: &Parser<'_>, _2: usize) -> std::option::Option<(usize, char)> {"###, 1, [
    ⟨[r###"_5 = &((*_1).1: std::vec::Vec<(usize, char)>);"###], r###"_4 = <Vec<(usize, char)> as Deref>::deref(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = copy ((*_1).2: usize);"###, r###"_8 = AddWithOverflow(copy _7, copy _2);"###], r###"assert(!move (_8.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, copy _2) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_8.0: usize);"###], r###"_3 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _4, move _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = std::option::Option::<&(usize, char)>::copied(move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin54020 : Body :=
  ⟨54020, 54031, 54058, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::bump(_1: &mut Parser<'_>) -> std::option::Option<(usize, char)> {"###, 1, [
    ⟨[r###"_2 = &(*_1);"###], r###"_0 = Parser::<'_>::peek(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &_0;"###], r###"_3 = std::option::Option::<(usize, char)>::is_some(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _3) -> [0: bb5, otherwise: bb3];"###⟩,
    ⟨[r###"_5 = AddWithOverflow(copy ((*_1).2: usize), const 1_usize);"###], r###"assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", copy ((*_1).2: usize), const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"((*_1).2: usize) = move (_5.0: usize);"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin54060 : Body :=
  ⟨54060, 54068, 54088, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset(_1: &Parser<'_>) -> usize {"###, 1, [
    ⟨[], r###"_3 = Parser::<'_>::peek(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>(move _3, const ZeroSized: {closure@src/parser.rs:112:18: 112:31}) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = no_retag copy ((*_1).0: &str);"###], r###"_4 = core::str::<impl str>::len(copy _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = std::option::Option::<usize>::unwrap_or(move _2, move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin54090 : Body :=
  ⟨54090, 54096, 54100, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset::{closure#0}(_1: {closure@src/parser.rs:112:18: 112:31}, _2: (usize, char)) -> usize {"###, 1, [
    ⟨[r###"_0 = copy (_2.0: usize);"###], r###"return;"###⟩]⟩

def pin54102 : Body :=
  ⟨54102, 54188, 54395, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_alt(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[r###"_40 = const false;"###, r###"_3 = &(*_1);"###], r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = Box::<[Expr; 1]>::new_uninit() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = Parser::<'_>::parse_concat(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <Result<Expr, FrontendError> as Try>::branch(move _8) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_7);"###], r###"switchInt(move _9) -> [0: bb6, 1: bb7, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_11 = move ((_7 as Continue).0: ast::Expr);"###, r###"_41 = copy (_6.0: std::ptr::Unique<std::mem::MaybeUninit<[ast::Expr; 1]>>) as *const std::mem::MaybeUninit<[ast::Expr; 1]> (BoxDerefTransmute);"###, r###"_42 = copy _41 as *const () (PtrToPtr);"###, r###"_43 = copy _42 as usize (Transmute);"###, r###"_44 = Sub(const <std::mem::MaybeUninit<[ast::Expr; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_45 = BitAnd(copy _43, copy _44);"###, r###"_46 = Eq(copy _45, const 0_usize);"###], r###"assert(copy _46, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[ast::Expr; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _43) -> [success: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move ((_7 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _10) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_6) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_40 = const true;"###], r###"goto -> bb10;"###⟩,
    ⟨[r###"_14 = &(*_1);"###], r###"_13 = Parser::<'_>::peek(move _14) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_15 = discriminant(_13);"###], r###"switchInt(move _15) -> [1: bb13, 0: bb12, otherwise: bb5];"###⟩,
    ⟨[r###"_12 = const false;"###], r###"goto -> bb15;"###⟩,
    ⟨[], r###"switchInt(copy (((_13 as Some).0: (usize, char)).1: char)) -> [124: bb14, otherwise: bb12];"###⟩,
    ⟨[r###"_12 = const true;"###], r###"goto -> bb15;"###⟩,
    ⟨[], r###"switchInt(move _12) -> [0: bb23, otherwise: bb16];"###⟩,
    ⟨[], r###"_16 = Parser::<'_>::bump(copy _1) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_18 = &mut _4;"###], r###"_20 = Parser::<'_>::parse_concat(copy _1) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_19 = <Result<Expr, FrontendError> as Try>::branch(move _20) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_21 = discriminant(_19);"###], r###"switchInt(move _21) -> [0: bb20, 1: bb21, otherwise: bb5];"###⟩,
    ⟨[r###"_23 = move ((_19 as Continue).0: ast::Expr);"###], r###"_17 = Vec::<Expr>::push(move _18, copy _23) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_22 = move ((_19 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _22) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_28 = &_4;"###], r###"_27 = <Vec<Expr> as Deref>::deref(move _28) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = core::slice::<impl [Expr]>::last(copy _27) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>(move _26, const ZeroSized: {closure@src/parser.rs:123:39: 123:45}) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = std::option::Option::<usize>::unwrap_or(move _25, copy _2) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_31 = &_4;"###], r###"_30 = Vec::<Expr>::len(move _31) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_29 = Eq(move _30, const 1_usize);"###], r###"switchInt(move _29) -> [0: bb32, otherwise: bb29];"###⟩,
    ⟨[r###"_34 = &mut _4;"###], r###"_33 = Vec::<Expr>::pop(move _34) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_35 = const "one branch";"###], r###"_32 = std::option::Option::<Expr>::expect(move _33, move _35) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _32);"###], r###"goto -> bb35;"###⟩,
    ⟨[r###"_40 = const false;"###, r###"_38 = move _4;"###, r###"_37 = ExprKind::Alt(move _38);"###], r###"_39 = Span::new(copy _2, copy _24) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = Expr::new(move _37, move _39) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _36);"###], r###"goto -> bb35;"###⟩,
    ⟨[], r###"switchInt(copy _40) -> [0: bb36, otherwise: bb39];"###⟩,
    ⟨[r###"_40 = const false;"###], r###"goto -> bb38;"###⟩,
    ⟨[r###"_40 = const false;"###], r###"goto -> bb38;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_47 = copy _41 as *const () (PtrToPtr);"###, r###"_48 = copy _47 as usize (Transmute);"###, r###"_49 = Ne(const <std::mem::MaybeUninit<[ast::Expr; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_50 = Eq(copy _48, const 0_usize);"###, r###"_51 = BitAnd(copy _50, copy _49);"###, r###"_52 = Not(copy _51);"###], r###"assert(copy _52, "null pointer dereference occurred") -> [success: bb41, unwind unreachable];"###⟩,
    ⟨[r###"(((*_41).1: std::mem::ManuallyDrop<[ast::Expr; 1]>).0: [ast::Expr; 1]) = [copy _11];"###, r###"_5 = move _6;"###], r###"_4 = std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>(move _5) -> [return: bb9, unwind unreachable];"###⟩]⟩

def pin54401 : Body :=
  ⟨54401, 54405, 54409, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_alt::{closure#0}(_1: {closure@src/parser.rs:123:39: 123:45}, _2: &Expr) -> usize {"###, 1, [
    ⟨[r###"_0 = copy (((*_2).1: ast::Span).1: usize);"###], r###"return;"###⟩]⟩

def pin54411 : Body :=
  ⟨54411, 54473, 54641, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_concat(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[r###"_35 = const false;"###, r###"_3 = &(*_1);"###], r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = Vec::<Expr>::new() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_35 = const true;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_6 = &(*_1);"###], r###"_5 = Parser::<'_>::peek(move _6) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_7 = discriminant(_5);"###], r###"switchInt(move _7) -> [1: bb5, 0: bb16, otherwise: bb12];"###⟩,
    ⟨[r###"_8 = copy (((_5 as Some).0: (usize, char)).1: char);"###], r###"switchInt(copy _8) -> [41: bb7, 124: bb7, otherwise: bb6];"###⟩,
    ⟨[r###"_9 = const false;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_9 = const true;"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"switchInt(move _9) -> [0: bb9, otherwise: bb16];"###⟩,
    ⟨[r###"_11 = &mut _4;"###], r###"_13 = Parser::<'_>::parse_repeat(copy _1) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = <Result<Expr, FrontendError> as Try>::branch(move _13) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_14 = discriminant(_12);"###], r###"switchInt(move _14) -> [0: bb13, 1: bb14, otherwise: bb12];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_16 = move ((_12 as Continue).0: ast::Expr);"###], r###"_10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_15 = move ((_12 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _15) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_21 = &_4;"###], r###"_20 = <Vec<Expr> as Deref>::deref(move _21) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_19 = core::slice::<impl [Expr]>::last(copy _20) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>(move _19, const ZeroSized: {closure@src/parser.rs:140:36: 140:42}) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = std::option::Option::<usize>::unwrap_or(move _18, copy _2) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_23 = &_4;"###], r###"_22 = Vec::<Expr>::len(move _23) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _22) -> [0: bb24, 1: bb23, otherwise: bb22];"###⟩,
    ⟨[r###"_35 = const false;"###, r###"_33 = move _4;"###, r###"_32 = ExprKind::Concat(move _33);"###], r###"_34 = Span::new(copy _2, copy _17) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_29 = &mut _4;"###], r###"_28 = Vec::<Expr>::pop(move _29) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_25 = ExprKind::Empty;"###], r###"_26 = Span::new(copy _2, copy _2) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = Expr::new(move _25, move _26) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _24);"###], r###"goto -> bb31;"###⟩,
    ⟨[r###"_30 = const "one part";"###], r###"_27 = std::option::Option::<Expr>::expect(move _28, move _30) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _27);"###], r###"goto -> bb31;"###⟩,
    ⟨[], r###"_31 = Expr::new(move _32, move _34) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _31);"###], r###"goto -> bb31;"###⟩,
    ⟨[], r###"switchInt(copy _35) -> [0: bb32, otherwise: bb35];"###⟩,
    ⟨[r###"_35 = const false;"###], r###"goto -> bb34;"###⟩,
    ⟨[r###"_35 = const false;"###], r###"goto -> bb34;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb32, unwind unreachable];"###⟩]⟩

def pin54647 : Body :=
  ⟨54647, 54651, 54655, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_concat::{closure#0}(_1: {closure@src/parser.rs:140:36: 140:42}, _2: &Expr) -> usize {"###, 1, [
    ⟨[r###"_0 = copy (((*_2).1: ast::Span).1: usize);"###], r###"return;"###⟩]⟩

def pin54657 : Body :=
  ⟨54657, 54805, 55124, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_repeat(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[r###"_88 = const false;"###], r###"_4 = Parser::<'_>::parse_atom(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <Result<Expr, FrontendError> as Try>::branch(move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = discriminant(_3);"###], r###"switchInt(move _5) -> [0: bb4, 1: bb5, otherwise: bb3];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_7 = move ((_3 as Continue).0: ast::Expr);"###, r###"_88 = const true;"###, r###"_2 = move _7;"###, r###"_12 = &(*_1);"###], r###"_11 = Parser::<'_>::peek(move _12) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move ((_3 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _6) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant(_11);"###], r###"switchInt(move _13) -> [1: bb7, 0: bb8, otherwise: bb3];"###⟩,
    ⟨[r###"_9 = copy (((_11 as Some).0: (usize, char)).0: usize);"###, r###"_10 = copy (((_11 as Some).0: (usize, char)).1: char);"###], r###"switchInt(copy _10) -> [42: bb13, 43: bb12, 63: bb11, 123: bb10, otherwise: bb9];"###⟩,
    ⟨[r###"_88 = const false;"###, r###"_8 = move _2;"###, r###"_0 = Result::<Expr, FrontendError>::Ok(move _8);"###], r###"goto -> bb61;"###⟩,
    ⟨[r###"_88 = const false;"###, r###"_35 = move _2;"###, r###"_0 = Result::<Expr, FrontendError>::Ok(move _35);"###], r###"goto -> bb61;"###⟩,
    ⟨[], r###"_31 = Parser::<'_>::parse_braced_quantifier(copy _1) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = Parser::<'_>::bump(copy _1) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = Parser::<'_>::bump(copy _1) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_19 = std::option::Option::<usize>::None;"###, r###"_21 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_20 = move (_21.0: usize);"###, r###"_17 = (const 0_usize, move _19, move _20);"###], r###"goto -> bb24;"###⟩,
    ⟨[r###"_23 = std::option::Option::<usize>::None;"###, r###"_25 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_24 = move (_25.0: usize);"###, r###"_17 = (const 1_usize, move _23, move _24);"###], r###"goto -> bb24;"###⟩,
    ⟨[r###"_27 = std::option::Option::<usize>::Some(const 1_usize);"###, r###"_29 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_29.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _9, const 1_usize) -> [success: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_28 = move (_29.0: usize);"###, r###"_17 = (const 0_usize, move _27, move _28);"###], r###"goto -> bb24;"###⟩,
    ⟨[], r###"_30 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch(move _31) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_32 = discriminant(_30);"###], r###"switchInt(move _32) -> [0: bb22, 1: bb23, otherwise: bb3];"###⟩,
    ⟨[r###"_34 = copy ((_30 as Continue).0: (usize, std::option::Option<usize>, usize));"###, r###"_17 = copy _34;"###], r###"goto -> bb24;"###⟩,
    ⟨[r###"_33 = move ((_30 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _33) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[r###"_14 = copy (_17.0: usize);"###, r###"_15 = copy (_17.1: std::option::Option<usize>);"###, r###"_16 = copy (_17.2: usize);"###, r###"_37 = &(*_1);"###], r###"_36 = Parser::<'_>::peek(move _37) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_38 = discriminant(_36);"###], r###"switchInt(move _38) -> [1: bb26, 0: bb36, otherwise: bb3];"###⟩,
    ⟨[], r###"switchInt(copy (((_36 as Some).0: (usize, char)).1: char)) -> [63: bb27, 43: bb27, otherwise: bb36];"###⟩,
    ⟨[r###"_39 = copy (((_36 as Some).0: (usize, char)).0: usize);"###, r###"_40 = copy (((_36 as Some).0: (usize, char)).1: char);"###, r###"_47 = &_40;"###, r###"_46 = (move _47,);"###, r###"_86 = no_retag copy (_46.0: &char);"###], r###"_49 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _86) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_48 = [move _49];"###, r###"_50 = const b"%lazy or possessive quantifier suffix \xc0\x11 is not supported\x00";"###, r###"_51 = &_48;"###], r###"_45 = Arguments::<'_>::new::<58, 1>(move _50, copy _51) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = format(move _45) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = must_use::<std::string::String>(move _44) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_54 = AddWithOverflow(copy _39, const 1_usize);"###], r###"assert(!move (_54.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _39, const 1_usize) -> [success: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_53 = move (_54.0: usize);"###], r###"_52 = Span::new(copy _39, move _53) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = FrontendError::unsupported::<std::string::String>(move _43, move _52) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"_41 = FrontendError::with_hint::<&str>(move _42, const "remove the suffix; language relations ignore backtracking preference") -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _41);"###], r###"goto -> bb61;"###⟩,
    ⟨[r###"_57 = &(*_1);"###], r###"_56 = Parser::<'_>::peek(move _57) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_58 = discriminant(_56);"###], r###"switchInt(move _58) -> [1: bb39, 0: bb38, otherwise: bb3];"###⟩,
    ⟨[r###"_55 = const false;"###], r###"goto -> bb41;"###⟩,
    ⟨[], r###"switchInt(copy (((_56 as Some).0: (usize, char)).1: char)) -> [42: bb40, 43: bb40, 63: bb40, 123: bb40, otherwise: bb38];"###⟩,
    ⟨[r###"_55 = const true;"###], r###"goto -> bb41;"###⟩,
    ⟨[], r###"switchInt(move _55) -> [0: bb53, otherwise: bb42];"###⟩,
    ⟨[r###"_63 = &(*_1);"###], r###"_62 = Parser::<'_>::peek(move _63) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_64 = const "checked above";"###], r###"_61 = std::option::Option::<(usize, char)>::expect(move _62, move _64) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_59 = copy (_61.0: usize);"###, r###"_60 = copy (_61.1: char);"###, r###"_70 = &_60;"###, r###"_69 = (move _70,);"###, r###"_87 = no_retag copy (_69.0: &char);"###], r###"_72 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _87) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_71 = [move _72];"###, r###"_73 = const b",multiple quantifiers are not allowed; found \xc0\x00";"###, r###"_74 = &_71;"###], r###"_68 = Arguments::<'_>::new::<47, 1>(move _73, copy _74) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_67 = format(move _68) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_66 = must_use::<std::string::String>(move _67) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"_77 = char::methods::<impl char>::len_utf8(copy _60) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_78 = AddWithOverflow(copy _59, copy _77);"###], r###"assert(!move (_78.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _59, move _77) -> [success: bb50, unwind unreachable];"###⟩,
    ⟨[r###"_76 = move (_78.0: usize);"###], r###"_75 = Span::new(copy _59, move _76) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_65 = FrontendError::syntax::<std::string::String>(move _66, move _75) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _65);"###], r###"goto -> bb61;"###⟩,
    ⟨[r###"_80 = copy (_2.1: ast::Span);"###], r###"_81 = Span::new(copy _9, copy _16) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"_79 = Span::join(move _80, move _81) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_88 = const false;"###, r###"_85 = move _2;"###], r###"_84 = Box::<Expr>::new(move _85) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[r###"_83 = ExprKind::Repeat { expr: move _84, min: copy _14, max: copy _15 };"###], r###"_82 = Expr::new(move _83, copy _79) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _82);"###, r###"_88 = const false;"###], r###"goto -> bb59;"###⟩,
    ⟨[r###"_88 = const false;"###], r###"goto -> bb59;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _88) -> [0: bb58, otherwise: bb60];"###⟩]⟩

def pin55151 : Body :=
  ⟨55151, 55368, 55770, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier(_1: &mut Parser<'_>) -> Result<(usize, std::option::Option<usize>, usize), FrontendError> {"###, 1, [
    ⟨[], r###"_4 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = const "opening brace";"###], r###"_3 = std::option::Option::<(usize, char)>::expect(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_2 = copy (_3.0: usize);"###], r###"_10 = Parser::<'_>::parse_number(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_11 = discriminant(_9);"###], r###"switchInt(move _11) -> [0: bb6, 1: bb7, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_13 = copy ((_9 as Continue).0: std::option::Option<usize>);"###, r###"_15 = &_2;"###, r###"_16 = &(*_1);"###, r###"_14 = {closure@src/parser.rs:200:51: 200:53} { start: move _15, self: move _16 };"###], r###"_8 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>(copy _13, move _14) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move ((_9 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <Result<usize, FrontendError> as Try>::branch(move _8) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant(_7);"###], r###"switchInt(move _17) -> [0: bb10, 1: bb11, otherwise: bb5];"###⟩,
    ⟨[r###"_19 = copy ((_7 as Continue).0: usize);"###, r###"_6 = copy _19;"###, r###"_22 = &(*_1);"###], r###"_21 = Parser::<'_>::peek(move _22) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_18 = move ((_7 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _18) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[r###"_23 = discriminant(_21);"###], r###"switchInt(move _23) -> [0: bb14, 1: bb13, otherwise: bb5];"###⟩,
    ⟨[], r###"switchInt(copy (((_21 as Some).0: (usize, char)).1: char)) -> [125: bb17, 44: bb16, otherwise: bb15];"###⟩,
    ⟨[r###"_119 = no_retag copy ((*_1).0: &str);"###], r###"_48 = core::str::<impl str>::len(copy _119) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_30 = copy (((_21 as Some).0: (usize, char)).0: usize);"###, r###"_31 = copy (((_21 as Some).0: (usize, char)).1: char);"###, r###"_37 = &_31;"###, r###"_36 = (move _37,);"###, r###"_120 = no_retag copy (_36.0: &char);"###], r###"_39 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _120) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_20 = std::option::Option::<usize>::Some(copy _6);"###], r###"goto -> bb34;"###⟩,
    ⟨[], r###"_26 = Parser::<'_>::parse_number(copy _1) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = <Result<std::option::Option<usize>, FrontendError> as Try>::branch(move _26) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_27 = discriminant(_25);"###], r###"switchInt(move _27) -> [0: bb21, 1: bb22, otherwise: bb5];"###⟩,
    ⟨[r###"_29 = copy ((_25 as Continue).0: std::option::Option<usize>);"###, r###"_20 = copy _29;"###], r###"goto -> bb34;"###⟩,
    ⟨[r###"_28 = move ((_25 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _28) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[r###"_38 = [move _39];"###, r###"_40 = const b"\x1bexpected \',\' or \'}\', found \xc0\x00";"###, r###"_41 = &_38;"###], r###"_35 = Arguments::<'_>::new::<30, 1>(move _40, copy _41) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = format(move _35) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_33 = must_use::<std::string::String>(move _34) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = char::methods::<impl char>::len_utf8(copy _31) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_45 = AddWithOverflow(copy _30, copy _44);"###], r###"assert(!move (_45.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _30, move _44) -> [success: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_43 = move (_45.0: usize);"###], r###"_42 = Span::new(copy _30, move _43) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = FrontendError::syntax::<std::string::String>(move _33, move _42) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _32);"###], r###"goto -> bb77;"###⟩,
    ⟨[], r###"_47 = Span::new(copy _2, move _48) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = FrontendError::syntax::<&str>(const "unterminated repetition", move _47) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _46);"###], r###"goto -> bb77;"###⟩,
    ⟨[], r###"_53 = Parser::<'_>::bump(copy _1) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_55 = &_2;"###, r###"_121 = no_retag copy ((*_1).0: &str);"###, r###"_54 = {closure@src/parser.rs:228:58: 228:60} { start: move _55, self__input: copy _121 };"###], r###"_52 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>(move _53, move _54) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_51 = <Result<(usize, char), FrontendError> as Try>::branch(move _52) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_56 = discriminant(_51);"###], r###"switchInt(move _56) -> [0: bb38, 1: bb39, otherwise: bb5];"###⟩,
    ⟨[r###"_58 = copy ((_51 as Continue).0: (usize, char));"###, r###"_49 = copy (_58.0: usize);"###, r###"_50 = copy (_58.1: char);"###, r###"_59 = Ne(copy _50, const '}');"###], r###"switchInt(move _59) -> [0: bb49, otherwise: bb40];"###⟩,
    ⟨[r###"_57 = move ((_51 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[r###"_65 = &_50;"###, r###"_64 = (move _65,);"###, r###"_122 = no_retag copy (_64.0: &char);"###], r###"_67 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _122) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_66 = [move _67];"###, r###"_68 = const b"\x14expected \'}\', found \xc0\x00";"###, r###"_69 = &_66;"###], r###"_63 = Arguments::<'_>::new::<23, 1>(move _68, copy _69) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_62 = format(move _63) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_61 = must_use::<std::string::String>(move _62) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"_72 = char::methods::<impl char>::len_utf8(copy _50) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_73 = AddWithOverflow(copy _49, copy _72);"###], r###"assert(!move (_73.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, move _72) -> [success: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_71 = move (_73.0: usize);"###], r###"_70 = Span::new(copy _49, move _71) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_60 = FrontendError::syntax::<std::string::String>(move _61, move _70) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _60);"###], r###"goto -> bb77;"###⟩,
    ⟨[r###"_74 = discriminant(_20);"###], r###"switchInt(move _74) -> [1: bb51, 0: bb50, otherwise: bb5];"###⟩,
    ⟨[r###"_123 = no_retag copy ((*_1).3: &config::Config);"###, r###"_99 = copy ((*_123).3: usize);"###, r###"_98 = Gt(copy _6, move _99);"###], r###"switchInt(move _98) -> [0: bb75, otherwise: bb66];"###⟩,
    ⟨[r###"_75 = copy ((_20 as Some).0: usize);"###, r###"_76 = Lt(copy _75, copy _6);"###], r###"switchInt(move _76) -> [0: bb56, otherwise: bb52];"###⟩,
    ⟨[r###"_80 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_80.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb53, unwind unreachable];"###⟩,
    ⟨[r###"_79 = move (_80.0: usize);"###], r###"_78 = Span::new(copy _2, move _79) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"_77 = FrontendError::syntax::<&str>(const "repetition upper bound is smaller than lower bound", move _78) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _77);"###], r###"goto -> bb77;"###⟩,
    ⟨[r###"_124 = no_retag copy ((*_1).3: &config::Config);"###, r###"_82 = copy ((*_124).3: usize);"###, r###"_81 = Gt(copy _75, move _82);"###], r###"switchInt(move _81) -> [0: bb75, otherwise: bb57];"###⟩,
    ⟨[r###"_125 = no_retag copy ((*_1).3: &config::Config);"###, r###"_88 = &((*_125).3: usize);"###, r###"_89 = &_75;"###, r###"_87 = (move _88, move _89);"###, r###"_126 = no_retag copy (_87.1: &usize);"###], r###"_91 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _126) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_127 = no_retag copy (_87.0: &usize);"###], r###"_92 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _127) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[r###"_90 = [move _91, move _92];"###, r###"_93 = const b"\x17repetition upper bound \xc0\x1f exceeds configured max_repeat \xc0\x00";"###, r###"_94 = &_90;"###], r###"_86 = Arguments::<'_>::new::<59, 2>(move _93, copy _94) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[], r###"_85 = format(move _86) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_84 = must_use::<std::string::String>(move _85) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[r###"_97 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_97.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb63, unwind unreachable];"###⟩,
    ⟨[r###"_96 = move (_97.0: usize);"###], r###"_95 = Span::new(copy _2, move _96) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[], r###"_83 = FrontendError::unsupported::<std::string::String>(move _84, move _95) -> [return: bb65, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _83);"###], r###"goto -> bb77;"###⟩,
    ⟨[r###"_128 = no_retag copy ((*_1).3: &config::Config);"###, r###"_105 = &((*_128).3: usize);"###, r###"_106 = &_6;"###, r###"_104 = (move _105, move _106);"###, r###"_129 = no_retag copy (_104.1: &usize);"###], r###"_108 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _129) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[r###"_130 = no_retag copy (_104.0: &usize);"###], r###"_109 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _130) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[r###"_107 = [move _108, move _109];"###, r###"_110 = const b"\x17repetition lower bound \xc0\x1f exceeds configured max_repeat \xc0\x00";"###, r###"_111 = &_107;"###], r###"_103 = Arguments::<'_>::new::<59, 2>(move _110, copy _111) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨[], r###"_102 = format(move _103) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_101 = must_use::<std::string::String>(move _102) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[r###"_114 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_114.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb72, unwind unreachable];"###⟩,
    ⟨[r###"_113 = move (_114.0: usize);"###], r###"_112 = Span::new(copy _2, move _113) -> [return: bb73, unwind unreachable];"###⟩,
    ⟨[], r###"_100 = FrontendError::unsupported::<std::string::String>(move _101, move _112) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _100);"###], r###"goto -> bb77;"###⟩,
    ⟨[r###"_116 = copy _20;"###, r###"_118 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_118.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb76, unwind unreachable];"###⟩,
    ⟨[r###"_117 = move (_118.0: usize);"###, r###"_115 = (copy _6, move _116, move _117);"###, r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Ok(move _115);"###], r###"goto -> bb77;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin55812 : Body :=
  ⟨55812, 55823, 55845, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier::{closure#0}(_1: {closure@src/parser.rs:200:51: 200:53}) -> FrontendError {"###, 1, [
    ⟨[r###"_6 = no_retag copy (_1.0: &usize);"###, r###"_4 = copy (*_6);"###, r###"_7 = no_retag copy (_1.1: &parser::Parser<'_>);"###], r###"_5 = Parser::<'_>::current_offset(copy _7) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = Span::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = FrontendError::syntax::<&str>(const "expected a decimal lower bound after '{'", move _3) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = FrontendError::with_hint::<&str>(move _2, const "use forms such as {2}, {2,}, or {2,5}") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin55859 : Body :=
  ⟨55859, 55869, 55887, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier::{closure#1}(_1: {closure@src/parser.rs:228:58: 228:60}) -> FrontendError {"###, 1, [
    ⟨[r###"_5 = no_retag copy (_1.0: &usize);"###, r###"_3 = copy (*_5);"###, r###"_6 = no_retag copy (_1.1: &str);"###], r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = FrontendError::syntax::<&str>(const "unterminated repetition", move _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin55894 : Body :=
  ⟨55894, 55954, 56045, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number(_1: &mut Parser<'_>) -> Result<std::option::Option<usize>, FrontendError> {"###, 1, [
    ⟨[r###"_3 = &(*_1);"###], r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = const 0_usize;"###, r###"_5 = const false;"###], r###"goto -> bb2;"###⟩,
    ⟨[r###"_7 = &(*_1);"###], r###"_6 = Parser::<'_>::peek(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_6);"###], r###"switchInt(move _8) -> [1: bb4, 0: bb14, otherwise: bb11];"###⟩,
    ⟨[r###"_9 = copy (((_6 as Some).0: (usize, char)).0: usize);"###, r###"_10 = copy (((_6 as Some).0: (usize, char)).1: char);"###], r###"_12 = char::methods::<impl char>::to_digit(copy _10, const 10_u32) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant(_12);"###], r###"switchInt(move _13) -> [1: bb6, 0: bb14, otherwise: bb11];"###⟩,
    ⟨[r###"_11 = copy ((_12 as Some).0: u32);"###, r###"_5 = const true;"###, r###"_18 = copy _4;"###], r###"_17 = core::num::<impl usize>::checked_mul(move _18, const 10_usize) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_20 = &_11;"###, r###"_19 = {closure@src/parser.rs:281:27: 281:34} { digit: move _20 };"###], r###"_16 = std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>(move _17, move _19) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_22 = &_2;"###, r###"_23 = &_9;"###, r###"_24 = &_10;"###, r###"_21 = {closure@src/parser.rs:282:29: 282:31} { start: move _22, offset: move _23, ch: move _24 };"###], r###"_15 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>(move _16, move _21) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Result<usize, FrontendError> as Try>::branch(move _15) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_25 = discriminant(_14);"###], r###"switchInt(move _25) -> [0: bb12, 1: bb13, otherwise: bb11];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_27 = copy ((_14 as Continue).0: usize);"###, r###"_4 = copy _27;"###], r###"_28 = Parser::<'_>::bump(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_26 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _26) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_30 = copy _5;"###, r###"_31 = copy _4;"###], r###"_29 = core::bool::<impl bool>::then_some::<usize>(move _30, move _31) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<std::option::Option<usize>, FrontendError>::Ok(move _29);"###], r###"goto -> bb16;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin56047 : Body :=
  ⟨56047, 56055, 56065, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#0}(_1: {closure@src/parser.rs:281:27: 281:34}, _2: usize) -> std::option::Option<usize> {"###, 1, [
    ⟨[r###"_5 = no_retag copy (_1.0: &u32);"###, r###"_4 = copy (*_5);"###, r###"_3 = move _4 as usize (IntToInt);"###], r###"_0 = core::num::<impl usize>::checked_add(copy _2, move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin56067 : Body :=
  ⟨56067, 56084, 56115, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#1}(_1: {closure@src/parser.rs:282:29: 282:31}) -> FrontendError {"###, 1, [
    ⟨[r###"_10 = no_retag copy (_1.0: &usize);"###, r###"_4 = copy (*_10);"###, r###"_11 = no_retag copy (_1.1: &usize);"###, r###"_6 = copy (*_11);"###, r###"_12 = no_retag copy (_1.2: &char);"###, r###"_8 = copy (*_12);"###], r###"_7 = char::methods::<impl char>::len_utf8(move _8) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_9 = AddWithOverflow(copy _6, copy _7);"###], r###"assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _6, move _7) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = move (_9.0: usize);"###], r###"_3 = Span::new(move _4, move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = FrontendError::syntax::<&str>(const "repetition bound overflows the representable range", move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = FrontendError::with_hint::<&str>(move _2, const "use a smaller bound no greater than the platform usize maximum") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin56131 : Body :=
  ⟨56131, 56278, 56626, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_atom(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[], r###"_6 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_88 = no_retag copy ((*_1).0: &str);"###, r###"_7 = {closure@src/parser.rs:295:50: 295:52} { self__input: copy _88 };"###], r###"_5 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>(move _6, move _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<(usize, char), FrontendError> as Try>::branch(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_4);"###], r###"switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = copy ((_4 as Continue).0: (usize, char));"###, r###"_2 = copy (_10.0: usize);"###, r###"_3 = copy (_10.1: char);"###], r###"_12 = char::methods::<impl char>::len_utf8(copy _3) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move ((_4 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _9) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[r###"_13 = AddWithOverflow(copy _2, copy _12);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _2, move _12) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_13.0: usize);"###], r###"switchInt(copy _3) -> [40: bb17, 91: bb16, 46: bb15, 92: bb14, 94: bb13, 36: bb12, 42: bb11, 43: bb11, 63: bb11, 123: bb11, 41: bb10, otherwise: bb9];"###⟩,
    ⟨[r###"_86 = &(*_1);"###], r###"_87 = Span::new(copy _2, copy _11) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨[], r###"_85 = Span::new(copy _2, copy _11) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[r###"_78 = &_3;"###, r###"_77 = (move _78,);"###, r###"_89 = no_retag copy (_77.0: &char);"###], r###"_80 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _89) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[r###"_71 = ExprKind::AnchorEnd;"###], r###"_72 = Span::new(copy _2, copy _11) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[r###"_68 = ExprKind::AnchorStart;"###], r###"_69 = Span::new(copy _2, copy _11) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Parser::<'_>::parse_escape(copy _1, const false) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[r###"_90 = no_retag copy ((*_1).3: &config::Config);"###, r###"_64 = copy ((*_90).0: config::Alphabet);"###, r###"_91 = no_retag copy ((*_1).3: &config::Config);"###, r###"_65 = copy ((*_91).4: bool);"###], r###"_63 = CharSet::any(move _64, move _65) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Parser::<'_>::parse_class(copy _1, copy _2) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[r###"_16 = &(*_1);"###], r###"_15 = Parser::<'_>::peek(move _16) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant(_15);"###], r###"switchInt(move _17) -> [1: bb20, 0: bb19, otherwise: bb4];"###⟩,
    ⟨[r###"_14 = const false;"###], r###"goto -> bb22;"###⟩,
    ⟨[], r###"switchInt(copy (((_15 as Some).0: (usize, char)).1: char)) -> [63: bb21, otherwise: bb19];"###⟩,
    ⟨[r###"_14 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[], r###"switchInt(move _14) -> [0: bb30, otherwise: bb23];"###⟩,
    ⟨[r###"_21 = &(*_1);"###], r###"_20 = Parser::<'_>::peek(move _21) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_22 = const "checked above";"###], r###"_19 = std::option::Option::<(usize, char)>::expect(move _20, move _22) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_18 = copy (_19.0: usize);"###, r###"_27 = AddWithOverflow(copy _18, const 1_usize);"###], r###"assert(!move (_27.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _18, const 1_usize) -> [success: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_26 = move (_27.0: usize);"###], r###"_25 = Span::new(copy _2, move _26) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = FrontendError::unsupported::<&str>(const "lookaround, inline flags, and non-capturing group prefixes are not supported", move _25) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = FrontendError::with_hint::<&str>(move _24, const "use a plain capturing group; capture identity has no semantic effect") -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _23);"###], r###"goto -> bb71;"###⟩,
    ⟨[], r###"_30 = Parser::<'_>::parse_alt(copy _1) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = <Result<Expr, FrontendError> as Try>::branch(move _30) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_31 = discriminant(_29);"###], r###"switchInt(move _31) -> [0: bb33, 1: bb34, otherwise: bb4];"###⟩,
    ⟨[r###"_33 = move ((_29 as Continue).0: ast::Expr);"###, r###"_28 = move _33;"###], r###"_39 = Parser::<'_>::bump(copy _1) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_32 = move ((_29 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _32) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = Span::new(copy _2, move _36) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = FrontendError::syntax::<&str>(const "unterminated group", move _35) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _34);"###], r###"goto -> bb70;"###⟩,
    ⟨[r###"_40 = discriminant(_39);"###], r###"switchInt(move _40) -> [1: bb39, 0: bb40, otherwise: bb4];"###⟩,
    ⟨[r###"_37 = copy (((_39 as Some).0: (usize, char)).0: usize);"###, r###"_38 = copy (((_39 as Some).0: (usize, char)).1: char);"###, r###"_41 = Ne(copy _38, const ')');"###], r###"switchInt(move _41) -> [0: bb50, otherwise: bb41];"###⟩,
    ⟨[r###"_92 = no_retag copy ((*_1).0: &str);"###], r###"_36 = core::str::<impl str>::len(copy _92) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_47 = &_38;"###, r###"_46 = (move _47,);"###, r###"_93 = no_retag copy (_46.0: &char);"###], r###"_49 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _93) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_48 = [move _49];"###, r###"_50 = const b"\x14expected \')\', found \xc0\x00";"###, r###"_51 = &_48;"###], r###"_45 = Arguments::<'_>::new::<23, 1>(move _50, copy _51) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = format(move _45) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = must_use::<std::string::String>(move _44) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"_54 = char::methods::<impl char>::len_utf8(copy _38) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_55 = AddWithOverflow(copy _37, copy _54);"###], r###"assert(!move (_55.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _37, move _54) -> [success: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_53 = move (_55.0: usize);"###], r###"_52 = Span::new(copy _37, move _53) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = FrontendError::syntax::<std::string::String>(move _43, move _52) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _42);"###], r###"goto -> bb70;"###⟩,
    ⟨[r###"_57 = move (_28.0: ast::ExprKind);"###, r###"_60 = AddWithOverflow(copy _37, const 1_usize);"###], r###"assert(!move (_60.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _37, const 1_usize) -> [success: bb51, unwind unreachable];"###⟩,
    ⟨[r###"_59 = move (_60.0: usize);"###], r###"_58 = Span::new(copy _2, move _59) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"_56 = Expr::new(move _57, move _58) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _56);"###], r###"goto -> bb71;"###⟩,
    ⟨[r###"_62 = ExprKind::CharSet(move _63);"###], r###"_66 = Span::new(copy _2, copy _11) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[], r###"_61 = Expr::new(move _62, move _66) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _61);"###], r###"goto -> bb71;"###⟩,
    ⟨[], r###"_67 = Expr::new(move _68, move _69) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _67);"###], r###"goto -> bb71;"###⟩,
    ⟨[], r###"_70 = Expr::new(move _71, move _72) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _70);"###], r###"goto -> bb71;"###⟩,
    ⟨[r###"_79 = [move _80];"###, r###"_81 = const b"\x0bquantifier \xc0\x16 has no preceding atom\x00";"###, r###"_82 = &_79;"###], r###"_76 = Arguments::<'_>::new::<37, 1>(move _81, copy _82) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"_75 = format(move _76) -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[], r###"_74 = must_use::<std::string::String>(move _75) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[], r###"_83 = Span::new(copy _2, copy _11) -> [return: bb65, unwind unreachable];"###⟩,
    ⟨[], r###"_73 = FrontendError::syntax::<std::string::String>(move _74, move _83) -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _73);"###], r###"goto -> bb71;"###⟩,
    ⟨[], r###"_84 = FrontendError::syntax::<&str>(const "unmatched ')'", move _85) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _84);"###], r###"goto -> bb71;"###⟩,
    ⟨[], r###"_0 = Parser::<'_>::literal_expr(move _86, copy _3, move _87) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_28) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin56668 : Body :=
  ⟨56668, 56677, 56698, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_atom::{closure#0}(_1: {closure@src/parser.rs:295:50: 295:52}) -> FrontendError {"###, 1, [
    ⟨[r###"_5 = no_retag copy (_1.0: &str);"###], r###"_3 = core::str::<impl str>::len(copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = no_retag copy (_1.0: &str);"###], r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = Span::new(move _3, move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = FrontendError::syntax::<&str>(const "expected a regex atom", move _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin56705 : Body :=
  ⟨56705, 56797, 57105, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_escape(_1: &mut Parser<'_>, _2: bool) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[r###"_7 = &((*_1).1: std::vec::Vec<(usize, char)>);"###], r###"_6 = <Vec<(usize, char)> as Deref>::deref(move _7) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_9 = copy ((*_1).2: usize);"###], r###"_8 = core::num::<impl usize>::saturating_sub(move _9, const 1_usize) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _6, move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>(move _5, const ZeroSized: {closure@src/parser.rs:359:18: 359:31}) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = std::option::Option::<usize>::unwrap_or(move _4, const 0_usize) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = Parser::<'_>::bump(copy _1) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Span::new(copy _3, move _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = FrontendError::syntax::<&str>(const "trailing backslash", move _11) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _10);"###], r###"goto -> bb63;"###⟩,
    ⟨[r###"_16 = discriminant(_15);"###], r###"switchInt(move _16) -> [1: bb10, 0: bb11, otherwise: bb64];"###⟩,
    ⟨[r###"_13 = copy (((_15 as Some).0: (usize, char)).0: usize);"###, r###"_14 = copy (((_15 as Some).0: (usize, char)).1: char);"###], r###"_19 = char::methods::<impl char>::len_utf8(copy _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_60 = no_retag copy ((*_1).0: &str);"###], r###"_12 = core::str::<impl str>::len(copy _60) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_20 = AddWithOverflow(copy _13, copy _19);"###], r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, move _19) -> [success: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_18 = move (_20.0: usize);"###], r###"_17 = Span::new(copy _3, move _18) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _14) -> [100: bb21, 68: bb20, 119: bb19, 87: bb18, 115: bb17, 83: bb16, otherwise: bb15];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::None;"###], r###"goto -> bb31;"###⟩,
    ⟨[], r###"_35 = CharSet::ascii_space() -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = CharSet::ascii_space() -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = CharSet::ascii_word() -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = CharSet::ascii_word() -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = CharSet::ascii_digits() -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = CharSet::ascii_digits() -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::Some(move _22);"###], r###"goto -> bb31;"###⟩,
    ⟨[r###"_24 = &_25;"###, r###"_61 = no_retag copy ((*_1).3: &config::Config);"###, r###"_26 = copy ((*_61).0: config::Alphabet);"###], r###"_23 = CharSet::complement(move _24, move _26) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::Some(move _23);"###], r###"drop(_25) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::Some(move _27);"###], r###"goto -> bb31;"###⟩,
    ⟨[r###"_29 = &_30;"###, r###"_62 = no_retag copy ((*_1).3: &config::Config);"###, r###"_31 = copy ((*_62).0: config::Alphabet);"###], r###"_28 = CharSet::complement(move _29, move _31) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::Some(move _28);"###], r###"drop(_30) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::Some(move _32);"###], r###"goto -> bb31;"###⟩,
    ⟨[r###"_34 = &_35;"###, r###"_63 = no_retag copy ((*_1).3: &config::Config);"###, r###"_36 = copy ((*_63).0: config::Alphabet);"###], r###"_33 = CharSet::complement(move _34, move _36) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_21 = std::option::Option::<CharSet>::Some(move _33);"###], r###"drop(_35) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_37 = discriminant(_21);"###], r###"switchInt(move _37) -> [1: bb32, 0: bb34, otherwise: bb64];"###⟩,
    ⟨[r###"_38 = move ((_21 as Some).0: charset::CharSet);"###, r###"_40 = ExprKind::CharSet(copy _38);"###], r###"_39 = Expr::new(move _40, copy _17) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _39);"###], r###"goto -> bb63;"###⟩,
    ⟨[], r###"switchInt(copy _14) -> [110: bb48, 114: bb47, 116: bb46, 48: bb45, 98: bb44, 65: bb43, 122: bb42, 90: bb41, 71: bb40, 92: bb39, 46: bb39, 43: bb39, 42: bb39, 63: bb39, 40: bb39, 41: bb39, 91: bb39, 93: bb39, 123: bb39, 125: bb39, 124: bb39, 94: bb39, 36: bb39, 45: bb39, 47: bb39, otherwise: bb36];"###⟩,
    ⟨[r###"_53 = &_14;"###, r###"_52 = (move _53,);"###, r###"_64 = no_retag copy (_52.0: &char);"###], r###"_55 = core::fmt::rt::Argument::<'_>::new_display::<char>(copy _64) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[r###"_42 = Le(const '1', copy _14);"###], r###"switchInt(move _42) -> [0: bb35, otherwise: bb38];"###⟩,
    ⟨[], r###"_44 = FrontendError::unsupported::<&str>(const "backreferences are not regular and are not supported", copy _17) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_43 = Le(copy _14, const '9');"###], r###"switchInt(move _43) -> [0: bb35, otherwise: bb37];"###⟩,
    ⟨[r###"_41 = copy _14;"###], r###"goto -> bb62;"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb54, otherwise: bb35];"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb51, otherwise: bb50];"###⟩,
    ⟨[r###"_41 = const '\0';"###], r###"goto -> bb62;"###⟩,
    ⟨[r###"_41 = const '\t';"###], r###"goto -> bb62;"###⟩,
    ⟨[r###"_41 = const '\r';"###], r###"goto -> bb62;"###⟩,
    ⟨[r###"_41 = const '\n';"###], r###"goto -> bb62;"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _44);"###], r###"goto -> bb63;"###⟩,
    ⟨[r###"_41 = const '\u{8}';"###], r###"goto -> bb62;"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb52, otherwise: bb35];"###⟩,
    ⟨[], r###"_45 = FrontendError::unsupported::<&str>(const "word-boundary assertions are not supported", copy _17) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _45);"###], r###"goto -> bb63;"###⟩,
    ⟨[], r###"_46 = FrontendError::unsupported::<&str>(const "this zero-width assertion is not supported", copy _17) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _46);"###], r###"goto -> bb63;"###⟩,
    ⟨[r###"_54 = [move _55];"###, r###"_56 = const b"\x08escape \\\xc0\x11 is not supported\x00";"###, r###"_57 = &_54;"###], r###"_51 = Arguments::<'_>::new::<29, 1>(move _56, copy _57) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[], r###"_50 = format(move _51) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[], r###"_49 = must_use::<std::string::String>(move _50) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[], r###"_48 = FrontendError::unsupported::<std::string::String>(move _49, copy _17) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[], r###"_47 = FrontendError::with_hint::<&str>(move _48, const "use a literal character, an escaped metacharacter, or a documented shorthand class") -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _47);"###], r###"goto -> bb63;"###⟩,
    ⟨[r###"_58 = &(*_1);"###, r###"_59 = copy _41;"###], r###"_0 = Parser::<'_>::literal_expr(move _58, move _59, copy _17) -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def pin57145 : Body :=
  ⟨57145, 57152, 57157, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_escape::{closure#0}(_1: {closure@src/parser.rs:359:18: 359:31}, _2: &(usize, char)) -> usize {"###, 1, [
    ⟨[r###"_3 = &((*_2).0: usize);"###, r###"_0 = copy (*_3);"###], r###"return;"###⟩]⟩

def pin57159 : Body :=
  ⟨57159, 57191, 57256, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::literal_expr(_1: &Parser<'_>, _2: char, _3: Span) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[r###"_22 = no_retag copy ((*_1).3: &config::Config);"###, r###"_5 = &((*_22).0: config::Alphabet);"###, r###"_6 = const parser::Parser::<'_>::literal_expr::promoted[0];"###], r###"_4 = <Alphabet as PartialEq>::eq(move _5, move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _4) -> [0: bb10, otherwise: bb2];"###⟩,
    ⟨[r###"_8 = copy _2 as u32 (IntToInt);"###, r###"_7 = Gt(move _8, const 127_u32);"###], r###"switchInt(move _7) -> [0: bb10, otherwise: bb3];"###⟩,
    ⟨[r###"_15 = &_2;"###, r###"_14 = (move _15,);"###, r###"_23 = no_retag copy (_14.0: &char);"###], r###"_17 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _23) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_16 = [move _17];"###, r###"_18 = const b"\x12non-ASCII literal \xc0) is outside the configured ASCII alphabet\x00";"###, r###"_19 = &_16;"###], r###"_13 = Arguments::<'_>::new::<63, 1>(move _18, copy _19) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = format(move _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = must_use::<std::string::String>(move _12) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = FrontendError::unsupported::<std::string::String>(move _11, copy _3) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = FrontendError::with_hint::<&str>(move _10, const "use --alphabet unicode to analyze this literal") -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _9);"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_21 = ExprKind::Literal(copy _2);"###], r###"_20 = Expr::new(move _21, copy _3) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _20);"###], r###"goto -> bb12;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin57271 : Body :=
  ⟨57271, 57275, 57280, r###"const parser::<impl at src/parser.rs:84:1: 84:20>::literal_expr::promoted[0]: &Alphabet = {"###, 1, [
    ⟨[r###"_1 = Alphabet::Ascii;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def pin57282 : Body :=
  ⟨57282, 57449, 57833, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class(_1: &mut Parser<'_>, _2: usize) -> Result<Expr, FrontendError> {"###, 1, [
    ⟨[r###"_6 = &(*_1);"###], r###"_5 = Parser::<'_>::peek(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = discriminant(_5);"###], r###"switchInt(move _7) -> [1: bb3, 0: bb2, otherwise: bb30];"###⟩,
    ⟨[r###"_4 = const false;"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"switchInt(copy (((_5 as Some).0: (usize, char)).1: char)) -> [94: bb4, otherwise: bb2];"###⟩,
    ⟨[r###"_4 = const true;"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"switchInt(move _4) -> [0: bb8, otherwise: bb6];"###⟩,
    ⟨[], r###"_8 = Parser::<'_>::bump(copy _1) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_3 = const true;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_3 = const false;"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"_9 = CharSet::empty() -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_10 = const false;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_17 = &(*_1);"###], r###"_16 = Parser::<'_>::peek(move _17) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = Span::new(copy _2, move _13) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = FrontendError::syntax::<&str>(const "unterminated character class", move _12) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _11);"###], r###"goto -> bb75;"###⟩,
    ⟨[r###"_18 = discriminant(_16);"###], r###"switchInt(move _18) -> [1: bb16, 0: bb17, otherwise: bb30];"###⟩,
    ⟨[r###"_14 = copy (((_16 as Some).0: (usize, char)).0: usize);"###, r###"_15 = copy (((_16 as Some).0: (usize, char)).1: char);"###, r###"_19 = Eq(copy _15, const ']');"###], r###"switchInt(move _19) -> [0: bb27, otherwise: bb18];"###⟩,
    ⟨[r###"_95 = no_retag copy ((*_1).0: &str);"###], r###"_13 = core::str::<impl str>::len(copy _95) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_20 = copy _10;"###], r###"switchInt(move _20) -> [0: bb27, otherwise: bb19];"###⟩,
    ⟨[], r###"_21 = Parser::<'_>::bump(copy _1) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_23 = copy _3;"###], r###"switchInt(move _23) -> [0: bb22, otherwise: bb21];"###⟩,
    ⟨[r###"_24 = &_9;"###, r###"_96 = no_retag copy ((*_1).3: &config::Config);"###, r###"_25 = copy ((*_96).0: config::Alphabet);"###], r###"_22 = CharSet::complement(move _24, move _25) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_26 = &_9;"###, r###"_97 = no_retag copy ((*_1).3: &config::Config);"###, r###"_27 = copy ((*_97).0: config::Alphabet);"###], r###"_22 = CharSet::clipped(move _26, move _27) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_30 = move _22;"###, r###"_29 = ExprKind::CharSet(move _30);"###, r###"_33 = AddWithOverflow(copy _14, const 1_usize);"###], r###"assert(!move (_33.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _14, const 1_usize) -> [success: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_32 = move (_33.0: usize);"###], r###"_31 = Span::new(copy _2, move _32) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = Expr::new(move _29, move _31) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Ok(move _28);"###], r###"goto -> bb75;"###⟩,
    ⟨[r###"_37 = copy _10;"###], r###"_36 = Parser::<'_>::parse_class_atom(copy _1, copy _2, move _37) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = <Result<ClassAtom, FrontendError> as Try>::branch(move _36) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_38 = discriminant(_35);"###], r###"switchInt(move _38) -> [0: bb31, 1: bb32, otherwise: bb30];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_40 = move ((_35 as Continue).0: parser::ClassAtom);"###, r###"_34 = move _40;"###, r###"_10 = const true;"###, r###"_43 = &(*_1);"###], r###"_42 = Parser::<'_>::peek(move _43) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_39 = move ((_35 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _39) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨[r###"_44 = discriminant(_42);"###], r###"switchInt(move _44) -> [1: bb35, 0: bb34, otherwise: bb30];"###⟩,
    ⟨[r###"_41 = const false;"###], r###"goto -> bb37;"###⟩,
    ⟨[], r###"switchInt(copy (((_42 as Some).0: (usize, char)).1: char)) -> [45: bb36, otherwise: bb34];"###⟩,
    ⟨[r###"_41 = const true;"###], r###"goto -> bb37;"###⟩,
    ⟨[], r###"switchInt(move _41) -> [0: bb69, otherwise: bb38];"###⟩,
    ⟨[r###"_47 = &(*_1);"###], r###"_46 = Parser::<'_>::peek_n(move _47, const 1_usize) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_48 = discriminant(_46);"###], r###"switchInt(move _48) -> [0: bb42, 1: bb41, otherwise: bb30];"###⟩,
    ⟨[r###"_45 = const false;"###], r###"goto -> bb43;"###⟩,
    ⟨[], r###"switchInt(copy (((_46 as Some).0: (usize, char)).1: char)) -> [93: bb42, otherwise: bb40];"###⟩,
    ⟨[r###"_45 = const true;"###], r###"goto -> bb43;"###⟩,
    ⟨[], r###"switchInt(move _45) -> [0: bb44, otherwise: bb69];"###⟩,
    ⟨[], r###"_51 = Parser::<'_>::bump(copy _1) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_52 = const "hyphen";"###], r###"_50 = std::option::Option::<(usize, char)>::expect(move _51, move _52) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_49 = copy (_50.0: usize);"###], r###"_55 = Parser::<'_>::parse_class_atom(copy _1, copy _2, const true) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_54 = <Result<ClassAtom, FrontendError> as Try>::branch(move _55) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[r###"_56 = discriminant(_54);"###], r###"switchInt(move _56) -> [0: bb49, 1: bb50, otherwise: bb30];"###⟩,
    ⟨[r###"_58 = move ((_54 as Continue).0: parser::ClassAtom);"###, r###"_53 = move _58;"###, r###"_63 = copy (_34.1: std::option::Option<char>);"###, r###"_64 = copy (_53.1: std::option::Option<char>);"###, r###"_62 = (move _63, move _64);"###, r###"_66 = discriminant((_62.0: std::option::Option<char>));"###], r###"switchInt(move _66) -> [1: bb52, 0: bb51, otherwise: bb30];"###⟩,
    ⟨[r###"_57 = move ((_54 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _57) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨[r###"_71 = copy ((_53.2: ast::Span).1: usize);"###], r###"_70 = Span::new(copy _49, move _71) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[r###"_65 = discriminant((_62.1: std::option::Option<char>));"###], r###"switchInt(move _65) -> [1: bb53, 0: bb51, otherwise: bb30];"###⟩,
    ⟨[r###"_67 = copy (((_62.0: std::option::Option<char>) as Some).0: char);"###, r###"_68 = copy (((_62.1: std::option::Option<char>) as Some).0: char);"###, r###"_61 = (copy _67, copy _68);"###, r###"_59 = copy (_61.0: char);"###, r###"_60 = copy (_61.1: char);"###, r###"_72 = Gt(copy _59, copy _60);"###], r###"switchInt(move _72) -> [0: bb57, otherwise: bb56];"###⟩,
    ⟨[], r###"_69 = FrontendError::unsupported::<&str>(const "character-class ranges require literal endpoints", move _70) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _69);"###], r###"goto -> bb73;"###⟩,
    ⟨[r###"_78 = &_59;"###, r###"_79 = &_60;"###, r###"_77 = (move _78, move _79);"###, r###"_98 = no_retag copy (_77.0: &char);"###], r###"_81 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _98) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_89 = &_9;"###], r###"_91 = CharSet::from_interval(copy _59, copy _60) -> [return: bb65, unwind unreachable];"###⟩,
    ⟨[r###"_99 = no_retag copy (_77.1: &char);"###], r###"_82 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _99) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[r###"_80 = [move _81, move _82];"###, r###"_83 = const b"\x19reversed character range \xc0\x01-\xc0\x00";"###, r###"_84 = &_80;"###], r###"_76 = Arguments::<'_>::new::<31, 2>(move _83, copy _84) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[], r###"_75 = format(move _76) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_74 = must_use::<std::string::String>(move _75) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[r###"_86 = copy (_34.2: ast::Span);"###, r###"_87 = copy (_53.2: ast::Span);"###], r###"_85 = Span::join(move _86, move _87) -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[], r###"_73 = FrontendError::syntax::<std::string::String>(move _74, move _85) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Expr, FrontendError>::Err(move _73);"###], r###"goto -> bb73;"###⟩,
    ⟨[r###"_90 = &_91;"###], r###"_88 = CharSet::union(move _89, copy _90) -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _88;"###], r###"drop(_91) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_53) -> [return: bb72, unwind unreachable];"###⟩,
    ⟨[r###"_93 = &_9;"###, r###"_94 = &(_34.0: charset::CharSet);"###], r###"_92 = CharSet::union(move _93, copy _94) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _92;"###], r###"goto -> bb72;"###⟩,
    ⟨[], r###"drop(_34) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_53) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_34) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin57855 : Body :=
  ⟨57855, 57950, 58118, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class_atom(_1: &mut Parser<'_>, _2: usize, _3: bool) -> Result<ClassAtom, FrontendError> {"###, 1, [
    ⟨[], r###"_8 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_10 = &_2;"###, r###"_45 = no_retag copy ((*_1).0: &str);"###, r###"_9 = {closure@src/parser.rs:504:50: 504:52} { class_start: move _10, self__input: copy _45 };"###], r###"_7 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>(move _8, move _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = <Result<(usize, char), FrontendError> as Try>::branch(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_11 = discriminant(_6);"###], r###"switchInt(move _11) -> [0: bb5, 1: bb6, otherwise: bb4];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_13 = copy ((_6 as Continue).0: (usize, char));"###, r###"_4 = copy (_13.0: usize);"###, r###"_5 = copy (_13.1: char);"###], r###"_16 = char::methods::<impl char>::len_utf8(copy _5) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move ((_6 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _12) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_17 = AddWithOverflow(copy _4, copy _16);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, move _16) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_15 = move (_17.0: usize);"###], r###"_14 = Span::new(copy _4, move _15) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_18 = Eq(copy _5, const ']');"###], r###"switchInt(move _18) -> [0: bb13, otherwise: bb10];"###⟩,
    ⟨[], r###"switchInt(copy _3) -> [0: bb11, otherwise: bb13];"###⟩,
    ⟨[], r###"_19 = ClassAtom::literal(const ']', copy _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _19);"###], r###"goto -> bb32;"###⟩,
    ⟨[r###"_20 = Eq(copy _5, const '\\');"###], r###"switchInt(move _20) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨[], r###"_23 = Parser::<'_>::parse_escape(copy _1, const true) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_40 = &(*_1);"###], r###"_39 = Parser::<'_>::literal_expr(move _40, copy _5, copy _14) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = <Result<Expr, FrontendError> as Try>::branch(move _23) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_24 = discriminant(_22);"###], r###"switchInt(move _24) -> [0: bb18, 1: bb19, otherwise: bb4];"###⟩,
    ⟨[r###"_26 = move ((_22 as Continue).0: ast::Expr);"###, r###"_21 = move _26;"###, r###"_27 = discriminant((_21.0: ast::ExprKind));"###], r###"switchInt(move _27) -> [1: bb22, 2: bb21, otherwise: bb20];"###⟩,
    ⟨[r###"_25 = move ((_22 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _25) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = Arguments::<'_>::from_str_nonconst(const "internal error: entered unreachable code: escape only returns literal or charset") -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_31 = move (((_21.0: ast::ExprKind) as CharSet).0: charset::CharSet);"###, r###"_33 = std::option::Option::<char>::None;"###, r###"_34 = copy (_21.1: ast::Span);"###, r###"_32 = ClassAtom { set: copy _31, literal: move _33, span: move _34 };"###, r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _32);"###], r###"goto -> bb31;"###⟩,
    ⟨[r###"_28 = copy (((_21.0: ast::ExprKind) as Literal).0: char);"###, r###"_30 = copy (_21.1: ast::Span);"###], r###"_29 = ClassAtom::literal(copy _28, move _30) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _29);"###], r###"goto -> bb31;"###⟩,
    ⟨[], r###"_35 = panic_fmt(move _36) -> unwind unreachable;"###⟩,
    ⟨[], r###"_38 = <Result<Expr, FrontendError> as Try>::branch(move _39) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_41 = discriminant(_38);"###], r###"switchInt(move _41) -> [0: bb27, 1: bb28, otherwise: bb4];"###⟩,
    ⟨[r###"_43 = move ((_38 as Continue).0: ast::Expr);"###, r###"_37 = move _43;"###], r###"drop(_37) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_42 = move ((_38 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _42) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = ClassAtom::literal(copy _5, copy _14) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<ClassAtom, FrontendError>::Ok(move _44);"###], r###"goto -> bb32;"###⟩,
    ⟨[r###"_46 = discriminant((_21.0: ast::ExprKind));"###], r###"switchInt(move _46) -> [2: bb32, otherwise: bb33];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop((_21.0: ast::ExprKind)) -> [return: bb32, unwind unreachable];"###⟩]⟩

def pin58128 : Body :=
  ⟨58128, 58138, 58156, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class_atom::{closure#0}(_1: {closure@src/parser.rs:504:50: 504:52}) -> FrontendError {"###, 1, [
    ⟨[r###"_5 = no_retag copy (_1.0: &usize);"###, r###"_3 = copy (*_5);"###, r###"_6 = no_retag copy (_1.1: &str);"###], r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = FrontendError::syntax::<&str>(const "unterminated character class", move _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin58163 : Body :=
  ⟨58163, 58170, 58179, r###"fn parser::<impl at src/parser.rs:537:1: 537:15>::literal(_1: char, _2: Span) -> ClassAtom {"###, 1, [
    ⟨[], r###"_3 = CharSet::singleton(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = std::option::Option::<char>::Some(copy _1);"###, r###"_0 = ClassAtom { set: move _3, literal: move _4, span: copy _2 };"###], r###"return;"###⟩]⟩

def pin58181 : Body :=
  ⟨58181, 58233, 58358, r###"fn validate_anchors(_1: &Expr) -> Result<(), FrontendError> {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: ast::ExprKind);"###, r###"_3 = discriminant((*_2));"###], r###"switchInt(move _3) -> [3: bb3, 6: bb2, 7: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"_0 = reject_nested_anchor(copy _1) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb25;"###⟩,
    ⟨[r###"_4 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"_8 = <Vec<Expr> as Deref>::deref(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = core::slice::<impl [Expr]>::iter(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = <std::slice::Iter<'_, Expr> as Iterator>::enumerate(move _7) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter(move _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _5;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_11 = &mut _9;"###], r###"_10 = <Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next(copy _11) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant(_10);"###], r###"switchInt(move _12) -> [0: bb12, 1: bb11, otherwise: bb10];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_13 = copy (((_10 as Some).0: (usize, &ast::Expr)).0: usize);"###, r###"_14 = copy (((_10 as Some).0: (usize, &ast::Expr)).1: &ast::Expr);"###, r###"_15 = &((*_14).0: ast::ExprKind);"###, r###"_16 = discriminant((*_15));"###], r###"switchInt(move _16) -> [6: bb15, 7: bb14, otherwise: bb13];"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb25;"###⟩,
    ⟨[], r###"_27 = reject_nested_anchor(copy _14) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_20 = AddWithOverflow(copy _13, const 1_usize);"###], r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, const 1_usize) -> [success: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_17 = Eq(copy _13, const 0_usize);"###], r###"switchInt(move _17) -> [0: bb16, otherwise: bb8];"###⟩,
    ⟨[r###"_23 = copy ((*_14).1: ast::Span);"###], r###"_22 = FrontendError::unsupported::<&str>(const "'^' is only supported at the beginning of the whole regex", move _23) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_19 = move (_20.0: usize);"###], r###"_21 = Vec::<Expr>::len(copy _4) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_18 = Eq(move _19, move _21);"###], r###"switchInt(move _18) -> [0: bb19, otherwise: bb8];"###⟩,
    ⟨[r###"_25 = copy ((*_14).1: ast::Span);"###], r###"_24 = FrontendError::unsupported::<&str>(const "'$' is only supported at the end of the whole regex", move _25) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Err(move _22);"###], r###"goto -> bb25;"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Err(move _24);"###], r###"goto -> bb25;"###⟩,
    ⟨[], r###"_26 = <Result<(), FrontendError> as Try>::branch(move _27) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_26);"###], r###"switchInt(move _28) -> [0: bb8, 1: bb24, otherwise: bb10];"###⟩,
    ⟨[r###"_29 = move ((_26 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _29) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin58374 : Body :=
  ⟨58374, 58430, 58538, r###"fn reject_nested_anchor(_1: &Expr) -> Result<(), FrontendError> {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: ast::ExprKind);"###, r###"_3 = discriminant((*_2));"###], r###"switchInt(move _3) -> [3: bb4, 4: bb3, 5: bb2, 6: bb5, 7: bb5, otherwise: bb1];"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb17;"###⟩,
    ⟨[r###"_18 = &(((*_2) as Repeat).0: std::boxed::Box<ast::Expr>);"###, r###"_20 = no_retag copy (*_18);"###, r###"_21 = copy (_20.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);"###, r###"_22 = copy _21 as *const () (PtrToPtr);"###, r###"_23 = copy _22 as usize (Transmute);"###, r###"_24 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_25 = BitAnd(copy _23, copy _24);"###, r###"_26 = Eq(copy _25, const 0_usize);"###], r###"assert(copy _26, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _23) -> [success: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_6 = &(((*_2) as Alt).0: std::vec::Vec<ast::Expr>);"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_6 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_5 = copy ((*_1).1: ast::Span);"###], r###"_4 = FrontendError::unsupported::<&str>(const "anchors are only supported at the outer full-expression boundary", move _5) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Err(move _4);"###], r###"goto -> bb17;"###⟩,
    ⟨[r###"_8 = copy _6;"###], r###"_7 = <&Vec<Expr> as IntoIterator>::into_iter(move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move _7;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_11 = &mut _9;"###], r###"_10 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _11) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant(_10);"###], r###"switchInt(move _12) -> [0: bb13, 1: bb12, otherwise: bb11];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_13 = copy ((_10 as Some).0: &ast::Expr);"###], r###"_15 = reject_nested_anchor(copy _13) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb17;"###⟩,
    ⟨[], r###"_14 = <Result<(), FrontendError> as Try>::branch(move _15) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_16 = discriminant(_14);"###], r###"switchInt(move _16) -> [0: bb9, 1: bb16, otherwise: bb11];"###⟩,
    ⟨[r###"_17 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _17) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_27 = copy _21 as *const () (PtrToPtr);"###, r###"_28 = copy _27 as usize (Transmute);"###, r###"_29 = Eq(copy _28, const 0_usize);"###, r###"_30 = BitAnd(copy _29, const true);"###, r###"_31 = Not(copy _30);"###], r###"assert(copy _31, "null reference produced") -> [success: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_19 = &(*_21);"###], r###"_0 = reject_nested_anchor(move _19) -> [return: bb17, unwind unreachable];"###⟩]⟩

def pin64098 : Body :=
  ⟨64098, 64105, 64111, r###"fn report::<impl at src/report.rs:13:34: 13:43>::eq(_1: &Verdict, _2: &Verdict) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###, r###"_4 = discriminant((*_2));"###, r###"_0 = Eq(move _3, move _4);"###], r###"return;"###⟩]⟩

def pin64521 : Body :=
  ⟨64521, 64534, 64555, r###"fn report::<impl at src/report.rs:40:1: 40:13>::new(_1: std::string::String, _2: impl Into<String>) -> Witness {"###, 1, [
    ⟨[r###"_6 = &_1;"###], r###"_5 = <std::string::String as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = core::str::<impl str>::chars(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <Chars<'_> as Iterator>::count(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Witness { value: copy _1, relation: move _7, codepoints: copy _3 };"###], r###"return;"###⟩]⟩

def pin65289 : Body :=
  ⟨65289, 65299, 65331, r###"fn report::<impl at src/report.rs:62:24: 62:31>::default() -> Timings {"###, 1, [
    ⟨[], r###"_1 = <u128 as Default>::default() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = <u128 as Default>::default() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <u128 as Default>::default() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <u128 as Default>::default() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <u128 as Default>::default() -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = <u128 as Default>::default() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <u128 as Default>::default() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Timings { parsing_ms: move _1, automata_build_ms: move _2, backend_ms: move _3, witness_extraction_ms: move _4, witness_validation_ms: move _5, rendering_ms: move _6, total_ms: move _7 };"###], r###"return;"###⟩]⟩

def pin65743 : Body :=
  ⟨65743, 65762, 65801, r###"fn report::<impl at src/report.rs:73:1: 73:13>::refresh_total(_1: &mut Timings) -> () {"###, 1, [
    ⟨[r###"_6 = copy ((*_1).0: u128);"###, r###"_7 = copy ((*_1).1: u128);"###, r###"_8 = AddWithOverflow(copy _6, copy _7);"###], r###"assert(!move (_8.1: bool), "attempt to compute `{} + {}`, which would overflow", move _6, move _7) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = move (_8.0: u128);"###, r###"_9 = copy ((*_1).2: u128);"###, r###"_10 = AddWithOverflow(copy _5, copy _9);"###], r###"assert(!move (_10.1: bool), "attempt to compute `{} + {}`, which would overflow", move _5, move _9) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_4 = move (_10.0: u128);"###, r###"_11 = copy ((*_1).3: u128);"###, r###"_12 = AddWithOverflow(copy _4, copy _11);"###], r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _4, move _11) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_3 = move (_12.0: u128);"###, r###"_13 = copy ((*_1).4: u128);"###, r###"_14 = AddWithOverflow(copy _3, copy _13);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _3, move _13) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_2 = move (_14.0: u128);"###, r###"_15 = copy ((*_1).5: u128);"###, r###"_16 = AddWithOverflow(copy _2, copy _15);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _2, move _15) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"((*_1).6: u128) = move (_16.0: u128);"###], r###"return;"###⟩]⟩

def pin66940 : Body :=
  ⟨66940, 66966, 66995, r###"fn report::<impl at src/report.rs:106:10: 106:15>::clone(_1: &OrientationProbeStatistics) -> OrientationProbeStatistics {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::string::String);"###], r###"_2 = <std::string::String as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).1: usize);"###, r###"_4 = copy (*_5);"###, r###"_7 = &((*_1).2: usize);"###, r###"_6 = copy (*_7);"###, r###"_9 = &((*_1).3: usize);"###, r###"_8 = copy (*_9);"###, r###"_11 = &((*_1).4: u64);"###, r###"_10 = copy (*_11);"###, r###"_13 = &((*_1).5: u32);"###, r###"_12 = copy (*_13);"###, r###"_15 = &((*_1).6: u32);"###, r###"_14 = copy (*_15);"###, r###"_17 = &((*_1).7: u64);"###, r###"_16 = copy (*_17);"###, r###"_19 = &((*_1).8: usize);"###, r###"_18 = copy (*_19);"###, r###"_21 = &((*_1).9: usize);"###, r###"_20 = copy (*_21);"###, r###"_23 = &((*_1).10: u64);"###, r###"_22 = copy (*_23);"###, r###"_0 = OrientationProbeStatistics { status: move _2, visited_states: move _4, generated_transitions: move _6, state_budget: move _8, timeout_ms: move _10, state_pressure_milli: move _12, time_pressure_milli: move _14, transition_fanout_milli: move _16, start_subset_product: move _18, start_symbolic_branches: move _20, projected_cost: move _22 };"###], r###"return;"###⟩]⟩

def pin67787 : Body :=
  ⟨67787, 67803, 67831, r###"fn report::<impl at src/report.rs:121:10: 121:15>::clone(_1: &OrientationSelection) -> OrientationSelection {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: &str);"###, r###"_2 = copy (*_3);"###, r###"_5 = &((*_1).1: std::string::String);"###], r###"_4 = <std::string::String as Clone>::clone(copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &((*_1).2: std::string::String);"###], r###"_6 = <std::string::String as Clone>::clone(copy _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &((*_1).3: u8);"###, r###"_8 = copy (*_9);"###, r###"_11 = &((*_1).4: report::OrientationProbeStatistics);"###], r###"_10 = <OrientationProbeStatistics as Clone>::clone(copy _11) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_13 = &((*_1).5: std::option::Option<report::OrientationProbeStatistics>);"###], r###"_12 = <std::option::Option<OrientationProbeStatistics> as Clone>::clone(copy _13) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = OrientationSelection { selector: copy _2, selected: move _4, reason: move _6, hysteresis_percent: move _8, forward: move _10, reversed: move _12 };"###], r###"return;"###⟩]⟩

def pin72094 : Body :=
  ⟨72094, 72097, 72101, r###"fn AnalyzeError::Input(_1: FrontendError) -> AnalyzeError {"###, 2, [
    ⟨[r###"_0 = AnalyzeError::Input(move _1);"###], r###"return;"###⟩]⟩

def pin72104 : Body :=
  ⟨72104, 72107, 72111, r###"fn AnalyzeError::Input(_1: FrontendError) -> AnalyzeError {"###, 2, [
    ⟨[r###"_0 = AnalyzeError::Input(move _1);"###], r###"return;"###⟩]⟩

def pin72113 : Body :=
  ⟨72113, 72116, 72120, r###"fn AnalyzeError::Internal(_1: std::string::String) -> AnalyzeError {"###, 2, [
    ⟨[r###"_0 = AnalyzeError::Internal(move _1);"###], r###"return;"###⟩]⟩

def pin72123 : Body :=
  ⟨72123, 72126, 72130, r###"fn AnalyzeError::Internal(_1: std::string::String) -> AnalyzeError {"###, 2, [
    ⟨[r###"_0 = AnalyzeError::Internal(move _1);"###], r###"return;"###⟩]⟩

def pin33070 : Body :=
  ⟨33070, 33076, 33096, r###"fn config::_::<impl at src/config.rs:7:67: 7:76>::serialize(_1: &Alphabet, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###], r###"switchInt(move _3) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Alphabet", const 1_u32, const "unicode") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Alphabet", const 0_u32, const "ascii") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin35225 : Body :=
  ⟨35225, 35359, 35552, r###"fn config::_::<impl at src/config.rs:38:37: 38:46>::serialize(_1: &Config, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_12 = const false as usize (IntToInt);"###, r###"_13 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_13.0: usize);"###, r###"_14 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_14.0: usize);"###, r###"_15 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_15.0: usize);"###, r###"_16 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_16.0: usize);"###, r###"_17 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_17.0: usize);"###, r###"_18 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_18.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_18.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Config", move _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_19 = discriminant(_4);"###], r###"switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb9];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_21 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _21;"###, r###"_24 = &mut _3;"###, r###"_25 = &((*_1).0: config::Alphabet);"###], r###"_23 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Alphabet>(copy _24, const "alphabet", copy _25) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_20 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _20) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _23) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_26 = discriminant(_22);"###], r###"switchInt(move _26) -> [0: bb14, 1: bb15, otherwise: bb9];"###⟩,
    ⟨[r###"_30 = &mut _3;"###, r###"_31 = &((*_1).1: usize);"###], r###"_29 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _30, const "max_product_states", copy _31) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_27 = move ((_22 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _27) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _29) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_32 = discriminant(_28);"###], r###"switchInt(move _32) -> [0: bb18, 1: bb19, otherwise: bb9];"###⟩,
    ⟨[r###"_36 = &mut _3;"###, r###"_37 = &((*_1).2: u64);"###], r###"_35 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u64>(copy _36, const "timeout_ms", copy _37) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_33 = move ((_28 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _33) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _35) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_38 = discriminant(_34);"###], r###"switchInt(move _38) -> [0: bb22, 1: bb23, otherwise: bb9];"###⟩,
    ⟨[r###"_42 = &mut _3;"###, r###"_43 = &((*_1).3: usize);"###], r###"_41 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _42, const "max_repeat", copy _43) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_39 = move ((_34 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _39) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_40 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _41) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_44 = discriminant(_40);"###], r###"switchInt(move _44) -> [0: bb26, 1: bb27, otherwise: bb9];"###⟩,
    ⟨[r###"_48 = &mut _3;"###, r###"_49 = &((*_1).4: bool);"###], r###"_47 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<bool>(copy _48, const "dot_matches_newline", copy _49) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_45 = move ((_40 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _45) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _47) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_50 = discriminant(_46);"###], r###"switchInt(move _50) -> [0: bb30, 1: bb31, otherwise: bb9];"###⟩,
    ⟨[r###"_54 = &mut _3;"###, r###"_55 = &((*_1).5: i32);"###], r###"_53 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<i32>(copy _54, const "ci_exit_code", copy _55) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_51 = move ((_46 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _51) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_52 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _53) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_56 = discriminant(_52);"###], r###"switchInt(move _56) -> [0: bb34, 1: bb35, otherwise: bb9];"###⟩,
    ⟨[r###"_58 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _58) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_57 = move ((_52 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _57) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin32523 : Body :=
  ⟨32523, 32530, 32556, r###"fn config::<impl at src/config.rs:7:23: 7:28>::fmt(_1: &Alphabet, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, 1, [
    ⟨[r###"_4 = discriminant((*_1));"###], r###"switchInt(move _4) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_3 = const "Unicode";"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_3 = const "Ascii";"###], r###"goto -> bb4;"###⟩,
    ⟨[], r###"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pinBodies : List Body := [
  pin4705,
  pin5461,
  pin5613,
  pin5678,
  pin5910,
  pin6470,
  pin6485,
  pin6499,
  pin6509,
  pin6526,
  pin6592,
  pin6609,
  pin7015,
  pin7030,
  pin7080,
  pin7247,
  pin7265,
  pin7275,
  pin7285,
  pin8599,
  pin8614,
  pin8629,
  pin8672,
  pin8703,
  pin9032,
  pin9137,
  pin14671,
  pin14879,
  pin14890,
  pin14909,
  pin14920,
  pin15145,
  pin15156,
  pin15354,
  pin15365,
  pin15872,
  pin16017,
  pin16153,
  pin16448,
  pin27708,
  pin27974,
  pin27985,
  pin28317,
  pin28851,
  pin29140,
  pin29194,
  pin29407,
  pin29421,
  pin29484,
  pin29550,
  pin29690,
  pin29704,
  pin29716,
  pin29807,
  pin29880,
  pin29936,
  pin29951,
  pin30018,
  pin30035,
  pin30293,
  pin30460,
  pin30663,
  pin30701,
  pin30736,
  pin30805,
  pin30820,
  pin32566,
  pin32577,
  pin32594,
  pin32615,
  pin32659,
  pin32675,
  pin32727,
  pin32840,
  pin32853,
  pin32873,
  pin33014,
  pin33034,
  pin33053,
  pin33110,
  pin33139,
  pin33160,
  pin33173,
  pin33195,
  pin33368,
  pin33385,
  pin33405,
  pin33477,
  pin33493,
  pin33609,
  pin34030,
  pin34043,
  pin34063,
  pin34474,
  pin35166,
  pin35186,
  pin35584,
  pin35792,
  pin36070,
  pin36151,
  pin36176,
  pin36201,
  pin36280,
  pin51103,
  pin51253,
  pin51490,
  pin51507,
  pin51675,
  pin51730,
  pin51832,
  pin51939,
  pin52158,
  pin52178,
  pin52208,
  pin52233,
  pin52286,
  pin52317,
  pin52661,
  pin52922,
  pin52975,
  pin53033,
  pin53573,
  pin53596,
  pin53612,
  pin53628,
  pin53651,
  pin53696,
  pin53713,
  pin53732,
  pin53936,
  pin53957,
  pin53984,
  pin54020,
  pin54060,
  pin54090,
  pin54102,
  pin54401,
  pin54411,
  pin54647,
  pin54657,
  pin55151,
  pin55812,
  pin55859,
  pin55894,
  pin56047,
  pin56067,
  pin56131,
  pin56668,
  pin56705,
  pin57145,
  pin57159,
  pin57271,
  pin57282,
  pin57855,
  pin58128,
  pin58163,
  pin58181,
  pin58374,
  pin64098,
  pin64521,
  pin65289,
  pin65743,
  pin66940,
  pin67787,
  pin72094,
  pin72104,
  pin72113,
  pin72123,
  pin33070,
  pin35225,
  pin32523]

def cli7230 : Body :=
  ⟨7230, 7235, 7262, r###"fn <impl at src/main.rs:144:1: 144:42>::from(_1: OrientationArg) -> Orientation {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = regexrel::Orientation::Auto;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = Reversed;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = Forward;"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli8406 : Body :=
  ⟨8406, 8411, 8433, r###"fn <impl at src/main.rs:242:1: 242:36>::from(_1: AlphabetArg) -> Alphabet {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = Unicode;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_0 = Ascii;"###], r###"goto -> bb4;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli16620 : Body :=
  ⟨16620, 17022, 17745, r###"fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {"###, 1, [
    ⟨[r###"_7 = &(_1.0: std::option::Option<std::path::PathBuf>);"###], r###"_6 = Option::<PathBuf>::as_deref(move _7) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = load_config(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:464:18: 464:25}>(move _5, const ZeroSized: {closure@src/main.rs:464:18: 464:25}) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_3);"###], r###"switchInt(move _8) -> [0: bb6, 1: bb7, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = move ((_3 as Continue).0: regexrel::Config);"###, r###"_2 = move _10;"###, r###"_12 = &_1;"###, r###"_13 = &mut _2;"###], r###"_11 = apply_overrides(copy _12, copy _13) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move ((_3 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _9) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[r###"_17 = move _2;"###], r###"_16 = Config::validate(move _17) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:467:18: 467:25}>(move _16, const ZeroSized: {closure@src/main.rs:467:18: 467:25}) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_18 = discriminant(_14);"###], r###"switchInt(move _18) -> [0: bb12, 1: bb13, otherwise: bb5];"###⟩,
    ⟨[r###"_20 = move ((_14 as Continue).0: regexrel::Config);"###, r###"_2 = copy _20;"###, r###"_21 = copy (_1.8: bool);"###], r###"switchInt(move _21) -> [0: bb23, otherwise: bb14];"###⟩,
    ⟨[r###"_19 = move ((_14 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _19) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[r###"_26 = &_2;"###], r###"_25 = toml::to_string_pretty::<Config>(copy _26) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = Result::<std::string::String, toml::ser::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:470:64: 470:71}>(move _25, const ZeroSized: {closure@src/main.rs:470:64: 470:71}) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _24) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_27 = discriminant(_23);"###], r###"switchInt(move _27) -> [0: bb18, 1: bb19, otherwise: bb5];"###⟩,
    ⟨[r###"_29 = move ((_23 as Continue).0: std::string::String);"###, r###"_22 = move _29;"###, r###"_33 = &_22;"###, r###"_32 = (move _33,);"###, r###"_213 = no_retag copy (_32.0: &std::string::String);"###], r###"_35 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _213) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_28 = move ((_23 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _28) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[r###"_34 = [move _35];"###, r###"_36 = const b"\xc0\x01\n\x00";"###, r###"_37 = &_34;"###], r###"_31 = Arguments::<'_>::new::<4, 1>(move _36, copy _37) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = std::io::_print(move _31) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_22) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_48 = discriminant((_1.17: std::option::Option<Command>));"###], r###"switchInt(move _48) -> [1: bb32, 0: bb24, otherwise: bb5];"###⟩,
    ⟨[r###"_38 = copy (_1.8: bool);"###], r###"switchInt(move _38) -> [0: bb26, otherwise: bb25];"###⟩,
    ⟨[r###"_0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);"###], r###"goto -> bb137;"###⟩,
    ⟨[r###"_40 = &(_1.14: std::option::Option<DrawKindArg>);"###], r###"_39 = Option::<DrawKindArg>::is_some(move _40) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _39) -> [0: bb30, otherwise: bb28];"###⟩,
    ⟨[r###"_43 = const "a regex is required with --draw; example: regexrel --draw nfa 'a+b'";"###], r###"_42 = <str as ToOwned>::to_owned(move _43) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_41 = (const INPUT_ERROR_EXIT, move _42);"###, r###"_0 = Result::<u8, (u8, std::string::String)>::Err(move _41);"###], r###"goto -> bb137;"###⟩,
    ⟨[r###"_46 = const "a subcommand is required; run 'regexrel --help'";"###], r###"_45 = <str as ToOwned>::to_owned(move _46) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_44 = (const INPUT_ERROR_EXIT, move _45);"###, r###"_0 = Result::<u8, (u8, std::string::String)>::Err(move _44);"###], r###"goto -> bb137;"###⟩,
    ⟨[r###"_47 = &(((_1.17: std::option::Option<Command>) as Some).0: Command);"###, r###"_50 = &_47;"###, r###"_214 = no_retag copy (*_50);"###, r###"_51 = discriminant((*_214));"###], r###"switchInt(move _51) -> [5: bb34, otherwise: bb33];"###⟩,
    ⟨[r###"_49 = const false;"###], r###"goto -> bb35;"###⟩,
    ⟨[r###"_49 = const true;"###], r###"goto -> bb35;"###⟩,
    ⟨[], r###"switchInt(move _49) -> [0: bb40, otherwise: bb36];"###⟩,
    ⟨[r###"_55 = const run::promoted[0];"###, r###"_54 = (move _55,);"###, r###"_215 = no_retag copy (_54.0: &&str);"###], r###"_57 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _215) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_56 = [move _57];"###, r###"_58 = const b"\xc0\x00";"###, r###"_59 = &_56;"###], r###"_53 = Arguments::<'_>::new::<2, 1>(move _58, copy _59) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_52 = std::io::_print(move _53) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);"###], r###"goto -> bb137;"###⟩,
    ⟨[r###"_60 = discriminant((*_47));"###], r###"switchInt(move _60) -> [6: bb42, otherwise: bb41];"###⟩,
    ⟨[], r###"_67 = AbstractionBackend::<AutomataBackend>::with_inner(const AutomataBackend) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_61 = &(((*_47) as Draw).0: DrawKindArg);"###, r###"_62 = &(((*_47) as Draw).1: std::string::String);"###, r###"_63 = copy (*_61);"###], r###"_64 = <std::string::String as Deref>::deref(copy _62) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_65 = &_1;"###, r###"_66 = &_2;"###], r###"_0 = run_draw(move _63, copy _64, copy _65, copy _66) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[], r###"_68 = AbstractionBackend::<MinimizedBackend>::with_inner(const MinimizedBackend) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"_69 = AbstractionBackend::<DerivativeBackend>::with_inner(const DerivativeBackend) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_70 = AbstractionBackend::<AntimirovBackend>::with_inner(const AntimirovBackend) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_71 = AbstractionBackend::<AntichainBackend>::with_inner(const AntichainBackend) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"_72 = AbstractionBackend::<HkcBackend>::with_inner(const HkcBackend) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_76 = copy (_1.11: BackendArg);"###, r###"_77 = copy (_1.13: AbstractionInnerArg);"###, r###"_75 = (move _76, move _77);"###, r###"_79 = discriminant((_75.0: BackendArg));"###], r###"switchInt(move _79) -> [0: bb64, 1: bb63, 2: bb62, 3: bb61, 4: bb60, 5: bb50, 6: bb59, 7: bb58, 8: bb57, otherwise: bb5];"###⟩,
    ⟨[r###"_78 = discriminant((_75.1: AbstractionInnerArg));"###], r###"switchInt(move _78) -> [0: bb56, 1: bb55, 2: bb54, 3: bb53, 4: bb52, 5: bb51, otherwise: bb5];"###⟩,
    ⟨[r###"_93 = &_72;"###, r###"_74 = copy _93 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_92 = &_71;"###, r###"_74 = copy _92 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_91 = &_70;"###, r###"_74 = copy _91 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_90 = &_69;"###, r###"_74 = copy _90 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_89 = &_68;"###, r###"_74 = copy _89 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_88 = &_67;"###, r###"_74 = copy _88 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_87 = const run::promoted[1];"###, r###"_74 = copy _87 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_86 = const run::promoted[2];"###, r###"_74 = copy _86 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_85 = const run::promoted[3];"###, r###"_74 = copy _85 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_84 = const run::promoted[4];"###, r###"_74 = copy _84 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_83 = const run::promoted[5];"###, r###"_74 = copy _83 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_82 = const run::promoted[6];"###, r###"_74 = copy _82 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_81 = const run::promoted[7];"###, r###"_74 = copy _81 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_80 = const run::promoted[8];"###, r###"_74 = copy _80 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###], r###"goto -> bb65;"###⟩,
    ⟨[r###"_73 = copy _74;"###, r###"_96 = copy (_1.12: OrientationArg);"###], r###"_95 = <OrientationArg as Into<Orientation>>::into(move _96) -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[], r###"_94 = OrientedBackend::<'_>::new(copy _73, move _95) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[r###"_98 = &_94;"###, r###"_97 = copy _98 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###, r###"_103 = discriminant((*_47));"###], r###"switchInt(move _103) -> [0: bb73, 1: bb72, 2: bb71, 3: bb70, 4: bb69, 5: bb68, 6: bb68, otherwise: bb5];"###⟩,
    ⟨[], r###"_130 = panic(const "internal error: entered unreachable code") -> unwind unreachable;"###⟩,
    ⟨[r###"_124 = &(((*_47) as Equivalent).0: std::string::String);"###, r###"_125 = &(((*_47) as Equivalent).1: std::string::String);"###, r###"_126 = Equivalent;"###], r###"_127 = <std::string::String as Deref>::deref(copy _124) -> [return: bb81, unwind unreachable];"###⟩,
    ⟨[r###"_118 = &(((*_47) as Includes).0: std::string::String);"###, r###"_119 = &(((*_47) as Includes).1: std::string::String);"###, r###"_120 = Includes;"###], r###"_121 = <std::string::String as Deref>::deref(copy _118) -> [return: bb79, unwind unreachable];"###⟩,
    ⟨[r###"_112 = &(((*_47) as Overlap).0: std::string::String);"###, r###"_113 = &(((*_47) as Overlap).1: std::string::String);"###, r###"_114 = Overlap;"###], r###"_115 = <std::string::String as Deref>::deref(copy _112) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[r###"_107 = &(((*_47) as Match).0: std::string::String);"###, r###"_108 = &(((*_47) as Match).1: std::string::String);"###], r###"_109 = <std::string::String as Deref>::deref(copy _107) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨[r###"_104 = &(((*_47) as Empty).0: std::string::String);"###], r###"_105 = <std::string::String as Deref>::deref(copy _104) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨[r###"_106 = &_2;"###], r###"_102 = analyze_empty_with_backend(copy _105, copy _106, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"_110 = <std::string::String as Deref>::deref(copy _108) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨[r###"_111 = &_2;"###], r###"_102 = analyze_match_with_backend(copy _109, copy _110, copy _111, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"_116 = <std::string::String as Deref>::deref(copy _113) -> [return: bb78, unwind unreachable];"###⟩,
    ⟨[r###"_117 = &_2;"###], r###"_102 = analyze_binary_with_backend(move _114, copy _115, copy _116, copy _117, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"_122 = <std::string::String as Deref>::deref(copy _119) -> [return: bb80, unwind unreachable];"###⟩,
    ⟨[r###"_123 = &_2;"###], r###"_102 = analyze_binary_with_backend(move _120, copy _121, copy _122, copy _123, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"_128 = <std::string::String as Deref>::deref(copy _125) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[r###"_129 = &_2;"###], r###"_102 = analyze_binary_with_backend(move _126, copy _127, copy _128, copy _129, copy _97) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"_101 = Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>(move _102, render_analysis_error) -> [return: bb84, unwind unreachable];"###⟩,
    ⟨[], r###"_100 = <Result<regexrel::Report, (u8, std::string::String)> as Try>::branch(move _101) -> [return: bb85, unwind unreachable];"###⟩,
    ⟨[r###"_131 = discriminant(_100);"###], r###"switchInt(move _131) -> [0: bb86, 1: bb87, otherwise: bb5];"###⟩,
    ⟨[r###"_133 = move ((_100 as Continue).0: regexrel::Report);"###, r###"_99 = move _133;"###, r###"_134 = copy (_1.6: bool);"###], r###"switchInt(move _134) -> [0: bb109, otherwise: bb88];"###⟩,
    ⟨[r###"_132 = move ((_100 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _132) -> [return: bb136, unwind unreachable];"###⟩,
    ⟨[r###"_135 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128);"###, r###"_136 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).6: u128);"###], r###"_137 = Instant::now() -> [return: bb89, unwind unreachable];"###⟩,
    ⟨[r###"_142 = &_99;"###], r###"_141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨[], r###"_140 = Result::<std::string::String, serde_json::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:554:70: 554:77}>(move _141, const ZeroSized: {closure@src/main.rs:554:70: 554:77}) -> [return: bb91, unwind unreachable];"###⟩,
    ⟨[], r###"_139 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _140) -> [return: bb92, unwind unreachable];"###⟩,
    ⟨[r###"_143 = discriminant(_139);"###], r###"switchInt(move _143) -> [0: bb93, 1: bb94, otherwise: bb5];"###⟩,
    ⟨[r###"_145 = move ((_139 as Continue).0: std::string::String);"###, r###"_138 = move _145;"###, r###"_149 = &_137;"###], r###"_148 = Instant::elapsed(move _149) -> [return: bb95, unwind unreachable];"###⟩,
    ⟨[r###"_144 = move ((_139 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _144) -> [return: bb135, unwind unreachable];"###⟩,
    ⟨[r###"_147 = &_148;"###], r###"_146 = Duration::as_millis(move _147) -> [return: bb96, unwind unreachable];"###⟩,
    ⟨[r###"(((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128) = move _146;"###, r###"_151 = &mut ((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"###], r###"_150 = Timings::refresh_total(move _151) -> [return: bb97, unwind unreachable];"###⟩,
    ⟨[r###"_154 = &mut _138;"###, r###"_155 = const "rendering_ms";"###, r###"_156 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128);"###], r###"_153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];"###⟩,
    ⟨[], r###"_152 = <Result<(), (u8, std::string::String)> as Try>::branch(move _153) -> [return: bb99, unwind unreachable];"###⟩,
    ⟨[r###"_157 = discriminant(_152);"###], r###"switchInt(move _157) -> [0: bb100, 1: bb101, otherwise: bb5];"###⟩,
    ⟨[r###"_161 = &mut _138;"###, r###"_162 = const "total_ms";"###, r###"_163 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).6: u128);"###], r###"_160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];"###⟩,
    ⟨[r###"_158 = move ((_152 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _158) -> [return: bb134, unwind unreachable];"###⟩,
    ⟨[], r###"_159 = <Result<(), (u8, std::string::String)> as Try>::branch(move _160) -> [return: bb103, unwind unreachable];"###⟩,
    ⟨[r###"_164 = discriminant(_159);"###], r###"switchInt(move _164) -> [0: bb104, 1: bb105, otherwise: bb5];"###⟩,
    ⟨[r###"_169 = &_138;"###, r###"_168 = (move _169,);"###, r###"_216 = no_retag copy (_168.0: &std::string::String);"###], r###"_171 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _216) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_165 = move ((_159 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###], r###"_0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _165) -> [return: bb134, unwind unreachable];"###⟩,
    ⟨[r###"_170 = [move _171];"###, r###"_172 = const b"\xc0\x01\n\x00";"###, r###"_173 = &_170;"###], r###"_167 = Arguments::<'_>::new::<4, 1>(move _172, copy _173) -> [return: bb107, unwind unreachable];"###⟩,
    ⟨[], r###"_166 = std::io::_print(move _167) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_138) -> [return: bb127, unwind unreachable];"###⟩,
    ⟨[], r###"_174 = Instant::now() -> [return: bb110, unwind unreachable];"###⟩,
    ⟨[r###"_176 = &_99;"###, r###"_177 = copy (_1.7: bool);"###], r###"_175 = render_text(copy _176, move _177) -> [return: bb111, unwind unreachable];"###⟩,
    ⟨[r###"_181 = &_174;"###], r###"_180 = Instant::elapsed(move _181) -> [return: bb112, unwind unreachable];"###⟩,
    ⟨[r###"_179 = &_180;"###], r###"_178 = Duration::as_millis(move _179) -> [return: bb113, unwind unreachable];"###⟩,
    ⟨[r###"(((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128) = move _178;"###, r###"_183 = &mut ((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"###], r###"_182 = Timings::refresh_total(move _183) -> [return: bb114, unwind unreachable];"###⟩,
    ⟨[r###"_186 = &_175;"###], r###"_185 = <std::string::String as Deref>::deref(move _186) -> [return: bb115, unwind unreachable];"###⟩,
    ⟨[], r###"_184 = core::str::<impl str>::rfind::<&str>(copy _185, const TIMING_PLACEHOLDER) -> [return: bb116, unwind unreachable];"###⟩,
    ⟨[r###"_187 = discriminant(_184);"###], r###"switchInt(move _187) -> [1: bb117, 0: bb123, otherwise: bb5];"###⟩,
    ⟨[r###"_188 = copy ((_184 as Some).0: usize);"###, r###"_190 = &((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"###], r###"_189 = render_timing_line(copy _190) -> [return: bb118, unwind unreachable];"###⟩,
    ⟨[r###"_192 = &mut _175;"###, r###"_196 = const TIMING_PLACEHOLDER;"###], r###"_195 = core::str::<impl str>::len(move _196) -> [return: bb119, unwind unreachable];"###⟩,
    ⟨[r###"_197 = AddWithOverflow(copy _188, copy _195);"###], r###"assert(!move (_197.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _188, move _195) -> [success: bb120, unwind unreachable];"###⟩,
    ⟨[r###"_194 = move (_197.0: usize);"###, r###"_193 = std::ops::Range::<usize> { start: copy _188, end: move _194 };"###, r###"_199 = &_189;"###], r###"_198 = <std::string::String as Deref>::deref(copy _199) -> [return: bb121, unwind unreachable];"###⟩,
    ⟨[], r###"_191 = std::string::String::replace_range::<std::ops::Range<usize>>(move _192, move _193, copy _198) -> [return: bb122, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_189) -> [return: bb123, unwind unreachable];"###⟩,
    ⟨[r###"_203 = &_175;"###, r###"_202 = (move _203,);"###, r###"_217 = no_retag copy (_202.0: &std::string::String);"###], r###"_205 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _217) -> [return: bb124, unwind unreachable];"###⟩,
    ⟨[r###"_204 = [move _205];"###, r###"_206 = const b"\xc0\x00";"###, r###"_207 = &_204;"###], r###"_201 = Arguments::<'_>::new::<2, 1>(move _206, copy _207) -> [return: bb125, unwind unreachable];"###⟩,
    ⟨[], r###"_200 = std::io::_print(move _201) -> [return: bb126, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_175) -> [return: bb127, unwind unreachable];"###⟩,
    ⟨[r###"_209 = copy (_1.9: FailOn);"###, r###"_210 = copy (_99.4: regexrel::Verdict);"###], r###"_208 = policy_fails(move _209, move _210) -> [return: bb128, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _208) -> [0: bb130, otherwise: bb129];"###⟩,
    ⟨[r###"_212 = copy (_2.5: i32);"###, r###"_211 = move _212 as u8 (IntToInt);"###, r###"_0 = Result::<u8, (u8, std::string::String)>::Ok(move _211);"###], r###"goto -> bb131;"###⟩,
    ⟨[r###"_0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);"###], r###"goto -> bb131;"###⟩,
    ⟨[], r###"drop(_99) -> [return: bb132, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_94) -> [return: bb133, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb138, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_138) -> [return: bb135, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_99) -> [return: bb136, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_94) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb138, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli17783 : Body :=
  ⟨17783, 17787, 17792, r###"const run::promoted[0]: &&str = {"###, 1, [
    ⟨[r###"_1 = const regexrel::parser::SYNTAX_HELP;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17794 : Body :=
  ⟨17794, 17798, 17803, r###"const run::promoted[1]: &PortfolioBackend = {"###, 1, [
    ⟨[r###"_1 = PortfolioBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17805 : Body :=
  ⟨17805, 17809, 17814, r###"const run::promoted[2]: &HkcBackend = {"###, 1, [
    ⟨[r###"_1 = HkcBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17816 : Body :=
  ⟨17816, 17820, 17825, r###"const run::promoted[3]: &AntichainBackend = {"###, 1, [
    ⟨[r###"_1 = AntichainBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17827 : Body :=
  ⟨17827, 17831, 17836, r###"const run::promoted[4]: &AntimirovBackend = {"###, 1, [
    ⟨[r###"_1 = AntimirovBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17838 : Body :=
  ⟨17838, 17842, 17847, r###"const run::promoted[5]: &DerivativeBackend = {"###, 1, [
    ⟨[r###"_1 = DerivativeBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17849 : Body :=
  ⟨17849, 17853, 17858, r###"const run::promoted[6]: &MinimizedBackend = {"###, 1, [
    ⟨[r###"_1 = MinimizedBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17860 : Body :=
  ⟨17860, 17864, 17869, r###"const run::promoted[7]: &ReversalBackend = {"###, 1, [
    ⟨[r###"_1 = ReversalBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17871 : Body :=
  ⟨17871, 17875, 17880, r###"const run::promoted[8]: &AutomataBackend = {"###, 1, [
    ⟨[r###"_1 = AutomataBackend;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli17882 : Body :=
  ⟨17882, 17902, 17932, r###"fn run::{closure#0}(_1: {closure@src/main.rs:464:18: 464:25}, _2: ConfigError) -> (u8, std::string::String) {"###, 1, [
    ⟨[r###"_7 = &_2;"###, r###"_6 = (move _7,);"###, r###"_12 = no_retag copy (_6.0: &regexrel::config::ConfigError);"###], r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<ConfigError>(copy _12) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = [move _9];"###, r###"_10 = const b"\x15configuration error: \xc0\x00";"###, r###"_11 = &_8;"###], r###"_5 = Arguments::<'_>::new::<24, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = (const INPUT_ERROR_EXIT, move _3);"###], r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli17939 : Body :=
  ⟨17939, 17959, 17989, r###"fn run::{closure#1}(_1: {closure@src/main.rs:467:18: 467:25}, _2: ConfigError) -> (u8, std::string::String) {"###, 1, [
    ⟨[r###"_7 = &_2;"###, r###"_6 = (move _7,);"###, r###"_12 = no_retag copy (_6.0: &regexrel::config::ConfigError);"###], r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<ConfigError>(copy _12) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = [move _9];"###, r###"_10 = const b"\x15configuration error: \xc0\x00";"###, r###"_11 = &_8;"###], r###"_5 = Arguments::<'_>::new::<24, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = (const INPUT_ERROR_EXIT, move _3);"###], r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli17996 : Body :=
  ⟨17996, 18016, 18046, r###"fn run::{closure#2}(_1: {closure@src/main.rs:470:64: 470:71}, _2: toml::ser::Error) -> (u8, std::string::String) {"###, 1, [
    ⟨[r###"_7 = &_2;"###, r###"_6 = (move _7,);"###, r###"_12 = no_retag copy (_6.0: &toml::ser::Error);"###], r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<toml::ser::Error>(copy _12) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = [move _9];"###, r###"_10 = const b".internal error while rendering configuration: \xc0\x00";"###, r###"_11 = &_8;"###], r###"_5 = Arguments::<'_>::new::<49, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = (const INTERNAL_ERROR_EXIT, move _3);"###], r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli18055 : Body :=
  ⟨18055, 18075, 18105, r###"fn run::{closure#3}(_1: {closure@src/main.rs:554:70: 554:77}, _2: serde_json::Error) -> (u8, std::string::String) {"###, 1, [
    ⟨[r###"_7 = &_2;"###, r###"_6 = (move _7,);"###, r###"_12 = no_retag copy (_6.0: &serde_json::Error);"###], r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<serde_json::Error>(copy _12) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = [move _9];"###, r###"_10 = const b"%internal error while rendering JSON: \xc0\x00";"###, r###"_11 = &_8;"###], r###"_5 = Arguments::<'_>::new::<40, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = format(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = (const INTERNAL_ERROR_EXIT, move _3);"###], r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli18639 : Body :=
  ⟨18639, 18655, 18698, r###"fn load_config(_1: Option<&Path>) -> Result<Config, ConfigError> {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [1: bb1, 0: bb2, otherwise: bb9];"###⟩,
    ⟨[r###"_3 = copy ((_1 as Some).0: &std::path::Path);"###], r###"_0 = Config::load_raw(copy _3) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_5 = const "regexrel.toml";"###], r###"_4 = Path::new::<str>(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = Path::is_file(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _6) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"_0 = Config::load_raw(copy _4) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <Config as Default>::default() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Config, ConfigError>::Ok(move _7);"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli18704 : Body :=
  ⟨18704, 18740, 18817, r###"fn apply_overrides(_1: &Cli, _2: &mut Config) -> () {"###, 1, [
    ⟨[r###"_3 = discriminant(((*_1).1: std::option::Option<AlphabetArg>));"###], r###"switchInt(move _3) -> [1: bb1, 0: bb3, otherwise: bb14];"###⟩,
    ⟨[r###"_4 = copy ((((*_1).1: std::option::Option<AlphabetArg>) as Some).0: AlphabetArg);"###], r###"_5 = <AlphabetArg as Into<Alphabet>>::into(copy _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"((*_2).0: regexrel::Alphabet) = move _5;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_6 = discriminant(((*_1).2: std::option::Option<usize>));"###], r###"switchInt(move _6) -> [1: bb4, 0: bb5, otherwise: bb14];"###⟩,
    ⟨[r###"_7 = copy ((((*_1).2: std::option::Option<usize>) as Some).0: usize);"###, r###"((*_2).1: usize) = copy _7;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_8 = discriminant(((*_1).3: std::option::Option<u64>));"###], r###"switchInt(move _8) -> [1: bb6, 0: bb7, otherwise: bb14];"###⟩,
    ⟨[r###"_9 = copy ((((*_1).3: std::option::Option<u64>) as Some).0: u64);"###, r###"((*_2).2: u64) = copy _9;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_10 = discriminant(((*_1).4: std::option::Option<usize>));"###], r###"switchInt(move _10) -> [1: bb8, 0: bb9, otherwise: bb14];"###⟩,
    ⟨[r###"_11 = copy ((((*_1).4: std::option::Option<usize>) as Some).0: usize);"###, r###"((*_2).3: usize) = copy _11;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_12 = discriminant(((*_1).5: std::option::Option<bool>));"###], r###"switchInt(move _12) -> [1: bb10, 0: bb11, otherwise: bb14];"###⟩,
    ⟨[r###"_13 = copy ((((*_1).5: std::option::Option<bool>) as Some).0: bool);"###, r###"((*_2).4: bool) = copy _13;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_14 = discriminant(((*_1).10: std::option::Option<i32>));"###], r###"switchInt(move _14) -> [1: bb12, 0: bb13, otherwise: bb14];"###⟩,
    ⟨[r###"_15 = copy ((((*_1).10: std::option::Option<i32>) as Some).0: i32);"###, r###"((*_2).5: i32) = copy _15;"###], r###"goto -> bb13;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli19168 : Body :=
  ⟨19168, 19266, 19450, r###"fn render_analysis_error(_1: AnalyzeError) -> (u8, std::string::String) {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_37 = move ((_1 as Internal).0: std::string::String);"###], r###"_43 = args() -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_3 = move ((_1 as Input).0: regexrel::FrontendError);"###, r###"_10 = discriminant((_3.0: regexrel::FrontendErrorKind));"###], r###"switchInt(move _10) -> [0: bb5, 1: bb4, otherwise: bb1];"###⟩,
    ⟨[r###"_9 = const "unsupported";"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_9 = const "syntax";"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_8 = &_9;"###, r###"_11 = &(_3.2: usize);"###, r###"_12 = &(_3.3: usize);"###, r###"_13 = &(_3.1: std::string::String);"###, r###"_7 = (move _8, move _11, move _12, move _13);"###, r###"_56 = no_retag copy (_7.0: &&str);"###], r###"_15 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _56) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_57 = no_retag copy (_7.1: &usize);"###], r###"_16 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _57) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_58 = no_retag copy (_7.2: &usize);"###], r###"_17 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _58) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_59 = no_retag copy (_7.3: &std::string::String);"###], r###"_18 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _59) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_14 = [move _15, move _16, move _17, move _18];"###, r###"_19 = const b"\rinput error [\xc0\x0b] at bytes \xc0\x02..\xc0\x02: \xc0\x00";"###, r###"_20 = &_14;"###], r###"_6 = Arguments::<'_>::new::<37, 4>(move _19, copy _20) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = format(move _6) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = must_use::<std::string::String>(move _5) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_21 = discriminant((_3.4: std::option::Option<std::string::String>));"###], r###"switchInt(move _21) -> [1: bb14, 0: bb22, otherwise: bb1];"###⟩,
    ⟨[r###"_22 = move (((_3.4: std::option::Option<std::string::String>) as Some).0: std::string::String);"###, r###"_24 = &mut _4;"###, r###"_31 = &_22;"###, r###"_30 = (move _31,);"###, r###"_60 = no_retag copy (_30.0: &std::string::String);"###], r###"_33 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _60) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_32 = [move _33];"###, r###"_34 = const b"\x07\nhint: \xc0\x00";"###, r###"_35 = &_32;"###], r###"_29 = Arguments::<'_>::new::<10, 1>(move _34, copy _35) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = format(move _29) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = must_use::<std::string::String>(move _28) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_26 = &_27;"###], r###"_25 = <std::string::String as Deref>::deref(copy _26) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = std::string::String::push_str(move _24, copy _25) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_27) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_22) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_36 = move _4;"###, r###"_0 = (const INPUT_ERROR_EXIT, move _36);"###], r###"drop((_3.1: std::string::String)) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = <std::env::Args as Iterator>::map::<std::string::String, {closure@src/main.rs:720:22: 720:27}>(move _43, const ZeroSized: {closure@src/main.rs:720:22: 720:27}) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_41 = <std::iter::Map<std::env::Args, {closure@src/main.rs:720:22: 720:27}> as Iterator>::collect::<Vec<std::string::String>>(move _42) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_40 = &_41;"###], r###"_39 = <Vec<std::string::String> as Deref>::deref(move _40) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_44 = const " ";"###], r###"_38 = std::slice::<impl [std::string::String]>::join::<&str>(copy _39, move _44) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_41) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_49 = &_37;"###, r###"_50 = &_38;"###, r###"_48 = (move _49, move _50);"###, r###"_61 = no_retag copy (_48.0: &std::string::String);"###], r###"_52 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _61) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_62 = no_retag copy (_48.1: &std::string::String);"###], r###"_53 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _62) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_51 = [move _52, move _53];"###, r###"_54 = const b"\x10internal error: \xc0\x19\nreproduce locally with: \xc0\x15\nno data was uploaded\x00";"###, r###"_55 = &_51;"###], r###"_47 = Arguments::<'_>::new::<68, 2>(move _54, copy _55) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = format(move _47) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = must_use::<std::string::String>(move _46) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_0 = (const INTERNAL_ERROR_EXIT, move _45);"###], r###"drop(_38) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_37) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli19482 : Body :=
  ⟨19482, 19501, 19530, r###"fn render_analysis_error::{closure#0}(_1: &mut {closure@src/main.rs:720:22: 720:27}, _2: std::string::String) -> std::string::String {"###, 1, [
    ⟨[r###"_6 = &_2;"###, r###"_5 = (move _6,);"###, r###"_11 = no_retag copy (_5.0: &std::string::String);"###], r###"_8 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _11) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = [move _8];"###, r###"_9 = const b"\xc0\x00";"###, r###"_10 = &_7;"###], r###"_4 = Arguments::<'_>::new::<2, 1>(move _9, copy _10) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = format(move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = must_use::<std::string::String>(move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli16388 : Body :=
  ⟨16388, 16465, 16614, r###"fn main() -> ExitCode {"###, 1, [
    ⟨[], r###"_2 = args() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_1 = <std::env::Args as Iterator>::collect::<Vec<std::string::String>>(move _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &_1;"###], r###"_4 = <Vec<std::string::String> as Deref>::deref(copy _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = rewrite_draw_option(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &_3;"###], r###"_8 = <Vec<std::string::String> as Deref>::deref(copy _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = expand_benchmark_file(copy _8) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_11 = discriminant(_7);"###], r###"switchInt(move _11) -> [0: bb8, 1: bb9, otherwise: bb7];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_10 = discriminant(((_7 as Ok).0: std::option::Option<std::vec::Vec<std::string::String>>));"###], r###"switchInt(move _10) -> [0: bb10, 1: bb11, otherwise: bb7];"###⟩,
    ⟨[r###"_14 = move ((_7 as Err).0: std::string::String);"###, r###"_18 = &_14;"###, r###"_17 = (move _18,);"###, r###"_37 = no_retag copy (_17.0: &std::string::String);"###], r###"_20 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _37) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_13 = &_3;"###], r###"_6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move ((((_7 as Ok).0: std::option::Option<std::vec::Vec<std::string::String>>) as Some).0: std::vec::Vec<std::string::String>);"###], r###"_6 = <Cli as Parser>::parse_from::<Vec<std::string::String>, std::string::String>(copy _12) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_19 = [move _20];"###, r###"_21 = const b"\xc0\x01\n\x00";"###, r###"_22 = &_19;"###], r###"_16 = Arguments::<'_>::new::<4, 1>(move _21, copy _22) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = std::io::_eprint(move _16) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <ExitCode as From<u8>>::from(const INPUT_ERROR_EXIT) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_24 = move _6;"###], r###"_23 = run(move _24) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_25 = discriminant(_23);"###], r###"switchInt(move _25) -> [0: bb18, 1: bb17, otherwise: bb7];"###⟩,
    ⟨[r###"_27 = copy (((_23 as Err).0: (u8, std::string::String)).0: u8);"###, r###"_28 = move (((_23 as Err).0: (u8, std::string::String)).1: std::string::String);"###, r###"_32 = &_28;"###, r###"_31 = (move _32,);"###, r###"_38 = no_retag copy (_31.0: &std::string::String);"###], r###"_34 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _38) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_26 = copy ((_23 as Ok).0: u8);"###], r###"_0 = <ExitCode as From<u8>>::from(copy _26) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_33 = [move _34];"###, r###"_35 = const b"\xc0\x01\n\x00";"###, r###"_36 = &_33;"###], r###"_30 = Arguments::<'_>::new::<4, 1>(move _35, copy _36) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = std::io::_eprint(move _30) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <ExitCode as From<u8>>::from(copy _27) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_28) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_40 = discriminant(_23);"###], r###"switchInt(move _40) -> [1: bb29, 0: bb29, otherwise: bb7];"###⟩,
    ⟨[], r###"drop(_14) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_39 = discriminant(_7);"###], r###"switchInt(move _39) -> [0: bb15, 1: bb15, otherwise: bb7];"###⟩]⟩

def cliBodies : List Body := [
  cli7230,
  cli8406,
  cli16620,
  cli17783,
  cli17794,
  cli17805,
  cli17816,
  cli17827,
  cli17838,
  cli17849,
  cli17860,
  cli17871,
  cli17882,
  cli17939,
  cli17996,
  cli18055,
  cli18639,
  cli18704,
  cli19168,
  cli19482,
  cli16388]


end RegexRel.SourceMatch.PublicPin
