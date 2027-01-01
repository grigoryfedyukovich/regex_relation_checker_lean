import RegexRel.OneReader.ReportHelpers

/-! Shared capture/lowering gate for the two first-party relation BFS loops.
This module does not certify search results: the calls are still to be
discharged against the shared service world. -/
namespace RegexRel.OneReader.RelationSearchCapture
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

inductive Kind where
  | product | single
  deriving DecidableEq, Repr

def productCapture : Capture := ⟨13240,13453,
  "fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {",
  [([], "_5 = Instant::now() -> [return: bb1, unwind unreachable];"),
   (["_7 = copy ((*_4).2: u64);"], "_6 = Duration::from_millis(move _7) -> [return: bb2, unwind unreachable];"),
   ([], "_9 = Nfa::start_subset(copy _2) -> [return: bb3, unwind unreachable];"),
   ([], "_10 = Nfa::start_subset(copy _3) -> [return: bb4, unwind unreachable];"),
   (["_8 = analysis::ProductKey { left: move _9, right: move _10 };"], "_12 = Box::<[analysis::SearchNode<analysis::ProductKey>; 1]>::new_uninit() -> [return: bb5, unwind unreachable];"),
   (["_15 = &_8;"], "_14 = <analysis::ProductKey as Clone>::clone(move _15) -> [return: bb6, unwind unreachable];"),
   (["_16 = std::option::Option::<(usize, char)>::None;", "_13 = analysis::SearchNode::<analysis::ProductKey> { key: move _14, parent: move _16 };", "_136 = copy (_12.0: std::ptr::Unique<std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>>) as *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> (BoxDerefTransmute);", "_137 = copy _136 as *const () (PtrToPtr);", "_138 = copy _137 as usize (Transmute);", "_139 = Sub(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_140 = BitAnd(copy _138, copy _139);", "_141 = Eq(copy _140, const 0_usize);"], "assert(copy _141, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _138) -> [success: bb88, unwind unreachable];"),
   ([], "_17 = HashSet::<analysis::ProductKey>::new() -> [return: bb8, unwind unreachable];"),
   (["_19 = &mut _17;"], "_18 = HashSet::<analysis::ProductKey>::insert(move _19, copy _8) -> [return: bb9, unwind unreachable];"),
   (["_21 = [const 0_usize];"], "_20 = <VecDeque<usize> as From<[usize; 1]>>::from(move _21) -> [return: bb10, unwind unreachable];"),
   (["_22 = const 0_usize;"], "goto -> bb11;"),
   (["_24 = &mut _20;"], "_23 = VecDeque::<usize>::pop_front(move _24) -> [return: bb12, unwind unreachable];"),
   (["_25 = discriminant(_23);"], "switchInt(move _25) -> [1: bb13, 0: bb77, otherwise: bb50];"),
   (["_26 = copy ((_23 as Some).0: usize);", "_30 = &_5;"], "_29 = Instant::elapsed(move _30) -> [return: bb14, unwind unreachable];"),
   (["_28 = &_29;", "_31 = &_6;"], "_27 = <Duration as PartialOrd>::ge(move _28, move _31) -> [return: bb15, unwind unreachable];"),
   ([], "switchInt(move _27) -> [0: bb18, otherwise: bb16];"),
   (["_32 = BackendStatus::Timeout;", "_34 = &_11;"], "_33 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _34) -> [return: bb17, unwind unreachable];"),
   (["_35 = copy _22;"], "_0 = analysis::stopped_result(move _32, move _33, move _35, copy _5) -> [return: bb84, unwind unreachable];"),
   (["_40 = &_11;"], "_39 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _40, copy _26) -> [return: bb19, unwind unreachable];"),
   (["_38 = &(((*_39).0: analysis::ProductKey).0: std::vec::Vec<usize>);"], "_37 = <Vec<usize> as Deref>::deref(copy _38) -> [return: bb20, unwind unreachable];"),
   ([], "_36 = Nfa::is_accepting(copy _2, copy _37) -> [return: bb21, unwind unreachable];"),
   (["_45 = &_11;"], "_44 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _45, copy _26) -> [return: bb22, unwind unreachable];"),
   (["_43 = &(((*_44).0: analysis::ProductKey).1: std::vec::Vec<usize>);"], "_42 = <Vec<usize> as Deref>::deref(copy _43) -> [return: bb23, unwind unreachable];"),
   ([], "_41 = Nfa::is_accepting(copy _3, copy _42) -> [return: bb24, unwind unreachable];"),
   ([], "_46 = analysis::classify_relation(copy _1, copy _36, copy _41) -> [return: bb25, unwind unreachable];"),
   (["_47 = discriminant(_46);"], "switchInt(move _47) -> [1: bb26, 0: bb36, otherwise: bb50];"),
   (["_48 = copy ((_46 as Some).0: &str);", "_52 = &_5;"], "_51 = Instant::elapsed(move _52) -> [return: bb27, unwind unreachable];"),
   (["_50 = &_51;"], "_49 = Duration::as_millis(move _50) -> [return: bb28, unwind unreachable];"),
   ([], "_53 = Instant::now() -> [return: bb29, unwind unreachable];"),
   (["_56 = &_11;"], "_55 = <Vec<analysis::SearchNode<analysis::ProductKey>> as Deref>::deref(copy _56) -> [return: bb30, unwind unreachable];"),
   ([], "_54 = analysis::reconstruct::<analysis::ProductKey>(copy _55, copy _26) -> [return: bb31, unwind unreachable];"),
   (["_60 = &_53;"], "_59 = Instant::elapsed(move _60) -> [return: bb32, unwind unreachable];"),
   (["_58 = &_59;"], "_57 = Duration::as_millis(move _58) -> [return: bb33, unwind unreachable];"),
   (["_61 = BackendStatus::Found;", "_62 = std::option::Option::<std::string::String>::Some(copy _54);"], "_64 = <str as ToOwned>::to_owned(copy _48) -> [return: bb34, unwind unreachable];"),
   (["_63 = std::option::Option::<std::string::String>::Some(move _64);", "_66 = &_11;"], "_65 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _66) -> [return: bb35, unwind unreachable];"),
   (["_67 = copy _22;", "_0 = BackendResult { status: move _61, witness: move _62, relation: move _63, visited_states: move _65, generated_transitions: move _67, analysis_ms: copy _49, witness_extraction_ms: copy _57 };"], "goto -> bb84;"),
   (["_74 = &_11;"], "_73 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _74, copy _26) -> [return: bb37, unwind unreachable];"),
   (["_72 = &(((*_73).0: analysis::ProductKey).0: std::vec::Vec<usize>);"], "_71 = <Vec<usize> as Deref>::deref(copy _72) -> [return: bb38, unwind unreachable];"),
   ([], "_70 = Nfa::outgoing_sets(copy _2, copy _71) -> [return: bb39, unwind unreachable];"),
   (["_79 = &_11;"], "_78 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _79, copy _26) -> [return: bb40, unwind unreachable];"),
   (["_77 = &(((*_78).0: analysis::ProductKey).1: std::vec::Vec<usize>);"], "_76 = <Vec<usize> as Deref>::deref(copy _77) -> [return: bb41, unwind unreachable];"),
   ([], "_75 = Nfa::outgoing_sets(copy _3, copy _76) -> [return: bb42, unwind unreachable];"),
   ([], "_69 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::chain::<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>(move _70, move _75) -> [return: bb43, unwind unreachable];"),
   ([], "_68 = <std::iter::Chain<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>, FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>> as Iterator>::collect::<Vec<&CharSet>>(move _69) -> [return: bb44, unwind unreachable];"),
   (["_82 = &_68;"], "_81 = <Vec<&CharSet> as Deref>::deref(copy _82) -> [return: bb45, unwind unreachable];"),
   ([], "_80 = representative_chars::<&CharSet>(copy _81) -> [return: bb46, unwind unreachable];"),
   ([], "_83 = <Vec<char> as IntoIterator>::into_iter(copy _80) -> [return: bb47, unwind unreachable];"),
   (["_84 = move _83;"], "goto -> bb48;"),
   (["_86 = &mut _84;"], "_85 = <std::vec::IntoIter<char> as Iterator>::next(copy _86) -> [return: bb49, unwind unreachable];"),
   (["_87 = discriminant(_85);"], "switchInt(move _87) -> [0: bb52, 1: bb51, otherwise: bb50];"),
   ([], "unreachable;"),
   (["_88 = copy ((_85 as Some).0: char);", "_92 = &_5;"], "_91 = Instant::elapsed(move _92) -> [return: bb53, unwind unreachable];"),
   ([], "drop(_84) -> [return: bb76, unwind unreachable];"),
   (["_90 = &_91;", "_93 = &_6;"], "_89 = <Duration as PartialOrd>::ge(move _90, move _93) -> [return: bb54, unwind unreachable];"),
   ([], "switchInt(move _89) -> [0: bb57, otherwise: bb55];"),
   (["_94 = BackendStatus::Timeout;", "_96 = &_11;"], "_95 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _96) -> [return: bb56, unwind unreachable];"),
   (["_97 = copy _22;"], "_0 = analysis::stopped_result(move _94, move _95, move _97, copy _5) -> [return: bb82, unwind unreachable];"),
   (["_98 = AddWithOverflow(copy _22, const 1_usize);"], "assert(!move (_98.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _22, const 1_usize) -> [success: bb58, unwind unreachable];"),
   (["_22 = move (_98.0: usize);", "_104 = &_11;"], "_103 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _104, copy _26) -> [return: bb59, unwind unreachable];"),
   (["_102 = &(((*_103).0: analysis::ProductKey).0: std::vec::Vec<usize>);"], "_101 = <Vec<usize> as Deref>::deref(copy _102) -> [return: bb60, unwind unreachable];"),
   ([], "_100 = Nfa::step(copy _2, copy _101, copy _88) -> [return: bb61, unwind unreachable];"),
   (["_109 = &_11;"], "_108 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _109, copy _26) -> [return: bb62, unwind unreachable];"),
   (["_107 = &(((*_108).0: analysis::ProductKey).1: std::vec::Vec<usize>);"], "_106 = <Vec<usize> as Deref>::deref(copy _107) -> [return: bb63, unwind unreachable];"),
   ([], "_105 = Nfa::step(copy _3, copy _106, copy _88) -> [return: bb64, unwind unreachable];"),
   (["_99 = analysis::ProductKey { left: move _100, right: move _105 };", "_111 = &mut _17;", "_113 = &_99;"], "_112 = <analysis::ProductKey as Clone>::clone(move _113) -> [return: bb65, unwind unreachable];"),
   ([], "_110 = HashSet::<analysis::ProductKey>::insert(move _111, move _112) -> [return: bb66, unwind unreachable];"),
   ([], "switchInt(move _110) -> [0: bb68, otherwise: bb67];"),
   (["_116 = &_11;"], "_115 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _116) -> [return: bb69, unwind unreachable];"),
   ([], "drop(_99) -> [return: bb48, unwind unreachable];"),
   (["_117 = copy ((*_4).1: usize);", "_114 = Ge(move _115, move _117);"], "switchInt(move _114) -> [0: bb73, otherwise: bb70];"),
   (["_118 = BackendStatus::StateLimit;", "_120 = &_11;"], "_119 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _120) -> [return: bb71, unwind unreachable];"),
   (["_121 = copy _22;"], "_0 = analysis::stopped_result(move _118, move _119, move _121, copy _5) -> [return: bb72, unwind unreachable];"),
   ([], "drop(_99) -> [return: bb82, unwind unreachable];"),
   (["_123 = &_11;"], "_122 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _123) -> [return: bb74, unwind unreachable];"),
   (["_125 = &mut _11;", "_127 = move _99;", "_129 = (copy _26, copy _88);", "_128 = std::option::Option::<(usize, char)>::Some(move _129);", "_126 = analysis::SearchNode::<analysis::ProductKey> { key: move _127, parent: move _128 };"], "_124 = Vec::<analysis::SearchNode<analysis::ProductKey>>::push(move _125, move _126) -> [return: bb75, unwind unreachable];"),
   (["_131 = &mut _20;"], "_130 = VecDeque::<usize>::push_back(move _131, copy _122) -> [return: bb48, unwind unreachable];"),
   ([], "drop(_68) -> [return: bb11, unwind unreachable];"),
   (["_132 = BackendStatus::Exhausted;", "_134 = &_11;"], "_133 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _134) -> [return: bb78, unwind unreachable];"),
   (["_135 = copy _22;"], "_0 = analysis::stopped_result(move _132, move _133, move _135, copy _5) -> [return: bb79, unwind unreachable];"),
   ([], "drop(_20) -> [return: bb80, unwind unreachable];"),
   ([], "drop(_17) -> [return: bb81, unwind unreachable];"),
   ([], "drop(_11) -> [return: bb87, unwind unreachable];"),
   ([], "drop(_84) -> [return: bb83, unwind unreachable];"),
   ([], "drop(_68) -> [return: bb84, unwind unreachable];"),
   ([], "drop(_20) -> [return: bb85, unwind unreachable];"),
   ([], "drop(_17) -> [return: bb86, unwind unreachable];"),
   ([], "drop(_11) -> [return: bb87, unwind unreachable];"),
   ([], "return;"),
   (["_142 = copy _136 as *const () (PtrToPtr);", "_143 = copy _142 as usize (Transmute);", "_144 = Ne(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_145 = Eq(copy _143, const 0_usize);", "_146 = BitAnd(copy _145, copy _144);", "_147 = Not(copy _146);"], "assert(copy _147, \"null pointer dereference occurred\") -> [success: bb89, unwind unreachable];"),
   (["(((*_136).1: std::mem::ManuallyDrop<[analysis::SearchNode<analysis::ProductKey>; 1]>).0: [analysis::SearchNode<analysis::ProductKey>; 1]) = [move _13];"], "_11 = std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<analysis::ProductKey>, 1>(copy _12) -> [return: bb7, unwind unreachable];")]⟩

def singleCapture : Capture := ⟨13901,14084,
  "fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {",
  [([], "_3 = Instant::now() -> [return: bb1, unwind unreachable];"),
   (["_5 = copy ((*_2).2: u64);"], "_4 = Duration::from_millis(move _5) -> [return: bb2, unwind unreachable];"),
   ([], "_7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];"),
   (["_6 = SubsetKey(move _7);"], "_9 = Box::<[analysis::SearchNode<SubsetKey>; 1]>::new_uninit() -> [return: bb4, unwind unreachable];"),
   (["_12 = &_6;"], "_11 = <SubsetKey as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];"),
   (["_13 = std::option::Option::<(usize, char)>::None;", "_10 = analysis::SearchNode::<SubsetKey> { key: move _11, parent: move _13 };", "_115 = copy (_9.0: std::ptr::Unique<std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>>) as *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> (BoxDerefTransmute);", "_116 = copy _115 as *const () (PtrToPtr);", "_117 = copy _116 as usize (Transmute);", "_118 = Sub(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_119 = BitAnd(copy _117, copy _118);", "_120 = Eq(copy _119, const 0_usize);"], "assert(copy _120, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _117) -> [success: bb76, unwind unreachable];"),
   ([], "_14 = HashSet::<SubsetKey>::new() -> [return: bb7, unwind unreachable];"),
   (["_16 = &mut _14;"], "_15 = HashSet::<SubsetKey>::insert(move _16, copy _6) -> [return: bb8, unwind unreachable];"),
   (["_18 = [const 0_usize];"], "_17 = <VecDeque<usize> as From<[usize; 1]>>::from(move _18) -> [return: bb9, unwind unreachable];"),
   (["_19 = const 0_usize;"], "goto -> bb10;"),
   (["_21 = &mut _17;"], "_20 = VecDeque::<usize>::pop_front(move _21) -> [return: bb11, unwind unreachable];"),
   (["_22 = discriminant(_20);"], "switchInt(move _22) -> [1: bb12, 0: bb65, otherwise: bb41];"),
   (["_23 = copy ((_20 as Some).0: usize);", "_27 = &_3;"], "_26 = Instant::elapsed(move _27) -> [return: bb13, unwind unreachable];"),
   (["_25 = &_26;", "_28 = &_4;"], "_24 = <Duration as PartialOrd>::ge(move _25, move _28) -> [return: bb14, unwind unreachable];"),
   ([], "switchInt(move _24) -> [0: bb17, otherwise: bb15];"),
   (["_29 = BackendStatus::Timeout;", "_31 = &_8;"], "_30 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _31) -> [return: bb16, unwind unreachable];"),
   (["_32 = copy _19;"], "_0 = analysis::stopped_result(move _29, move _30, move _32, copy _3) -> [return: bb72, unwind unreachable];"),
   (["_37 = &_8;"], "_36 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _37, copy _23) -> [return: bb18, unwind unreachable];"),
   (["_35 = &(((*_36).0: analysis::SubsetKey).0: std::vec::Vec<usize>);"], "_34 = <Vec<usize> as Deref>::deref(copy _35) -> [return: bb19, unwind unreachable];"),
   ([], "_33 = Nfa::is_accepting(copy _1, copy _34) -> [return: bb20, unwind unreachable];"),
   ([], "switchInt(move _33) -> [0: bb31, otherwise: bb21];"),
   (["_41 = &_3;"], "_40 = Instant::elapsed(move _41) -> [return: bb22, unwind unreachable];"),
   (["_39 = &_40;"], "_38 = Duration::as_millis(move _39) -> [return: bb23, unwind unreachable];"),
   ([], "_42 = Instant::now() -> [return: bb24, unwind unreachable];"),
   (["_45 = &_8;"], "_44 = <Vec<analysis::SearchNode<SubsetKey>> as Deref>::deref(copy _45) -> [return: bb25, unwind unreachable];"),
   ([], "_43 = analysis::reconstruct::<SubsetKey>(copy _44, copy _23) -> [return: bb26, unwind unreachable];"),
   (["_49 = &_42;"], "_48 = Instant::elapsed(move _49) -> [return: bb27, unwind unreachable];"),
   (["_47 = &_48;"], "_46 = Duration::as_millis(move _47) -> [return: bb28, unwind unreachable];"),
   (["_50 = BackendStatus::Found;", "_51 = std::option::Option::<std::string::String>::Some(copy _43);", "_54 = const report::relation::IN_LANGUAGE;"], "_53 = <str as ToOwned>::to_owned(move _54) -> [return: bb29, unwind unreachable];"),
   (["_52 = std::option::Option::<std::string::String>::Some(move _53);", "_56 = &_8;"], "_55 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _56) -> [return: bb30, unwind unreachable];"),
   (["_57 = copy _19;", "_0 = BackendResult { status: move _50, witness: move _51, relation: move _52, visited_states: move _55, generated_transitions: move _57, analysis_ms: copy _38, witness_extraction_ms: copy _46 };"], "goto -> bb72;"),
   (["_63 = &_8;"], "_62 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _63, copy _23) -> [return: bb32, unwind unreachable];"),
   (["_61 = &(((*_62).0: analysis::SubsetKey).0: std::vec::Vec<usize>);"], "_60 = <Vec<usize> as Deref>::deref(copy _61) -> [return: bb33, unwind unreachable];"),
   ([], "_59 = Nfa::outgoing_sets(copy _1, copy _60) -> [return: bb34, unwind unreachable];"),
   ([], "_58 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::collect::<Vec<&CharSet>>(move _59) -> [return: bb35, unwind unreachable];"),
   (["_66 = &_58;"], "_65 = <Vec<&CharSet> as Deref>::deref(copy _66) -> [return: bb36, unwind unreachable];"),
   ([], "_64 = representative_chars::<&CharSet>(copy _65) -> [return: bb37, unwind unreachable];"),
   ([], "_67 = <Vec<char> as IntoIterator>::into_iter(copy _64) -> [return: bb38, unwind unreachable];"),
   (["_68 = move _67;"], "goto -> bb39;"),
   (["_70 = &mut _68;"], "_69 = <std::vec::IntoIter<char> as Iterator>::next(copy _70) -> [return: bb40, unwind unreachable];"),
   (["_71 = discriminant(_69);"], "switchInt(move _71) -> [0: bb43, 1: bb42, otherwise: bb41];"),
   ([], "unreachable;"),
   (["_72 = copy ((_69 as Some).0: char);", "_76 = &_3;"], "_75 = Instant::elapsed(move _76) -> [return: bb44, unwind unreachable];"),
   ([], "drop(_68) -> [return: bb64, unwind unreachable];"),
   (["_74 = &_75;", "_77 = &_4;"], "_73 = <Duration as PartialOrd>::ge(move _74, move _77) -> [return: bb45, unwind unreachable];"),
   ([], "switchInt(move _73) -> [0: bb48, otherwise: bb46];"),
   (["_78 = BackendStatus::Timeout;", "_80 = &_8;"], "_79 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _80) -> [return: bb47, unwind unreachable];"),
   (["_81 = copy _19;"], "_0 = analysis::stopped_result(move _78, move _79, move _81, copy _3) -> [return: bb70, unwind unreachable];"),
   (["_82 = AddWithOverflow(copy _19, const 1_usize);"], "assert(!move (_82.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _19, const 1_usize) -> [success: bb49, unwind unreachable];"),
   (["_19 = move (_82.0: usize);", "_88 = &_8;"], "_87 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _88, copy _23) -> [return: bb50, unwind unreachable];"),
   (["_86 = &(((*_87).0: analysis::SubsetKey).0: std::vec::Vec<usize>);"], "_85 = <Vec<usize> as Deref>::deref(copy _86) -> [return: bb51, unwind unreachable];"),
   ([], "_84 = Nfa::step(copy _1, copy _85, copy _72) -> [return: bb52, unwind unreachable];"),
   (["_83 = SubsetKey(move _84);", "_90 = &mut _14;", "_92 = &_83;"], "_91 = <SubsetKey as Clone>::clone(move _92) -> [return: bb53, unwind unreachable];"),
   ([], "_89 = HashSet::<SubsetKey>::insert(move _90, move _91) -> [return: bb54, unwind unreachable];"),
   ([], "switchInt(move _89) -> [0: bb56, otherwise: bb55];"),
   (["_95 = &_8;"], "_94 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _95) -> [return: bb57, unwind unreachable];"),
   ([], "drop(_83) -> [return: bb39, unwind unreachable];"),
   (["_96 = copy ((*_2).1: usize);", "_93 = Ge(move _94, move _96);"], "switchInt(move _93) -> [0: bb61, otherwise: bb58];"),
   (["_97 = BackendStatus::StateLimit;", "_99 = &_8;"], "_98 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _99) -> [return: bb59, unwind unreachable];"),
   (["_100 = copy _19;"], "_0 = analysis::stopped_result(move _97, move _98, move _100, copy _3) -> [return: bb60, unwind unreachable];"),
   ([], "drop(_83) -> [return: bb70, unwind unreachable];"),
   (["_102 = &_8;"], "_101 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _102) -> [return: bb62, unwind unreachable];"),
   (["_104 = &mut _8;", "_106 = move _83;", "_108 = (copy _23, copy _72);", "_107 = std::option::Option::<(usize, char)>::Some(move _108);", "_105 = analysis::SearchNode::<SubsetKey> { key: move _106, parent: move _107 };"], "_103 = Vec::<analysis::SearchNode<SubsetKey>>::push(move _104, move _105) -> [return: bb63, unwind unreachable];"),
   (["_110 = &mut _17;"], "_109 = VecDeque::<usize>::push_back(move _110, copy _101) -> [return: bb39, unwind unreachable];"),
   ([], "drop(_58) -> [return: bb10, unwind unreachable];"),
   (["_111 = BackendStatus::Exhausted;", "_113 = &_8;"], "_112 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _113) -> [return: bb66, unwind unreachable];"),
   (["_114 = copy _19;"], "_0 = analysis::stopped_result(move _111, move _112, move _114, copy _3) -> [return: bb67, unwind unreachable];"),
   ([], "drop(_17) -> [return: bb68, unwind unreachable];"),
   ([], "drop(_14) -> [return: bb69, unwind unreachable];"),
   ([], "drop(_8) -> [return: bb75, unwind unreachable];"),
   ([], "drop(_68) -> [return: bb71, unwind unreachable];"),
   ([], "drop(_58) -> [return: bb72, unwind unreachable];"),
   ([], "drop(_17) -> [return: bb73, unwind unreachable];"),
   ([], "drop(_14) -> [return: bb74, unwind unreachable];"),
   ([], "drop(_8) -> [return: bb75, unwind unreachable];"),
   ([], "return;"),
   (["_121 = copy _115 as *const () (PtrToPtr);", "_122 = copy _121 as usize (Transmute);", "_123 = Ne(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_124 = Eq(copy _122, const 0_usize);", "_125 = BitAnd(copy _124, copy _123);", "_126 = Not(copy _125);"], "assert(copy _126, \"null pointer dereference occurred\") -> [success: bb77, unwind unreachable];"),
   (["(((*_115).1: std::mem::ManuallyDrop<[analysis::SearchNode<analysis::SubsetKey>; 1]>).0: [analysis::SearchNode<analysis::SubsetKey>; 1]) = [move _10];"], "_8 = std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<SubsetKey>, 1>(copy _9) -> [return: bb6, unwind unreachable];")]⟩

def Kind.capture : Kind → Capture
  | .product => productCapture
  | .single => singleCapture

def Kind.lower (k : Kind) : Option (List Code) := compile k.capture.text

def Kind.check (k : Kind) (img : Array String) : Bool :=
  k.capture.check img && (k.lower.map List.length == some (if k = .product then 90 else 78))

def Kind.run (k : Kind) (img : Array String) (w : World) (fuel : Nat) (s : Store) : Option Store := do
  guard (k.check img)
  let code ← k.lower
  RegexRel.OneReader.run w code fuel 0 s

theorem Kind.lowerLength (k : Kind) {img : Array String} (ok : k.check img = true) :
    k.lower.map List.length = some (if k = .product then 90 else 78) := by
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2

theorem Kind.denied (k : Kind) {img : Array String} (bad : k.check img = false)
    (w : World) (fuel : Nat) (s : Store) : k.run img w fuel s = none := by
  simp [Kind.run,bad]

end RegexRel.OneReader.RelationSearchCapture
