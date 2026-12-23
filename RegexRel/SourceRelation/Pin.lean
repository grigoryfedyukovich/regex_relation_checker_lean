module

public import RegexRel.SourceMatch.Artifact

/-! The selected textual MIR must match the pinned function headers and
the raw terminators and statements in each decision-bearing block below.
The external capture additionally checks SHA-256 for the entire artifact
and reports full bodies, call landing sites and branch edges. -/

@[expose] public section
namespace RegexRel.SourceRelation.Pin

open SourceMatch.Artifact (rows readBody join)

structure Block where
  id : Nat
  body : String

structure Body where
  first : Nat
  header : String
  blocks : List Block

def Block.marker (b : Block) : String := "    bb" ++ toString b.id ++ ": {"

def Block.select (b : Block) (ls : List String) : Option String :=
  match (ls.dropWhile (· != b.marker)) with
  | [] => none
  | _ :: tail =>
    match tail.dropWhile (· != "    }") with
    | [] => none
    | _ :: _ => some (join (tail.takeWhile (· != "    }")) ++ "\n")

def Body.select (b : Body) (ls : List String) : Option String :=
  (readBody b.header (ls.drop (b.first - 1))).map Prod.fst

def Body.check (b : Body) (ls : List String) : Bool :=
  match b.select ls with
  | none => false
  | some selected => b.blocks.all (fun block => block.select (rows selected) == some block.body)

theorem checked_block {b : Body} {ls : List String} (checked : b.check ls = true)
    {block : Block} (present : block ∈ b.blocks) :
    ∃ body, b.select ls = some body ∧ block.select (rows body) = some block.body := by
  unfold Body.check at checked
  cases h : b.select ls with
  | none => simp [h] at checked
  | some body =>
    rw [h] at checked
    exact ⟨body, rfl, beq_iff_eq.mp (List.all_eq_true.mp checked _ present)⟩

def analysisBodies : List Body := [
  ⟨10687, "fn analyze_binary(_1: Query, _2: &str, _3: &str, _4: &Config) -> Result<report::Report, AnalyzeError> {", [
    ⟨1, r###"        return;
"###⟩,
    ⟨0, r###"        _6 = const analysis::analyze_binary::promoted[0];
        _5 = copy _6 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));
        _0 = analyze_binary_with_backend(copy _1, copy _2, copy _3, copy _4, move _5) -> [return: bb1, unwind unreachable];
"###⟩
  ]⟩,
  ⟨73830, "fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {", [
    ⟨0, r###"        _7 = discriminant(_1);
        switchInt(move _7) -> [1: bb2, 2: bb2, 3: bb2, otherwise: bb1];
"###⟩,
    ⟨10, r###"        _20 = parse(copy _2, copy _4) -> [return: bb11, unwind unreachable];
"###⟩,
    ⟨11, r###"        _21 = discriminant(_20);
        switchInt(move _21) -> [0: bb14, 1: bb13, otherwise: bb12];
"###⟩,
    ⟨13, r###"        _24 = &((_20 as Err).0: parser::FrontendError);
        _26 = &((*_24).0: parser::FrontendErrorKind);
        _27 = const analysis::analyze_binary_with_backend::promoted[0];
        _25 = <FrontendErrorKind as PartialEq>::eq(move _26, move _27) -> [return: bb15, unwind unreachable];
"###⟩,
    ⟨14, r###"        _22 = move ((_20 as Ok).0: ast::Expr);
        _19 = move _22;
        _35 = parse(copy _3, copy _4) -> [return: bb21, unwind unreachable];
"###⟩,
    ⟨15, r###"        switchInt(move _25) -> [0: bb17, otherwise: bb16];
"###⟩,
    ⟨17, r###"        _32 = move ((_20 as Err).0: parser::FrontendError);
        _33 = <FrontendError as Into<AnalyzeError>>::into(copy _32) -> [return: bb20, unwind unreachable];
"###⟩,
    ⟨21, r###"        _36 = discriminant(_35);
        switchInt(move _36) -> [0: bb23, 1: bb22, otherwise: bb12];
"###⟩,
    ⟨22, r###"        _39 = &((_35 as Err).0: parser::FrontendError);
        _41 = &((*_39).0: parser::FrontendErrorKind);
        _42 = const analysis::analyze_binary_with_backend::promoted[1];
        _40 = <FrontendErrorKind as PartialEq>::eq(move _41, move _42) -> [return: bb24, unwind unreachable];
"###⟩,
    ⟨24, r###"        switchInt(move _40) -> [0: bb26, otherwise: bb25];
"###⟩,
    ⟨26, r###"        _47 = move ((_35 as Err).0: parser::FrontendError);
        _48 = <FrontendError as Into<AnalyzeError>>::into(copy _47) -> [return: bb29, unwind unreachable];
"###⟩,
    ⟨39, r###"        _75 = &_19;
        _74 = Nfa::from_expr(copy _75) -> [return: bb40, unwind unreachable];
"###⟩,
    ⟨40, r###"        _77 = &_34;
        _76 = Nfa::from_expr(copy _77) -> [return: bb41, unwind unreachable];
"###⟩,
    ⟨45, r###"        _86 = move ((_87 as Some).0: config::Config);
        _90 = &_19;
        _91 = &_34;
        _92 = &_74;
        _93 = &_76;
        _94 = &_86;
        _89 = <dyn RelationBackend as RelationBackend>::analyze_binary_expr(copy _5, copy _1, copy _90, copy _91, copy _92, copy _93, copy _94) -> [return: bb47, unwind unreachable];
"###⟩,
    ⟨47, r###"        _96 = &_74;
        _97 = &_76;
        _95 = report_from_binary_outcome(copy _1, copy _96, copy _97, copy _89, copy _4, copy _49, copy _78, copy _5) -> [return: bb48, unwind unreachable];
"###⟩,
    ⟨48, r###"        _100 = &mut _95;
        _101 = &_74;
        _102 = &_76;
        _99 = validate_binary_witness(copy _100, copy _1, copy _101, copy _102) -> [return: bb49, unwind unreachable];
"###⟩,
    ⟨50, r###"        _103 = discriminant(_98);
        switchInt(move _103) -> [0: bb51, 1: bb52, otherwise: bb12];
"###⟩,
    ⟨30, r###"        _52 = &_19;
        _53 = copy ((*_4).1: usize);
        _51 = required_states(copy _52, move _53) -> [return: bb31, unwind unreachable];
"###⟩,
    ⟨31, r###"        _54 = discriminant(_51);
        switchInt(move _54) -> [0: bb33, 1: bb32, otherwise: bb12];
"###⟩,
    ⟨32, r###"        _56 = copy ((_51 as Err).0: nfa::NfaBuildError);
        _58 = const "left";
        _60 = std::option::Option::<usize>::None;
        _59 = (const 0_usize, move _60);
        _61 = (copy _49, const std::time::Duration::ZERO);
        _57 = build_refusal_report(copy _1, move _58, copy _56, move _59, copy _4, move _61, copy _5) -> [return: bb34, unwind unreachable];
"###⟩,
    ⟨33, r###"        _55 = copy ((_51 as Ok).0: usize);
        _63 = &_34;
        _64 = copy ((*_4).1: usize);
        _62 = required_states(copy _63, move _64) -> [return: bb35, unwind unreachable];
"###⟩,
    ⟨34, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _57);
        goto -> bb59;
"###⟩,
    ⟨35, r###"        _65 = discriminant(_62);
        switchInt(move _65) -> [0: bb37, 1: bb36, otherwise: bb12];
"###⟩,
    ⟨36, r###"        _67 = copy ((_62 as Err).0: nfa::NfaBuildError);
        _69 = const "right";
        _71 = std::option::Option::<usize>::None;
        _70 = (copy _55, move _71);
        _72 = (copy _49, const std::time::Duration::ZERO);
        _68 = build_refusal_report(copy _1, move _69, copy _67, move _70, copy _4, move _72, copy _5) -> [return: bb38, unwind unreachable];
"###⟩,
    ⟨37, r###"        _66 = copy ((_62 as Ok).0: usize);
        _73 = Instant::now() -> [return: bb39, unwind unreachable];
"###⟩,
    ⟨38, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _68);
        goto -> bb59;
"###⟩,
    ⟨41, r###"        _79 = &_73;
        _78 = Instant::elapsed(move _79) -> [return: bb42, unwind unreachable];
"###⟩,
    ⟨42, r###"        _87 = remaining_budget(copy _4, copy _78) -> [return: bb44, unwind unreachable];
"###⟩,
    ⟨43, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _80);
        goto -> bb57;
"###⟩,
    ⟨44, r###"        _88 = discriminant(_87);
        switchInt(move _88) -> [1: bb45, 0: bb46, otherwise: bb12];
"###⟩,
    ⟨46, r###"        _81 = const "right";
        _82 = NfaBuildError::Timeout;
        _84 = std::option::Option::<usize>::Some(copy _66);
        _83 = (copy _55, move _84);
        _85 = (copy _49, copy _78);
        _80 = build_refusal_report(copy _1, move _81, move _82, move _83, copy _4, move _85, copy _5) -> [return: bb43, unwind unreachable];
"###⟩
  ]⟩,
  ⟨11157, "fn analyze_empty(_1: &str, _2: &Config) -> Result<report::Report, AnalyzeError> {", [
    ⟨1, r###"        return;
"###⟩,
    ⟨0, r###"        _4 = const analysis::analyze_empty::promoted[0];
        _3 = copy _4 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));
        _0 = analyze_empty_with_backend(copy _1, copy _2, move _3) -> [return: bb1, unwind unreachable];
"###⟩
  ]⟩,
  ⟨74374, "fn analyze_empty_with_backend(_1: &str, _2: &Config, _3: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {", [
    ⟨1, r###"        _6 = parse(copy _1, copy _2) -> [return: bb2, unwind unreachable];
"###⟩,
    ⟨2, r###"        _7 = discriminant(_6);
        switchInt(move _7) -> [0: bb5, 1: bb4, otherwise: bb3];
"###⟩,
    ⟨4, r###"        _10 = &((_6 as Err).0: parser::FrontendError);
        _12 = &((*_10).0: parser::FrontendErrorKind);
        _13 = const analysis::analyze_empty_with_backend::promoted[0];
        _11 = <FrontendErrorKind as PartialEq>::eq(move _12, move _13) -> [return: bb6, unwind unreachable];
"###⟩,
    ⟨6, r###"        switchInt(move _11) -> [0: bb8, otherwise: bb7];
"###⟩,
    ⟨8, r###"        _19 = move ((_6 as Err).0: parser::FrontendError);
        _20 = <FrontendError as Into<AnalyzeError>>::into(copy _19) -> [return: bb11, unwind unreachable];
"###⟩,
    ⟨17, r###"        _37 = &_5;
        _36 = Nfa::from_expr(copy _37) -> [return: bb18, unwind unreachable];
"###⟩,
    ⟨22, r###"        _47 = move ((_48 as Some).0: config::Config);
        _51 = &_5;
        _52 = &_36;
        _53 = &_47;
        _50 = <dyn RelationBackend as RelationBackend>::analyze_empty_expr(copy _3, copy _51, copy _52, copy _53) -> [return: bb24, unwind unreachable];
"###⟩,
    ⟨24, r###"        _55 = &_36;
        _54 = report_from_empty_outcome(copy _55, copy _50, copy _2, copy _21, copy _38, copy _3) -> [return: bb25, unwind unreachable];
"###⟩,
    ⟨25, r###"        _58 = &mut _54;
        _59 = &_36;
        _57 = validate_empty_witness(copy _58, copy _59) -> [return: bb26, unwind unreachable];
"###⟩,
    ⟨27, r###"        _60 = discriminant(_56);
        switchInt(move _60) -> [0: bb28, 1: bb29, otherwise: bb3];
"###⟩,
    ⟨12, r###"        _24 = &_5;
        _25 = copy ((*_2).1: usize);
        _23 = required_states(copy _24, move _25) -> [return: bb13, unwind unreachable];
"###⟩,
    ⟨13, r###"        _26 = discriminant(_23);
        switchInt(move _26) -> [0: bb15, 1: bb14, otherwise: bb3];
"###⟩,
    ⟨14, r###"        _28 = copy ((_23 as Err).0: nfa::NfaBuildError);
        _30 = Query::Empty;
        _31 = const "regex";
        _33 = std::option::Option::<usize>::None;
        _32 = (const 0_usize, move _33);
        _34 = (copy _21, const std::time::Duration::ZERO);
        _29 = build_refusal_report(move _30, move _31, copy _28, move _32, copy _2, move _34, copy _3) -> [return: bb16, unwind unreachable];
"###⟩,
    ⟨15, r###"        _27 = copy ((_23 as Ok).0: usize);
        _35 = Instant::now() -> [return: bb17, unwind unreachable];
"###⟩,
    ⟨16, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _29);
        goto -> bb33;
"###⟩,
    ⟨18, r###"        _39 = &_35;
        _38 = Instant::elapsed(move _39) -> [return: bb19, unwind unreachable];
"###⟩,
    ⟨19, r###"        _48 = remaining_budget(copy _2, copy _38) -> [return: bb21, unwind unreachable];
"###⟩,
    ⟨20, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _40);
        goto -> bb32;
"###⟩,
    ⟨21, r###"        _49 = discriminant(_48);
        switchInt(move _49) -> [1: bb22, 0: bb23, otherwise: bb3];
"###⟩,
    ⟨23, r###"        _41 = Query::Empty;
        _42 = const "regex";
        _43 = NfaBuildError::Timeout;
        _45 = std::option::Option::<usize>::None;
        _44 = (copy _27, move _45);
        _46 = (copy _21, copy _38);
        _40 = build_refusal_report(move _41, move _42, move _43, move _44, copy _2, move _46, copy _3) -> [return: bb20, unwind unreachable];
"###⟩
  ]⟩,
  ⟨6557, "fn RelationBackend::analyze_binary_expr(_1: &Self, _2: Query, _3: &Expr, _4: &Expr, _5: &Nfa, _6: &Nfa, _7: &Config) -> BackendResult {", [
    ⟨0, r###"        _0 = <Self as RelationBackend>::analyze_binary(copy _1, copy _2, copy _5, copy _6, copy _7) -> [return: bb1, unwind unreachable];
"###⟩
  ]⟩,
  ⟨6576, "fn RelationBackend::analyze_empty_expr(_1: &Self, _2: &Expr, _3: &Nfa, _4: &Config) -> BackendResult {", [
    ⟨0, r###"        _0 = <Self as RelationBackend>::analyze_empty(copy _1, copy _3, copy _4) -> [return: bb1, unwind unreachable];
"###⟩
  ]⟩,
  ⟨7044, "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::analyze_binary(_1: &AutomataBackend, _2: Query, _3: &Nfa, _4: &Nfa, _5: &Config) -> BackendResult {", [
    ⟨0, r###"        _0 = analysis::search_product(copy _2, copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];
"###⟩
  ]⟩,
  ⟨7093, "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::analyze_empty(_1: &AutomataBackend, _2: &Nfa, _3: &Config) -> BackendResult {", [
    ⟨0, r###"        _0 = analysis::search_single(copy _2, copy _3) -> [return: bb1, unwind unreachable];
"###⟩
  ]⟩,
  ⟨8897, "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_binary_expr(_1: &OrientedBackend<'_>, _2: Query, _3: &Expr, _4: &Expr, _5: &Nfa, _6: &Nfa, _7: &Config) -> BackendResult {", [
    ⟨0, r###"        _8 = discriminant(((*_1).1: analysis::Orientation));
        switchInt(move _8) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];
"###⟩,
    ⟨1, r###"        unreachable;
"###⟩,
    ⟨4, r###"        _9 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);
        _0 = <dyn RelationBackend as RelationBackend>::analyze_binary_expr(copy _9, copy _2, copy _3, copy _4, copy _5, copy _6, copy _7) -> [return: bb5, unwind unreachable];
"###⟩
  ]⟩,
  ⟨73643, "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_empty_expr(_1: &OrientedBackend<'_>, _2: &Expr, _3: &Nfa, _4: &Config) -> BackendResult {", [
    ⟨0, r###"        _6 = &((*_1).1: analysis::Orientation);
        _7 = const <analysis::OrientedBackend<'_> as analysis::RelationBackend>::analyze_empty_expr::promoted[0];
        _5 = <Orientation as PartialEq>::eq(move _6, move _7) -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        switchInt(move _5) -> [0: bb3, otherwise: bb2];
"###⟩,
    ⟨3, r###"        _9 = discriminant(((*_1).1: analysis::Orientation));
        switchInt(move _9) -> [0: bb5, 1: bb6, 2: bb5, otherwise: bb4];
"###⟩,
    ⟨5, r###"        _18 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);
        _0 = <dyn RelationBackend as RelationBackend>::analyze_empty_expr(copy _18, copy _2, copy _3, copy _4) -> [return: bb15, unwind unreachable];
"###⟩,
    ⟨2, r###"        _8 = OrientedBackend::<'_>::clear_selection(copy _1) -> [return: bb3, unwind unreachable];
"###⟩,
    ⟨15, r###"        return;
"###⟩
  ]⟩,
  ⟨13240, "fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {", [
    ⟨8, r###"        _19 = &mut _17;
        _18 = HashSet::<analysis::ProductKey>::insert(move _19, copy _8) -> [return: bb9, unwind unreachable];
"###⟩,
    ⟨11, r###"        _24 = &mut _20;
        _23 = VecDeque::<usize>::pop_front(move _24) -> [return: bb12, unwind unreachable];
"###⟩,
    ⟨12, r###"        _25 = discriminant(_23);
        switchInt(move _25) -> [1: bb13, 0: bb77, otherwise: bb50];
"###⟩,
    ⟨14, r###"        _28 = &_29;
        _31 = &_6;
        _27 = <Duration as PartialOrd>::ge(move _28, move _31) -> [return: bb15, unwind unreachable];
"###⟩,
    ⟨15, r###"        switchInt(move _27) -> [0: bb18, otherwise: bb16];
"###⟩,
    ⟨20, r###"        _36 = Nfa::is_accepting(copy _2, copy _37) -> [return: bb21, unwind unreachable];
"###⟩,
    ⟨23, r###"        _41 = Nfa::is_accepting(copy _3, copy _42) -> [return: bb24, unwind unreachable];
"###⟩,
    ⟨24, r###"        _46 = analysis::classify_relation(copy _1, copy _36, copy _41) -> [return: bb25, unwind unreachable];
"###⟩,
    ⟨25, r###"        _47 = discriminant(_46);
        switchInt(move _47) -> [1: bb26, 0: bb36, otherwise: bb50];
"###⟩,
    ⟨30, r###"        _54 = analysis::reconstruct::<analysis::ProductKey>(copy _55, copy _26) -> [return: bb31, unwind unreachable];
"###⟩,
    ⟨42, r###"        _69 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::chain::<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>(move _70, move _75) -> [return: bb43, unwind unreachable];
"###⟩,
    ⟨45, r###"        _80 = representative_chars::<&CharSet>(copy _81) -> [return: bb46, unwind unreachable];
"###⟩,
    ⟨49, r###"        _87 = discriminant(_85);
        switchInt(move _87) -> [0: bb52, 1: bb51, otherwise: bb50];
"###⟩,
    ⟨52, r###"        drop(_84) -> [return: bb76, unwind unreachable];
"###⟩,
    ⟨53, r###"        _90 = &_91;
        _93 = &_6;
        _89 = <Duration as PartialOrd>::ge(move _90, move _93) -> [return: bb54, unwind unreachable];
"###⟩,
    ⟨54, r###"        switchInt(move _89) -> [0: bb57, otherwise: bb55];
"###⟩,
    ⟨57, r###"        _98 = AddWithOverflow(copy _22, const 1_usize);
        assert(!move (_98.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _22, const 1_usize) -> [success: bb58, unwind unreachable];
"###⟩,
    ⟨58, r###"        _22 = move (_98.0: usize);
        _104 = &_11;
        _103 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _104, copy _26) -> [return: bb59, unwind unreachable];
"###⟩,
    ⟨60, r###"        _100 = Nfa::step(copy _2, copy _101, copy _88) -> [return: bb61, unwind unreachable];
"###⟩,
    ⟨63, r###"        _105 = Nfa::step(copy _3, copy _106, copy _88) -> [return: bb64, unwind unreachable];
"###⟩,
    ⟨65, r###"        _110 = HashSet::<analysis::ProductKey>::insert(move _111, move _112) -> [return: bb66, unwind unreachable];
"###⟩,
    ⟨66, r###"        switchInt(move _110) -> [0: bb68, otherwise: bb67];
"###⟩,
    ⟨67, r###"        _116 = &_11;
        _115 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _116) -> [return: bb69, unwind unreachable];
"###⟩,
    ⟨68, r###"        drop(_99) -> [return: bb48, unwind unreachable];
"###⟩,
    ⟨69, r###"        _117 = copy ((*_4).1: usize);
        _114 = Ge(move _115, move _117);
        switchInt(move _114) -> [0: bb73, otherwise: bb70];
"###⟩,
    ⟨70, r###"        _118 = BackendStatus::StateLimit;
        _120 = &_11;
        _119 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _120) -> [return: bb71, unwind unreachable];
"###⟩,
    ⟨71, r###"        _121 = copy _22;
        _0 = analysis::stopped_result(move _118, move _119, move _121, copy _5) -> [return: bb72, unwind unreachable];
"###⟩,
    ⟨73, r###"        _123 = &_11;
        _122 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _123) -> [return: bb74, unwind unreachable];
"###⟩,
    ⟨74, r###"        _125 = &mut _11;
        _127 = move _99;
        _129 = (copy _26, copy _88);
        _128 = std::option::Option::<(usize, char)>::Some(move _129);
        _126 = analysis::SearchNode::<analysis::ProductKey> { key: move _127, parent: move _128 };
        _124 = Vec::<analysis::SearchNode<analysis::ProductKey>>::push(move _125, move _126) -> [return: bb75, unwind unreachable];
"###⟩,
    ⟨75, r###"        _131 = &mut _20;
        _130 = VecDeque::<usize>::push_back(move _131, copy _122) -> [return: bb48, unwind unreachable];
"###⟩,
    ⟨77, r###"        _132 = BackendStatus::Exhausted;
        _134 = &_11;
        _133 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _134) -> [return: bb78, unwind unreachable];
"###⟩,
    ⟨78, r###"        _135 = copy _22;
        _0 = analysis::stopped_result(move _132, move _133, move _135, copy _5) -> [return: bb79, unwind unreachable];
"###⟩
  ]⟩,
  ⟨13901, "fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {", [
    ⟨7, r###"        _16 = &mut _14;
        _15 = HashSet::<SubsetKey>::insert(move _16, copy _6) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨10, r###"        _21 = &mut _17;
        _20 = VecDeque::<usize>::pop_front(move _21) -> [return: bb11, unwind unreachable];
"###⟩,
    ⟨11, r###"        _22 = discriminant(_20);
        switchInt(move _22) -> [1: bb12, 0: bb65, otherwise: bb41];
"###⟩,
    ⟨13, r###"        _25 = &_26;
        _28 = &_4;
        _24 = <Duration as PartialOrd>::ge(move _25, move _28) -> [return: bb14, unwind unreachable];
"###⟩,
    ⟨14, r###"        switchInt(move _24) -> [0: bb17, otherwise: bb15];
"###⟩,
    ⟨19, r###"        _33 = Nfa::is_accepting(copy _1, copy _34) -> [return: bb20, unwind unreachable];
"###⟩,
    ⟨20, r###"        switchInt(move _33) -> [0: bb31, otherwise: bb21];
"###⟩,
    ⟨25, r###"        _43 = analysis::reconstruct::<SubsetKey>(copy _44, copy _23) -> [return: bb26, unwind unreachable];
"###⟩,
    ⟨36, r###"        _64 = representative_chars::<&CharSet>(copy _65) -> [return: bb37, unwind unreachable];
"###⟩,
    ⟨40, r###"        _71 = discriminant(_69);
        switchInt(move _71) -> [0: bb43, 1: bb42, otherwise: bb41];
"###⟩,
    ⟨43, r###"        drop(_68) -> [return: bb64, unwind unreachable];
"###⟩,
    ⟨44, r###"        _74 = &_75;
        _77 = &_4;
        _73 = <Duration as PartialOrd>::ge(move _74, move _77) -> [return: bb45, unwind unreachable];
"###⟩,
    ⟨45, r###"        switchInt(move _73) -> [0: bb48, otherwise: bb46];
"###⟩,
    ⟨48, r###"        _82 = AddWithOverflow(copy _19, const 1_usize);
        assert(!move (_82.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _19, const 1_usize) -> [success: bb49, unwind unreachable];
"###⟩,
    ⟨49, r###"        _19 = move (_82.0: usize);
        _88 = &_8;
        _87 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _88, copy _23) -> [return: bb50, unwind unreachable];
"###⟩,
    ⟨51, r###"        _84 = Nfa::step(copy _1, copy _85, copy _72) -> [return: bb52, unwind unreachable];
"###⟩,
    ⟨53, r###"        _89 = HashSet::<SubsetKey>::insert(move _90, move _91) -> [return: bb54, unwind unreachable];
"###⟩,
    ⟨54, r###"        switchInt(move _89) -> [0: bb56, otherwise: bb55];
"###⟩,
    ⟨55, r###"        _95 = &_8;
        _94 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _95) -> [return: bb57, unwind unreachable];
"###⟩,
    ⟨56, r###"        drop(_83) -> [return: bb39, unwind unreachable];
"###⟩,
    ⟨57, r###"        _96 = copy ((*_2).1: usize);
        _93 = Ge(move _94, move _96);
        switchInt(move _93) -> [0: bb61, otherwise: bb58];
"###⟩,
    ⟨58, r###"        _97 = BackendStatus::StateLimit;
        _99 = &_8;
        _98 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _99) -> [return: bb59, unwind unreachable];
"###⟩,
    ⟨59, r###"        _100 = copy _19;
        _0 = analysis::stopped_result(move _97, move _98, move _100, copy _3) -> [return: bb60, unwind unreachable];
"###⟩,
    ⟨61, r###"        _102 = &_8;
        _101 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _102) -> [return: bb62, unwind unreachable];
"###⟩,
    ⟨62, r###"        _104 = &mut _8;
        _106 = move _83;
        _108 = (copy _23, copy _72);
        _107 = std::option::Option::<(usize, char)>::Some(move _108);
        _105 = analysis::SearchNode::<SubsetKey> { key: move _106, parent: move _107 };
        _103 = Vec::<analysis::SearchNode<SubsetKey>>::push(move _104, move _105) -> [return: bb63, unwind unreachable];
"###⟩,
    ⟨63, r###"        _110 = &mut _17;
        _109 = VecDeque::<usize>::push_back(move _110, copy _101) -> [return: bb39, unwind unreachable];
"###⟩,
    ⟨65, r###"        _111 = BackendStatus::Exhausted;
        _113 = &_8;
        _112 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _113) -> [return: bb66, unwind unreachable];
"###⟩,
    ⟨66, r###"        _114 = copy _19;
        _0 = analysis::stopped_result(move _111, move _112, move _114, copy _3) -> [return: bb67, unwind unreachable];
"###⟩
  ]⟩,
  ⟨14477, "fn analysis::stopped_result(_1: BackendStatus, _2: usize, _3: usize, _4: Instant) -> BackendResult {", [
    ⟨0, r###"        _5 = std::option::Option::<std::string::String>::None;
        _6 = std::option::Option::<std::string::String>::None;
        _10 = &_4;
        _9 = Instant::elapsed(move _10) -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        _8 = &_9;
        _7 = Duration::as_millis(move _8) -> [return: bb2, unwind unreachable];
"###⟩
  ]⟩,
  ⟨14508, "fn analysis::classify_relation(_1: Query, _2: bool, _3: bool) -> std::option::Option<&str> {", [
    ⟨0, r###"        _4 = discriminant(_1);
        switchInt(move _4) -> [1: bb5, 2: bb4, 3: bb3, otherwise: bb1];
"###⟩,
    ⟨1, r###"        _0 = std::option::Option::<&str>::None;
        goto -> bb14;
"###⟩,
    ⟨2, r###"        switchInt(copy _2) -> [0: bb12, otherwise: bb1];
"###⟩,
    ⟨3, r###"        switchInt(copy _2) -> [0: bb2, otherwise: bb10];
"###⟩,
    ⟨4, r###"        switchInt(copy _2) -> [0: bb1, otherwise: bb8];
"###⟩,
    ⟨5, r###"        switchInt(copy _2) -> [0: bb1, otherwise: bb6];
"###⟩,
    ⟨6, r###"        switchInt(copy _3) -> [0: bb1, otherwise: bb7];
"###⟩,
    ⟨7, r###"        _5 = const report::relation::IN_BOTH;
        _0 = std::option::Option::<&str>::Some(move _5);
        goto -> bb14;
"###⟩,
    ⟨8, r###"        switchInt(copy _3) -> [0: bb9, otherwise: bb1];
"###⟩,
    ⟨9, r###"        _6 = const report::relation::LEFT_ONLY;
        _0 = std::option::Option::<&str>::Some(move _6);
        goto -> bb14;
"###⟩,
    ⟨10, r###"        switchInt(copy _3) -> [0: bb11, otherwise: bb2];
"###⟩,
    ⟨11, r###"        _7 = const report::relation::LEFT_ONLY;
        _0 = std::option::Option::<&str>::Some(move _7);
        goto -> bb14;
"###⟩
  ]⟩,
  ⟨14590, "fn analysis::reconstruct(_1: &[analysis::SearchNode<K>], _2: usize) -> std::string::String {", [
    ⟨0, r###"        _3 = Vec::<char>::new() -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        _4 = copy _2;
        _5 = PtrMetadata(copy _1);
        _6 = Lt(copy _4, copy _5);
        assert(move _6, "index out of bounds: the length is {} but the index is {}", move _5, copy _4) -> [success: bb2, unwind unreachable];
"###⟩,
    ⟨2, r###"        _7 = discriminant(((*_1)[_4].1: std::option::Option<(usize, char)>));
        switchInt(move _7) -> [1: bb3, 0: bb5, otherwise: bb10];
"###⟩,
    ⟨3, r###"        _8 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).0: usize);
        _9 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).1: char);
        _11 = &mut _3;
        _10 = Vec::<char>::push(move _11, copy _9) -> [return: bb4, unwind unreachable];
"###⟩,
    ⟨4, r###"        _2 = copy _8;
        goto -> bb1;
"###⟩,
    ⟨5, r###"        _14 = &mut _3;
        _13 = <Vec<char> as DerefMut>::deref_mut(move _14) -> [return: bb6, unwind unreachable];
"###⟩,
    ⟨6, r###"        _12 = core::slice::<impl [char]>::reverse(copy _13) -> [return: bb7, unwind unreachable];
"###⟩,
    ⟨7, r###"        _16 = move _3;
        _15 = <Vec<char> as IntoIterator>::into_iter(move _16) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨8, r###"        _0 = <std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>(move _15) -> [return: bb9, unwind unreachable];
"###⟩
  ]⟩,
  ⟨16474, "fn validate_binary_witness(_1: &mut report::Report, _2: Query, _3: &Nfa, _4: &Nfa) -> Result<(), AnalyzeError> {", [
    ⟨1, r###"        _8 = discriminant(_6);
        switchInt(move _8) -> [1: bb2, 0: bb3, otherwise: bb24];
"###⟩,
    ⟨3, r###"        _0 = Result::<(), AnalyzeError>::Ok(const ());
        goto -> bb23;
"###⟩,
    ⟨5, r###"        _10 = Nfa::matches(copy _3, copy _11) -> [return: bb6, unwind unreachable];
"###⟩,
    ⟨7, r###"        _13 = Nfa::matches(copy _4, copy _14) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨8, r###"        _16 = analysis::classify_relation(copy _2, copy _10, copy _13) -> [return: bb9, unwind unreachable];
"###⟩,
    ⟨9, r###"        _32 = discriminant(_16);
        switchInt(move _32) -> [1: bb17, 0: bb10, otherwise: bb24];
"###⟩,
    ⟨16, r###"        _17 = AnalyzeError::Internal(move _18);
        _0 = Result::<(), AnalyzeError>::Err(move _17);
        goto -> bb23;
"###⟩,
    ⟨17, r###"        _31 = copy ((_16 as Some).0: &str);
        _33 = <str as ToOwned>::to_owned(copy _31) -> [return: bb18, unwind unreachable];
"###⟩,
    ⟨18, r###"        drop(((*_5).1: std::string::String)) -> [return: bb19, unwind unreachable];
"###⟩
  ]⟩,
  ⟨16676, "fn validate_empty_witness(_1: &mut report::Report, _2: &Nfa) -> Result<(), AnalyzeError> {", [
    ⟨1, r###"        _6 = discriminant(_4);
        switchInt(move _6) -> [1: bb2, 0: bb3, otherwise: bb19];
"###⟩,
    ⟨3, r###"        _0 = Result::<(), AnalyzeError>::Ok(const ());
        goto -> bb18;
"###⟩,
    ⟨5, r###"        _8 = Nfa::matches(copy _2, copy _9) -> [return: bb6, unwind unreachable];
"###⟩,
    ⟨6, r###"        switchInt(move _8) -> [0: bb8, otherwise: bb7];
"###⟩,
    ⟨7, r###"        _22 = const report::relation::IN_LANGUAGE;
        _21 = <str as ToOwned>::to_owned(move _22) -> [return: bb13, unwind unreachable];
"###⟩,
    ⟨12, r###"        _11 = AnalyzeError::Internal(move _12);
        _0 = Result::<(), AnalyzeError>::Err(move _11);
        goto -> bb18;
"###⟩,
    ⟨13, r###"        drop(((*_3).1: std::string::String)) -> [return: bb14, unwind unreachable];
"###⟩,
    ⟨16, r###"        ((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _23;
        _28 = &mut (((*_1).7: report::Statistics).7: report::Timings);
        _27 = Timings::refresh_total(move _28) -> [return: bb17, unwind unreachable];
"###⟩
  ]⟩,
  ⟨31687, "fn representative_chars(_1: &[T]) -> Vec<char> {", [
    ⟨0, r###"        _5 = alphabet_boundaries::<T>(copy _1) -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        _4 = <Vec<u32> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];
"###⟩,
    ⟨2, r###"        _3 = <std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>(move _4, char::methods::<impl char>::from_u32) -> [return: bb3, unwind unreachable];
"###⟩,
    ⟨3, r###"        _6 = {closure@src/charset.rs:316:17: 316:21} { sets: copy _1 };
        _2 = <FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>(move _3, move _6) -> [return: bb4, unwind unreachable];
"###⟩
  ]⟩
]

def check (text : String) : Bool :=
  let ls := rows text
  analysisBodies.all (fun body => body.check ls)

theorem admitted_block {text : String} (checked : check text = true)
    {b : Body} (body : b ∈ analysisBodies) {block : Block} (present : block ∈ b.blocks) :
    ∃ captured, b.select (rows text) = some captured ∧ block.select (rows captured) = some block.body :=
  checked_block (List.all_eq_true.mp checked _ body) present

end RegexRel.SourceRelation.Pin
