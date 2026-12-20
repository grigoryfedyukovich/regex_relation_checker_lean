module

public import RegexRel.SourceMatch.ProcessPin

/-!
# Process call sites

First-party call resolutions, indexed by artifact, first line and basic block.
The frontend supplies vtable and library callback interpretations. The checker
validates the complete selected terminator and each proposed callee against
the two catalogs. It does not infer Rust trait resolution from printed names.
-/

@[expose] public section
namespace RegexRel.SourceMatch.ProcessPin.Calls

open PublicPin (Body Block Bound Image)

inductive Ref where
  | pin (line : Nat)
  | cli (line : Nat)
  deriving DecidableEq

def Ref.line : Ref → Nat
  | .pin n | .cli n => n

def Ref.catalog : Ref → List Body
  | .pin _ => allPin
  | .cli _ => allCli

def Ref.image (f : Files) : Ref → ByteArray
  | .pin _ => f.builtin.publicFiles.nfa.mir
  | .cli _ => f.builtin.publicFiles.cli

theorem Ref.bound {f : Files} {p} (ok : load f = some p) (r : Ref) :
    Image (r.image f) r.catalog := by
  cases r
  · exact library_bound ok
  · exact cli_bound ok

inductive Mode where
  | project
  | dispatch
  | callback

def Mode.accepts : Mode → Nat → Bool
  | .project, n => n == 1
  | .dispatch, n => n > 0
  | .callback, n => n > 0

structure Site where
  source : Ref
  pc : Nat
  term : String
  mode : Mode
  callees : List Ref

def Site.matchesBody (s : Site) (b : Body) : Bool :=
  b.first == s.source.line && (b.blocks[s.pc]?).map Block.terminator == some s.term

def Site.check (s : Site) : Bool :=
  s.mode.accepts s.callees.length &&
  s.source.catalog.any s.matchesBody &&
  s.callees.all (fun r => r.catalog.any (fun b => b.first == r.line))

theorem Site.check_iff {s : Site} :
    s.check = true ↔ s.mode.accepts s.callees.length = true ∧
    (∃ b ∈ s.source.catalog, b.first = s.source.line ∧
       (b.blocks[s.pc]?).map Block.terminator = some s.term) ∧
    ∀ r ∈ s.callees, ∃ b ∈ r.catalog, b.first = r.line := by
  simp only [check, matchesBody, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, and_assoc]

theorem Site.nonempty {s : Site} (ok : s.check = true) : s.callees ≠ [] := by
  intro empty
  have n := (check_iff.mp ok).1
  rw [empty] at n
  cases h : s.mode <;> simp [h, Mode.accepts] at n

theorem Site.caller {f : Files} {p} (ok : load f = some p)
    {s : Site} (checked : s.check = true) :
    ∃ (text : String) (b : Body) (op : Block), s.source.image f = text.toUTF8 ∧
      Bound b (Artifact.rows text) ∧ b.first = s.source.line ∧
      b.blocks[s.pc]? = some op ∧ op.terminator = s.term := by
  obtain ⟨b, mem, addr, term⟩ := (check_iff.mp checked).2.1
  obtain ⟨text, bytes, bound⟩ := s.source.bound ok
  cases h : b.blocks[s.pc]? with
  | none => simp [h] at term
  | some op =>
    exact ⟨text, b, op, bytes, bound b mem, addr, h, by simpa only [h, Option.map_some,
      Option.some.injEq] using term⟩

theorem Site.callee {f : Files} {p} (ok : load f = some p)
    {s : Site} (checked : s.check = true) {r} (mem : r ∈ s.callees) :
    ∃ (text : String) (b : Body), r.image f = text.toUTF8 ∧
      Bound b (Artifact.rows text) ∧ b.first = r.line := by
  obtain ⟨b, inside, addr⟩ := (check_iff.mp checked).2.2 r mem
  obtain ⟨text, bytes, bound⟩ := r.bound ok
  exact ⟨text, b, bytes, bound b inside, addr⟩

theorem Site.reject_missing {s : Site} {r} (mem : r ∈ s.callees)
    (absent : ∀ b ∈ r.catalog, b.first ≠ r.line) : s.check = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨b, inside, addr⟩ := (check_iff.mp ok).2.2 r mem
  exact absent b inside addr

set_option maxRecDepth 4096

def chunk0 : List Site := [
  ⟨.pin 6592, 0, r###"_0 = nfa_match_input(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"###, .project, [.pin 6609]⟩,
  ⟨.pin 6609, 2, r###"_7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];"###, .project, [.pin 51490]⟩,
  ⟨.pin 6609, 22, r###"_37 = Nfa::step(copy _1, copy _38, copy _20) -> [return: bb23, unwind unreachable];"###, .project, [.pin 51507]⟩,
  ⟨.pin 6609, 37, r###"_66 = Nfa::is_accepting(copy _1, copy _67) -> [return: bb38, unwind unreachable];"###, .project, [.pin 51675]⟩,
  ⟨.pin 7080, 0, r###"_0 = <AutomataBackend as RelationBackend>::witness_order(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 6509]⟩,
  ⟨.pin 8599, 0, r###"_0 = <dyn RelationBackend as RelationBackend>::name(copy _2) -> [return: bb1, unwind unreachable];"###, .dispatch, [.pin 7015, .pin 7145, .pin 50501, .pin 38633, .pin 26962, .pin 5218, .pin 23204, .pin 46685, .pin 58602]⟩,
  ⟨.pin 8614, 0, r###"_0 = <dyn RelationBackend as RelationBackend>::version(copy _2) -> [return: bb1, unwind unreachable];"###, .dispatch, [.pin 7030, .pin 7159, .pin 50515, .pin 38648, .pin 26976, .pin 5232, .pin 23218, .pin 46699, .pin 58616]⟩,
  ⟨.pin 8629, 4, r###"_0 = <dyn RelationBackend as RelationBackend>::orientation(copy _3) -> [return: bb5, unwind unreachable];"###, .dispatch, [.pin 6485, .pin 7173]⟩,
  ⟨.pin 8672, 2, r###"_0 = <std::option::Option<OrientationSelection> as Clone>::clone(copy _2) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 67787]⟩,
  ⟨.pin 8703, 2, r###"_5 = <dyn RelationBackend as RelationBackend>::witness_order(copy _8) -> [return: bb5, unwind unreachable];"###, .dispatch, [.pin 6509]⟩,
  ⟨.pin 8703, 3, r###"_0 = <dyn RelationBackend as RelationBackend>::reversed_witness_order(copy _9) -> [return: bb10, unwind unreachable];"###, .dispatch, [.pin 7080, .pin 6526]⟩,
  ⟨.pin 8703, 4, r###"_0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _10) -> [return: bb10, unwind unreachable];"###, .dispatch, [.pin 6509]⟩,
  ⟨.pin 8703, 5, r###"_7 = <dyn RelationBackend as RelationBackend>::reversed_witness_order(copy _11) -> [return: bb6, unwind unreachable];"###, .dispatch, [.pin 7080, .pin 6526]⟩,
  ⟨.pin 8703, 8, r###"_0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _12) -> [return: bb10, unwind unreachable];"###, .dispatch, [.pin 6509]⟩,
  ⟨.pin 9032, 0, r###"_6 = <Orientation as PartialEq>::eq(move _7, move _8) -> [return: bb1, unwind unreachable];"###, .project, [.pin 5613]⟩,
  ⟨.pin 9032, 2, r###"_9 = OrientedBackend::<'_>::clear_selection(copy _1) -> [return: bb3, unwind unreachable];"###, .project, [.pin 7285]⟩,
  ⟨.pin 9032, 5, r###"_0 = <dyn RelationBackend as RelationBackend>::match_input(copy _19, copy _2, copy _3, copy _4, copy _5) -> [return: bb15, unwind unreachable];"###, .dispatch, [.pin 6592, .pin 38750, .pin 27078]⟩,
  ⟨.pin 9032, 6, r###"_11 = Expr::reversed(copy _2) -> [return: bb7, unwind unreachable];"###, .project, [.pin 28116]⟩,
  ⟨.pin 9032, 7, r###"_12 = Nfa::reversed(copy _3) -> [return: bb8, unwind unreachable];"###, .project, [.pin 51289]⟩,
  ⟨.pin 9032, 8, r###"_13 = reverse_string(copy _4) -> [return: bb9, unwind unreachable];"###, .project, [.pin 7452]⟩,
  ⟨.pin 9032, 10, r###"_14 = <dyn RelationBackend as RelationBackend>::match_input(copy _20, copy _15, copy _16, copy _17, copy _5) -> [return: bb11, unwind unreachable];"###, .dispatch, [.pin 6592, .pin 38750, .pin 27078]⟩,
  ⟨.pin 9032, 11, r###"_0 = map_reversed_result(move _14) -> [return: bb12, unwind unreachable];"###, .project, [.pin 7475]⟩,
  ⟨.pin 14671, 6, r###"_7 = Nfa::matches(copy _2, copy _3) -> [return: bb7, unwind unreachable];"###, .project, [.pin 51832]⟩,
  ⟨.pin 14671, 7, r###"_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];"###, .project, [.pin 64098]⟩,
  ⟨.pin 14671, 23, r###"_36 = Timings::refresh_total(move _37) -> [return: bb24, unwind unreachable];"###, .project, [.pin 65743]⟩,
  ⟨.pin 14890, 0, r###"_0 = analyze_match_with_backend(copy _1, copy _2, copy _3, move _4) -> [return: bb1, unwind unreachable];"###, .project, [.pin 14920]⟩,
  ⟨.pin 14920, 1, r###"_7 = parse(copy _1, copy _3) -> [return: bb2, unwind unreachable];"###, .project, [.pin 53713]⟩,
  ⟨.pin 14920, 4, r###"_12 = <FrontendErrorKind as PartialEq>::eq(move _13, move _14) -> [return: bb6, unwind unreachable];"###, .project, [.pin 52975]⟩,
  ⟨.pin 14920, 8, r###"_21 = <FrontendError as Into<AnalyzeError>>::into(copy _20) -> [return: bb11, unwind unreachable];"###, .project, [.pin 5910]⟩,
  ⟨.pin 14920, 9, r###"_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb10, unwind unreachable];"###, .project, [.pin 16017]⟩,
  ⟨.pin 14920, 13, r###"_25 = Nfa::from_expr(copy _26) -> [return: bb14, unwind unreachable];"###, .project, [.pin 51253]⟩,
  ⟨.pin 14920, 15, r###"_29 = <dyn RelationBackend as RelationBackend>::match_input(copy _4, copy _30, copy _31, copy _2, copy _3) -> [return: bb16, unwind unreachable];"###, .dispatch, [.pin 6592, .pin 38750, .pin 27078, .pin 9032]⟩,
  ⟨.pin 14920, 16, r###"_32 = report_from_match_outcome(copy _33, copy _2, copy _29, copy _3, copy _22, copy _27, copy _4) -> [return: bb17, unwind unreachable];"###, .project, [.pin 15156]⟩,
  ⟨.pin 14920, 17, r###"_35 = validate_match_witness(copy _36, copy _37, copy _2) -> [return: bb18, unwind unreachable];"###, .project, [.pin 14671]⟩,
  ⟨.pin 15156, 7, r###"_15 = std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>(move _16, const ZeroSized: {closure@src/analysis.rs:1852:22: 1852:25}) -> [return: bb8, unwind unreachable];"###, .callback, [.pin 15365]⟩,
  ⟨.pin 15156, 10, r###"_26 = base_report(move _27, copy _8, copy _9, copy _10, copy _11, move _28, move _30, copy _3, copy _4, copy _5, copy _6, copy _7) -> [return: bb11, unwind unreachable];"###, .project, [.pin 15872]⟩,
  ⟨.pin 15156, 11, r###"_31 = <Verdict as PartialEq>::eq(move _32, move _33) -> [return: bb12, unwind unreachable];"###, .project, [.pin 64098]⟩,
  ⟨.pin 15365, 0, r###"_0 = Witness::new::<&str>(copy _2, const report::relation::IN_LANGUAGE) -> [return: bb1, unwind unreachable];"###, .project, [.pin 64521]⟩,
  ⟨.pin 15872, 2, r###"_20 = <Timings as Default>::default() -> [return: bb3, unwind unreachable];"###, .project, [.pin 65289]⟩,
  ⟨.pin 15872, 3, r###"_21 = Timings::refresh_total(move _22) -> [return: bb4, unwind unreachable];"###, .project, [.pin 65743]⟩,
  ⟨.pin 15872, 4, r###"_25 = <dyn RelationBackend as RelationBackend>::name(copy _12) -> [return: bb5, unwind unreachable];"###, .dispatch, [.pin 7015, .pin 7145, .pin 50501, .pin 38633, .pin 26962, .pin 5218, .pin 23204, .pin 46685, .pin 58602, .pin 8599]⟩,
  ⟨.pin 15872, 6, r###"_27 = <dyn RelationBackend as RelationBackend>::version(copy _12) -> [return: bb7, unwind unreachable];"###, .dispatch, [.pin 7030, .pin 7159, .pin 50515, .pin 38648, .pin 26976, .pin 5232, .pin 23218, .pin 46699, .pin 58616, .pin 8614]⟩,
  ⟨.pin 15872, 8, r###"_29 = <dyn RelationBackend as RelationBackend>::orientation(copy _12) -> [return: bb9, unwind unreachable];"###, .dispatch, [.pin 6485, .pin 7173, .pin 8629]⟩,
  ⟨.pin 15872, 10, r###"_30 = <dyn RelationBackend as RelationBackend>::orientation_selection(copy _12) -> [return: bb11, unwind unreachable];"###, .dispatch, [.pin 6499, .pin 8672]⟩,
  ⟨.pin 15872, 13, r###"_36 = assumptions(copy _9) -> [return: bb14, unwind unreachable];"###, .project, [.pin 16153]⟩,
  ⟨.pin 15872, 14, r###"_44 = semantics(copy _9, copy _12) -> [return: bb15, unwind unreachable];"###, .project, [.pin 16448]⟩,
  ⟨.pin 16017, 0, r###"_9 = <dyn RelationBackend as RelationBackend>::name(copy _6) -> [return: bb1, unwind unreachable];"###, .dispatch, [.pin 7015, .pin 7145, .pin 50501, .pin 38633, .pin 26962, .pin 5218, .pin 23204, .pin 46685, .pin 58602, .pin 8599]⟩,
  ⟨.pin 16017, 2, r###"_11 = <dyn RelationBackend as RelationBackend>::version(copy _6) -> [return: bb3, unwind unreachable];"###, .dispatch, [.pin 7030, .pin 7159, .pin 50515, .pin 38648, .pin 26976, .pin 5232, .pin 23218, .pin 46699, .pin 58616, .pin 8614]⟩]

def chunk1 : List Site := [
  ⟨.pin 16017, 4, r###"_13 = <dyn RelationBackend as RelationBackend>::orientation(copy _6) -> [return: bb5, unwind unreachable];"###, .dispatch, [.pin 6485, .pin 7173, .pin 8629]⟩,
  ⟨.pin 16017, 9, r###"_25 = assumptions(copy _4) -> [return: bb10, unwind unreachable];"###, .project, [.pin 16153]⟩,
  ⟨.pin 16017, 11, r###"_35 = <Timings as Default>::default() -> [return: bb12, unwind unreachable];"###, .project, [.pin 65289]⟩,
  ⟨.pin 16017, 12, r###"_36 = Timings::refresh_total(move _37) -> [return: bb13, unwind unreachable];"###, .project, [.pin 65743]⟩,
  ⟨.pin 16017, 13, r###"_38 = semantics(copy _4, copy _6) -> [return: bb14, unwind unreachable];"###, .project, [.pin 16448]⟩,
  ⟨.pin 16153, 2, r###"_14 = core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>(copy _53) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 32523]⟩,
  ⟨.pin 16448, 0, r###"_3 = <dyn RelationBackend as RelationBackend>::witness_order(copy _2) -> [return: bb1, unwind unreachable];"###, .dispatch, [.pin 6509, .pin 8703]⟩,
  ⟨.pin 29194, 0, r###"_2 = <Vec<Interval> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 28851]⟩,
  ⟨.pin 29421, 1, r###"_5 = Interval::new(copy _2, copy _2) -> [return: bb2, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29484, 1, r###"_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29484, 3, r###"_0 = CharSet::from_u32_intervals(move _3) -> [return: bb4, unwind unreachable];"###, .project, [.pin 29550]⟩,
  ⟨.pin 29550, 1, r###"_2 = std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>(copy _3, const ZeroSized: {closure@src/charset.rs:54:31: 54:41}) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 29690]⟩,
  ⟨.pin 29704, 0, r###"_0 = CharSet::from_interval(const '0', const '9') -> [return: bb1, unwind unreachable];"###, .project, [.pin 29484]⟩,
  ⟨.pin 29716, 1, r###"_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29716, 2, r###"_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29716, 3, r###"_9 = Interval::new(move _10, move _11) -> [return: bb4, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29716, 4, r###"_12 = Interval::new(move _13, move _14) -> [return: bb5, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29716, 6, r###"_0 = CharSet::from_u32_intervals(move _1) -> [return: bb7, unwind unreachable];"###, .project, [.pin 29550]⟩,
  ⟨.pin 29807, 1, r###"_3 = Interval::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29807, 2, r###"_6 = Interval::new(move _7, move _8) -> [return: bb3, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 29807, 4, r###"_0 = CharSet::from_u32_intervals(move _1) -> [return: bb5, unwind unreachable];"###, .project, [.pin 29550]⟩,
  ⟨.pin 29880, 0, r###"_5 = Alphabet::scalar_intervals(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 33110]⟩,
  ⟨.pin 29880, 1, r###"_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 28851]⟩,
  ⟨.pin 29880, 2, r###"_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"###, .project, [.pin 29550]⟩,
  ⟨.pin 29880, 4, r###"_9 = CharSet::singleton(const '\n') -> [return: bb5, unwind unreachable];"###, .project, [.pin 29421]⟩,
  ⟨.pin 29880, 5, r###"_6 = CharSet::subtract(move _7, copy _8) -> [return: bb6, unwind unreachable];"###, .project, [.pin 30460]⟩,
  ⟨.pin 29951, 1, r###"_4 = core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>(copy _5, move _7) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 30018]⟩,
  ⟨.pin 30035, 27, r###"_61 = CharSet::push_merged(copy _62, move _63) -> [return: bb5, unwind unreachable];"###, .project, [.pin 30736]⟩,
  ⟨.pin 30293, 11, r###"_31 = Interval::new(copy _22, copy _25) -> [return: bb12, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 30460, 15, r###"_30 = Interval::new(move _31, move _32) -> [return: bb16, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 30460, 21, r###"_47 = Interval::new(move _48, move _49) -> [return: bb22, unwind unreachable];"###, .project, [.pin 29140]⟩,
  ⟨.pin 30663, 0, r###"_5 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 33110]⟩,
  ⟨.pin 30663, 1, r###"_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 28851]⟩,
  ⟨.pin 30663, 2, r###"_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"###, .project, [.pin 29550]⟩,
  ⟨.pin 30663, 3, r###"_0 = CharSet::subtract(move _6, copy _1) -> [return: bb4, unwind unreachable];"###, .project, [.pin 30460]⟩,
  ⟨.pin 30701, 0, r###"_6 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 33110]⟩,
  ⟨.pin 30701, 1, r###"_5 = std::slice::<impl [Interval]>::to_vec(copy _6) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 28851]⟩,
  ⟨.pin 30701, 2, r###"_4 = CharSet::from_u32_intervals(move _5) -> [return: bb3, unwind unreachable];"###, .project, [.pin 29550]⟩,
  ⟨.pin 30701, 3, r###"_0 = CharSet::intersect(copy _1, copy _3) -> [return: bb4, unwind unreachable];"###, .project, [.pin 30293]⟩,
  ⟨.pin 32577, 0, r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_enum::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Visitor<'_>>(copy _1, const "Alphabet", const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Alphabet>::deserialize::VARIANTS, const config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Visitor::<'_> {{ marker: PhantomData::<Alphabet>, lifetime: PhantomData::<&()> }}) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 32853, .pin 32873]⟩,
  ⟨.pin 32840, 0, r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_identifier::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor>(copy _1, const config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__FieldVisitor) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 32594, .pin 32615, .pin 32675, .pin 32727]⟩,
  ⟨.pin 32873, 0, r###"_3 = <__A as EnumAccess<'_>>::variant::<config::_::<impl Deserialize<'de> for Alphabet>::deserialize::__Field>(copy _2) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 32840]⟩,
  ⟨.pin 33368, 0, r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_struct::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor<'_>>(copy _1, const "Config", const config::_::<impl analysis::_::_serde::Deserialize<'de> for config::Config>::deserialize::FIELDS, const config::_::<impl Deserialize<'de> for Config>::deserialize::__Visitor::<'_> {{ marker: PhantomData::<Config>, lifetime: PhantomData::<&()> }}) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 34043, .pin 34063, .pin 34474]⟩,
  ⟨.pin 34030, 0, r###"_0 = <__D as analysis::_::_serde::Deserializer<'_>>::deserialize_identifier::<config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor>(copy _1, const config::_::<impl Deserialize<'de> for Config>::deserialize::__FieldVisitor) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 33385, .pin 33405, .pin 33493, .pin 33609]⟩,
  ⟨.pin 34063, 0, r###"_3 = <Config as Default>::default() -> [return: bb1, unwind unreachable];"###, .project, [.pin 35584]⟩,
  ⟨.pin 34063, 1, r###"_6 = <__A as SeqAccess<'_>>::next_element::<Alphabet>(copy _7) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 32577]⟩,
  ⟨.pin 34474, 1, r###"_10 = <__A as MapAccess<'_>>::next_key::<config::_::<impl Deserialize<'de> for Config>::deserialize::__Field>(copy _11) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 34030]⟩,
  ⟨.pin 34474, 7, r###"_78 = <Config as Default>::default() -> [return: bb63, unwind unreachable];"###, .project, [.pin 35584]⟩]

def chunk2 : List Site := [
  ⟨.pin 34474, 18, r###"_23 = <__A as MapAccess<'_>>::next_value::<Alphabet>(copy _24) -> [return: bb19, unwind unreachable];"###, .callback, [.pin 32577]⟩,
  ⟨.pin 36070, 1, r###"_4 = Result::<std::string::String, std::io::Error>::map_err::<ConfigError, {closure@src/config.rs:94:57: 94:65}>(move _5, move _6) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 36151]⟩,
  ⟨.pin 36070, 7, r###"_10 = toml::from_str::<Config>(copy _11) -> [return: bb8, unwind unreachable];"###, .callback, [.pin 33368]⟩,
  ⟨.pin 36070, 8, r###"_0 = Result::<Config, toml::de::Error>::map_err::<ConfigError, {closure@src/config.rs:98:43: 98:51}>(move _10, move _13) -> [return: bb9, unwind unreachable];"###, .callback, [.pin 36176]⟩,
  ⟨.pin 51253, 1, r###"_4 = nfa::Builder::build(move _5, copy _1) -> [return: bb2, unwind unreachable];"###, .project, [.pin 52317]⟩,
  ⟨.pin 51490, 0, r###"_0 = Nfa::epsilon_closure::<[usize; 1]>(copy _1, move _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 51939]⟩,
  ⟨.pin 51507, 9, r###"_0 = Nfa::epsilon_closure::<Vec<usize>>(copy _1, move _36) -> [return: bb20, unwind unreachable];"###, .project, [.pin 51939]⟩,
  ⟨.pin 51507, 14, r###"_24 = CharSet::contains(move _25, copy _3) -> [return: bb15, unwind unreachable];"###, .project, [.pin 29951]⟩,
  ⟨.pin 51675, 1, r###"_3 = <Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>(move _4, const ZeroSized: {closure@src/nfa.rs:92:35: 92:43}) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 51730]⟩,
  ⟨.pin 51832, 0, r###"_3 = Nfa::start_subset(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 51490]⟩,
  ⟨.pin 51832, 9, r###"_11 = Nfa::step(copy _1, copy _12, copy _10) -> [return: bb10, unwind unreachable];"###, .project, [.pin 51507]⟩,
  ⟨.pin 51832, 14, r###"_0 = Nfa::is_accepting(copy _1, copy _16) -> [return: bb15, unwind unreachable];"###, .project, [.pin 51675]⟩,
  ⟨.pin 51939, 26, r###"_43 = <Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>(move _44, const ZeroSized: {closure@src/nfa.rs:141:25: 141:44}) -> [return: bb27, unwind unreachable];"###, .callback, [.pin 52158]⟩,
  ⟨.pin 51939, 27, r###"_0 = <FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>(move _43) -> [return: bb28, unwind unreachable];"###, .callback, [.pin 52158]⟩,
  ⟨.pin 52178, 1, r###"_5 = <State as Default>::default() -> [return: bb2, unwind unreachable];"###, .project, [.pin 51103]⟩,
  ⟨.pin 52233, 0, r###"_5 = CharSet::is_empty(move _6) -> [return: bb1, unwind unreachable];"###, .project, [.pin 30805]⟩,
  ⟨.pin 52286, 0, r###"_2 = nfa::Builder::state(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52286, 1, r###"_3 = nfa::Builder::state(copy _1) -> [return: bb2, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52286, 2, r###"_4 = nfa::Builder::epsilon(copy _1, copy _2, copy _3) -> [return: bb3, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52317, 3, r###"_37 = nfa::Builder::state(copy _1) -> [return: bb29, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52317, 5, r###"_12 = nfa::Builder::state(copy _1) -> [return: bb12, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52317, 6, r###"_6 = nfa::Builder::state(copy _1) -> [return: bb8, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52317, 7, r###"_0 = nfa::Builder::empty(copy _1) -> [return: bb38, unwind unreachable];"###, .project, [.pin 52286]⟩,
  ⟨.pin 52317, 8, r###"_7 = nfa::Builder::state(copy _1) -> [return: bb9, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52317, 9, r###"_9 = CharSet::singleton(move _10) -> [return: bb10, unwind unreachable];"###, .project, [.pin 29421]⟩,
  ⟨.pin 52317, 10, r###"_8 = nfa::Builder::transition(copy _1, copy _6, copy _7, move _9) -> [return: bb11, unwind unreachable];"###, .project, [.pin 52233]⟩,
  ⟨.pin 52317, 12, r###"_13 = nfa::Builder::state(copy _1) -> [return: bb13, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52317, 13, r###"_15 = <CharSet as Clone>::clone(copy _11) -> [return: bb14, unwind unreachable];"###, .project, [.pin 29194]⟩,
  ⟨.pin 52317, 14, r###"_14 = nfa::Builder::transition(copy _1, copy _12, copy _13, move _15) -> [return: bb15, unwind unreachable];"###, .project, [.pin 52233]⟩,
  ⟨.pin 52317, 19, r###"_23 = nfa::Builder::build(copy _1, copy _19) -> [return: bb21, unwind unreachable];"###, .project, [.pin 52317]⟩,
  ⟨.pin 52317, 20, r###"_0 = nfa::Builder::empty(copy _1) -> [return: bb38, unwind unreachable];"###, .project, [.pin 52286]⟩,
  ⟨.pin 52317, 25, r###"_31 = nfa::Builder::build(copy _1, copy _30) -> [return: bb27, unwind unreachable];"###, .project, [.pin 52317]⟩,
  ⟨.pin 52317, 27, r###"_32 = nfa::Builder::epsilon(copy _1, move _33, move _34) -> [return: bb28, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52317, 29, r###"_38 = nfa::Builder::state(copy _1) -> [return: bb30, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52317, 34, r###"_45 = nfa::Builder::build(copy _1, copy _44) -> [return: bb36, unwind unreachable];"###, .project, [.pin 52317]⟩,
  ⟨.pin 52317, 36, r###"_46 = nfa::Builder::epsilon(copy _1, copy _37, move _47) -> [return: bb37, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52317, 37, r###"_48 = nfa::Builder::epsilon(copy _1, move _49, copy _38) -> [return: bb32, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52317, 40, r###"_0 = nfa::Builder::repeat(copy _1, move _53, move _54, move _55) -> [return: bb38, unwind unreachable];"###, .project, [.pin 52661]⟩,
  ⟨.pin 52661, 0, r###"_5 = nfa::Builder::empty(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 52286]⟩,
  ⟨.pin 52661, 6, r###"_13 = nfa::Builder::build(copy _1, copy _2) -> [return: bb8, unwind unreachable];"###, .project, [.pin 52317]⟩,
  ⟨.pin 52661, 8, r###"_14 = nfa::Builder::epsilon(copy _1, move _15, move _16) -> [return: bb9, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 10, r###"_36 = nfa::Builder::state(copy _1) -> [return: bb22, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52661, 15, r###"_27 = nfa::Builder::state(copy _1) -> [return: bb17, unwind unreachable];"###, .project, [.pin 52178]⟩,
  ⟨.pin 52661, 17, r###"_28 = nfa::Builder::build(copy _1, copy _2) -> [return: bb18, unwind unreachable];"###, .project, [.pin 52317]⟩,
  ⟨.pin 52661, 18, r###"_29 = nfa::Builder::epsilon(copy _1, move _30, copy _27) -> [return: bb19, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 19, r###"_31 = nfa::Builder::epsilon(copy _1, move _32, move _33) -> [return: bb20, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 20, r###"_34 = nfa::Builder::epsilon(copy _1, move _35, copy _27) -> [return: bb21, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 23, r###"_44 = nfa::Builder::build(copy _1, copy _2) -> [return: bb27, unwind unreachable];"###, .project, [.pin 52317]⟩]

def chunk3 : List Site := [
  ⟨.pin 52661, 24, r###"_39 = nfa::Builder::epsilon(copy _1, move _40, copy _36) -> [return: bb25, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 25, r###"_41 = nfa::Builder::epsilon(copy _1, move _42, move _43) -> [return: bb26, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 27, r###"_45 = nfa::Builder::epsilon(copy _1, move _46, copy _36) -> [return: bb28, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 28, r###"_47 = nfa::Builder::epsilon(copy _1, move _48, move _49) -> [return: bb29, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 29, r###"_50 = nfa::Builder::epsilon(copy _1, move _51, copy _36) -> [return: bb30, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 52661, 30, r###"_52 = nfa::Builder::epsilon(copy _1, move _53, move _54) -> [return: bb31, unwind unreachable];"###, .project, [.pin 52208]⟩,
  ⟨.pin 53033, 0, r###"_2 = <FrontendErrorKind as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 52922]⟩,
  ⟨.pin 53596, 0, r###"_0 = FrontendError::new::<impl Into<String>>(move _3, copy _1, copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53573]⟩,
  ⟨.pin 53612, 0, r###"_0 = FrontendError::new::<impl Into<String>>(move _3, copy _1, copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53573]⟩,
  ⟨.pin 53696, 0, r###"_0 = Span::new(move _2, move _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 53713, 0, r###"_3 = parse_inner(copy _1, copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53732]⟩,
  ⟨.pin 53713, 1, r###"_0 = Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>(move _3, FrontendError::with_default_hint) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 53651]⟩,
  ⟨.pin 53732, 0, r###"_3 = Parser::<'_>::new(copy _1, copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53936]⟩,
  ⟨.pin 53732, 1, r###"_6 = Parser::<'_>::parse_alt(move _7) -> [return: bb2, unwind unreachable];"###, .project, [.pin 54102]⟩,
  ⟨.pin 53732, 5, r###"_11 = Parser::<'_>::peek(move _12) -> [return: bb7, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 53732, 14, r###"_26 = Span::new(copy _14, move _27) -> [return: bb15, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 53732, 15, r###"_16 = FrontendError::syntax::<std::string::String>(move _17, move _26) -> [return: bb16, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 53732, 17, r###"_31 = validate_anchors(copy _32) -> [return: bb18, unwind unreachable];"###, .project, [.pin 58181]⟩,
  ⟨.pin 54020, 0, r###"_0 = Parser::<'_>::peek(move _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54060, 0, r###"_3 = Parser::<'_>::peek(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54060, 1, r###"_2 = std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>(move _3, const ZeroSized: {closure@src/parser.rs:112:18: 112:31}) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 54090]⟩,
  ⟨.pin 54102, 0, r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54060]⟩,
  ⟨.pin 54102, 2, r###"_8 = Parser::<'_>::parse_concat(copy _1) -> [return: bb3, unwind unreachable];"###, .project, [.pin 54411]⟩,
  ⟨.pin 54102, 10, r###"_13 = Parser::<'_>::peek(move _14) -> [return: bb11, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54102, 16, r###"_16 = Parser::<'_>::bump(copy _1) -> [return: bb17, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 54102, 17, r###"_20 = Parser::<'_>::parse_concat(copy _1) -> [return: bb18, unwind unreachable];"###, .project, [.pin 54411]⟩,
  ⟨.pin 54102, 25, r###"_25 = std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>(move _26, const ZeroSized: {closure@src/parser.rs:123:39: 123:45}) -> [return: bb26, unwind unreachable];"###, .callback, [.pin 54401]⟩,
  ⟨.pin 54102, 32, r###"_39 = Span::new(copy _2, copy _24) -> [return: bb33, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 54102, 33, r###"_36 = Expr::new(move _37, move _39) -> [return: bb34, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 54411, 0, r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54060]⟩,
  ⟨.pin 54411, 3, r###"_5 = Parser::<'_>::peek(move _6) -> [return: bb4, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54411, 9, r###"_13 = Parser::<'_>::parse_repeat(copy _1) -> [return: bb10, unwind unreachable];"###, .project, [.pin 54657]⟩,
  ⟨.pin 54411, 18, r###"_18 = std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>(move _19, const ZeroSized: {closure@src/parser.rs:140:36: 140:42}) -> [return: bb19, unwind unreachable];"###, .callback, [.pin 54647]⟩,
  ⟨.pin 54411, 22, r###"_34 = Span::new(copy _2, copy _17) -> [return: bb29, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 54411, 24, r###"_26 = Span::new(copy _2, copy _2) -> [return: bb25, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 54411, 25, r###"_24 = Expr::new(move _25, move _26) -> [return: bb26, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 54411, 29, r###"_31 = Expr::new(move _32, move _34) -> [return: bb30, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 54657, 0, r###"_4 = Parser::<'_>::parse_atom(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 56131]⟩,
  ⟨.pin 54657, 4, r###"_11 = Parser::<'_>::peek(move _12) -> [return: bb6, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54657, 10, r###"_31 = Parser::<'_>::parse_braced_quantifier(copy _1) -> [return: bb20, unwind unreachable];"###, .project, [.pin 55151]⟩,
  ⟨.pin 54657, 11, r###"_26 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 54657, 12, r###"_22 = Parser::<'_>::bump(copy _1) -> [return: bb16, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 54657, 13, r###"_18 = Parser::<'_>::bump(copy _1) -> [return: bb14, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 54657, 24, r###"_36 = Parser::<'_>::peek(move _37) -> [return: bb25, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54657, 32, r###"_52 = Span::new(copy _39, move _53) -> [return: bb33, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 54657, 33, r###"_42 = FrontendError::unsupported::<std::string::String>(move _43, move _52) -> [return: bb34, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 54657, 34, r###"_41 = FrontendError::with_hint::<&str>(move _42, const "remove the suffix; language relations ignore backtracking preference") -> [return: bb35, unwind unreachable];"###, .project, [.pin 53628]⟩,
  ⟨.pin 54657, 36, r###"_56 = Parser::<'_>::peek(move _57) -> [return: bb37, unwind unreachable];"###, .project, [.pin 53957]⟩]

def chunk4 : List Site := [
  ⟨.pin 54657, 42, r###"_62 = Parser::<'_>::peek(move _63) -> [return: bb43, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 54657, 50, r###"_75 = Span::new(copy _59, move _76) -> [return: bb51, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 54657, 51, r###"_65 = FrontendError::syntax::<std::string::String>(move _66, move _75) -> [return: bb52, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 54657, 53, r###"_81 = Span::new(copy _9, copy _16) -> [return: bb54, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 54657, 54, r###"_79 = Span::join(move _80, move _81) -> [return: bb55, unwind unreachable];"###, .project, [.pin 27985]⟩,
  ⟨.pin 54657, 56, r###"_82 = Expr::new(move _83, copy _79) -> [return: bb57, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 55151, 0, r###"_4 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 55151, 2, r###"_10 = Parser::<'_>::parse_number(copy _1) -> [return: bb3, unwind unreachable];"###, .project, [.pin 55894]⟩,
  ⟨.pin 55151, 6, r###"_8 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>(copy _13, move _14) -> [return: bb8, unwind unreachable];"###, .callback, [.pin 55812]⟩,
  ⟨.pin 55151, 10, r###"_21 = Parser::<'_>::peek(move _22) -> [return: bb12, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 55151, 16, r###"_24 = Parser::<'_>::bump(copy _1) -> [return: bb18, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 55151, 18, r###"_26 = Parser::<'_>::parse_number(copy _1) -> [return: bb19, unwind unreachable];"###, .project, [.pin 55894]⟩,
  ⟨.pin 55151, 28, r###"_42 = Span::new(copy _30, move _43) -> [return: bb29, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55151, 29, r###"_32 = FrontendError::syntax::<std::string::String>(move _33, move _42) -> [return: bb30, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 55151, 31, r###"_47 = Span::new(copy _2, move _48) -> [return: bb32, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55151, 32, r###"_46 = FrontendError::syntax::<&str>(const "unterminated repetition", move _47) -> [return: bb33, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 55151, 34, r###"_53 = Parser::<'_>::bump(copy _1) -> [return: bb35, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 55151, 35, r###"_52 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>(move _53, move _54) -> [return: bb36, unwind unreachable];"###, .callback, [.pin 55859]⟩,
  ⟨.pin 55151, 46, r###"_70 = Span::new(copy _49, move _71) -> [return: bb47, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55151, 47, r###"_60 = FrontendError::syntax::<std::string::String>(move _61, move _70) -> [return: bb48, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 55151, 53, r###"_78 = Span::new(copy _2, move _79) -> [return: bb54, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55151, 54, r###"_77 = FrontendError::syntax::<&str>(const "repetition upper bound is smaller than lower bound", move _78) -> [return: bb55, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 55151, 63, r###"_95 = Span::new(copy _2, move _96) -> [return: bb64, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55151, 64, r###"_83 = FrontendError::unsupported::<std::string::String>(move _84, move _95) -> [return: bb65, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 55151, 72, r###"_112 = Span::new(copy _2, move _113) -> [return: bb73, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55151, 73, r###"_100 = FrontendError::unsupported::<std::string::String>(move _101, move _112) -> [return: bb74, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 55812, 0, r###"_5 = Parser::<'_>::current_offset(copy _7) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54060]⟩,
  ⟨.pin 55812, 1, r###"_3 = Span::new(move _4, move _5) -> [return: bb2, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55812, 2, r###"_2 = FrontendError::syntax::<&str>(const "expected a decimal lower bound after '{'", move _3) -> [return: bb3, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 55812, 3, r###"_0 = FrontendError::with_hint::<&str>(move _2, const "use forms such as {2}, {2,}, or {2,5}") -> [return: bb4, unwind unreachable];"###, .project, [.pin 53628]⟩,
  ⟨.pin 55859, 1, r###"_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 55859, 2, r###"_0 = FrontendError::syntax::<&str>(const "unterminated repetition", move _2) -> [return: bb3, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 55894, 0, r###"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54060]⟩,
  ⟨.pin 55894, 2, r###"_6 = Parser::<'_>::peek(move _7) -> [return: bb3, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 55894, 7, r###"_16 = std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>(move _17, move _19) -> [return: bb8, unwind unreachable];"###, .callback, [.pin 56047]⟩,
  ⟨.pin 55894, 8, r###"_15 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>(move _16, move _21) -> [return: bb9, unwind unreachable];"###, .callback, [.pin 56067]⟩,
  ⟨.pin 55894, 12, r###"_28 = Parser::<'_>::bump(copy _1) -> [return: bb2, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 56067, 2, r###"_3 = Span::new(move _4, move _5) -> [return: bb3, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56067, 3, r###"_2 = FrontendError::syntax::<&str>(const "repetition bound overflows the representable range", move _3) -> [return: bb4, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56067, 4, r###"_0 = FrontendError::with_hint::<&str>(move _2, const "use a smaller bound no greater than the platform usize maximum") -> [return: bb5, unwind unreachable];"###, .project, [.pin 53628]⟩,
  ⟨.pin 56131, 0, r###"_6 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 56131, 1, r###"_5 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>(move _6, move _7) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 56668]⟩,
  ⟨.pin 56131, 9, r###"_87 = Span::new(copy _2, copy _11) -> [return: bb69, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 10, r###"_85 = Span::new(copy _2, copy _11) -> [return: bb67, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 12, r###"_72 = Span::new(copy _2, copy _11) -> [return: bb59, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 13, r###"_69 = Span::new(copy _2, copy _11) -> [return: bb57, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 14, r###"_0 = Parser::<'_>::parse_escape(copy _1, const false) -> [return: bb71, unwind unreachable];"###, .project, [.pin 56705]⟩,
  ⟨.pin 56131, 15, r###"_63 = CharSet::any(move _64, move _65) -> [return: bb54, unwind unreachable];"###, .project, [.pin 29880]⟩]

def chunk5 : List Site := [
  ⟨.pin 56131, 16, r###"_0 = Parser::<'_>::parse_class(copy _1, copy _2) -> [return: bb71, unwind unreachable];"###, .project, [.pin 57282]⟩,
  ⟨.pin 56131, 17, r###"_15 = Parser::<'_>::peek(move _16) -> [return: bb18, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 56131, 23, r###"_20 = Parser::<'_>::peek(move _21) -> [return: bb24, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 56131, 26, r###"_25 = Span::new(copy _2, move _26) -> [return: bb27, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 27, r###"_24 = FrontendError::unsupported::<&str>(const "lookaround, inline flags, and non-capturing group prefixes are not supported", move _25) -> [return: bb28, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 56131, 28, r###"_23 = FrontendError::with_hint::<&str>(move _24, const "use a plain capturing group; capture identity has no semantic effect") -> [return: bb29, unwind unreachable];"###, .project, [.pin 53628]⟩,
  ⟨.pin 56131, 30, r###"_30 = Parser::<'_>::parse_alt(copy _1) -> [return: bb31, unwind unreachable];"###, .project, [.pin 54102]⟩,
  ⟨.pin 56131, 33, r###"_39 = Parser::<'_>::bump(copy _1) -> [return: bb38, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 56131, 35, r###"_35 = Span::new(copy _2, move _36) -> [return: bb36, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 36, r###"_34 = FrontendError::syntax::<&str>(const "unterminated group", move _35) -> [return: bb37, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56131, 47, r###"_52 = Span::new(copy _37, move _53) -> [return: bb48, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 48, r###"_42 = FrontendError::syntax::<std::string::String>(move _43, move _52) -> [return: bb49, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56131, 51, r###"_58 = Span::new(copy _2, move _59) -> [return: bb52, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 52, r###"_56 = Expr::new(move _57, move _58) -> [return: bb53, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 56131, 54, r###"_66 = Span::new(copy _2, copy _11) -> [return: bb55, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 55, r###"_61 = Expr::new(move _62, move _66) -> [return: bb56, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 56131, 57, r###"_67 = Expr::new(move _68, move _69) -> [return: bb58, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 56131, 59, r###"_70 = Expr::new(move _71, move _72) -> [return: bb60, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 56131, 64, r###"_83 = Span::new(copy _2, copy _11) -> [return: bb65, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56131, 65, r###"_73 = FrontendError::syntax::<std::string::String>(move _74, move _83) -> [return: bb66, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56131, 67, r###"_84 = FrontendError::syntax::<&str>(const "unmatched ')'", move _85) -> [return: bb68, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56131, 69, r###"_0 = Parser::<'_>::literal_expr(move _86, copy _3, move _87) -> [return: bb71, unwind unreachable];"###, .project, [.pin 57159]⟩,
  ⟨.pin 56668, 2, r###"_2 = Span::new(move _3, move _4) -> [return: bb3, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56668, 3, r###"_0 = FrontendError::syntax::<&str>(const "expected a regex atom", move _2) -> [return: bb4, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56705, 3, r###"_4 = std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>(move _5, const ZeroSized: {closure@src/parser.rs:359:18: 359:31}) -> [return: bb4, unwind unreachable];"###, .callback, [.pin 57145]⟩,
  ⟨.pin 56705, 5, r###"_15 = Parser::<'_>::bump(copy _1) -> [return: bb9, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 56705, 6, r###"_11 = Span::new(copy _3, move _12) -> [return: bb7, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56705, 7, r###"_10 = FrontendError::syntax::<&str>(const "trailing backslash", move _11) -> [return: bb8, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 56705, 13, r###"_17 = Span::new(copy _3, move _18) -> [return: bb14, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 56705, 16, r###"_35 = CharSet::ascii_space() -> [return: bb29, unwind unreachable];"###, .project, [.pin 29807]⟩,
  ⟨.pin 56705, 17, r###"_32 = CharSet::ascii_space() -> [return: bb28, unwind unreachable];"###, .project, [.pin 29807]⟩,
  ⟨.pin 56705, 18, r###"_30 = CharSet::ascii_word() -> [return: bb26, unwind unreachable];"###, .project, [.pin 29716]⟩,
  ⟨.pin 56705, 19, r###"_27 = CharSet::ascii_word() -> [return: bb25, unwind unreachable];"###, .project, [.pin 29716]⟩,
  ⟨.pin 56705, 20, r###"_25 = CharSet::ascii_digits() -> [return: bb23, unwind unreachable];"###, .project, [.pin 29704]⟩,
  ⟨.pin 56705, 21, r###"_22 = CharSet::ascii_digits() -> [return: bb22, unwind unreachable];"###, .project, [.pin 29704]⟩,
  ⟨.pin 56705, 23, r###"_23 = CharSet::complement(move _24, move _26) -> [return: bb24, unwind unreachable];"###, .project, [.pin 30663]⟩,
  ⟨.pin 56705, 26, r###"_28 = CharSet::complement(move _29, move _31) -> [return: bb27, unwind unreachable];"###, .project, [.pin 30663]⟩,
  ⟨.pin 56705, 29, r###"_33 = CharSet::complement(move _34, move _36) -> [return: bb30, unwind unreachable];"###, .project, [.pin 30663]⟩,
  ⟨.pin 56705, 32, r###"_39 = Expr::new(move _40, copy _17) -> [return: bb33, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 56705, 37, r###"_44 = FrontendError::unsupported::<&str>(const "backreferences are not regular and are not supported", copy _17) -> [return: bb49, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 56705, 52, r###"_45 = FrontendError::unsupported::<&str>(const "word-boundary assertions are not supported", copy _17) -> [return: bb53, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 56705, 54, r###"_46 = FrontendError::unsupported::<&str>(const "this zero-width assertion is not supported", copy _17) -> [return: bb55, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 56705, 59, r###"_48 = FrontendError::unsupported::<std::string::String>(move _49, copy _17) -> [return: bb60, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 56705, 60, r###"_47 = FrontendError::with_hint::<&str>(move _48, const "use a literal character, an escaped metacharacter, or a documented shorthand class") -> [return: bb61, unwind unreachable];"###, .project, [.pin 53628]⟩,
  ⟨.pin 56705, 62, r###"_0 = Parser::<'_>::literal_expr(move _58, move _59, copy _17) -> [return: bb63, unwind unreachable];"###, .project, [.pin 57159]⟩,
  ⟨.pin 57159, 0, r###"_4 = <Alphabet as PartialEq>::eq(move _5, move _6) -> [return: bb1, unwind unreachable];"###, .project, [.pin 33053]⟩,
  ⟨.pin 57159, 7, r###"_10 = FrontendError::unsupported::<std::string::String>(move _11, copy _3) -> [return: bb8, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 57159, 8, r###"_9 = FrontendError::with_hint::<&str>(move _10, const "use --alphabet unicode to analyze this literal") -> [return: bb9, unwind unreachable];"###, .project, [.pin 53628]⟩]

def chunk6 : List Site := [
  ⟨.pin 57159, 10, r###"_20 = Expr::new(move _21, copy _3) -> [return: bb11, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 57282, 0, r###"_5 = Parser::<'_>::peek(move _6) -> [return: bb1, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 57282, 6, r###"_8 = Parser::<'_>::bump(copy _1) -> [return: bb7, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 57282, 9, r###"_9 = CharSet::empty() -> [return: bb10, unwind unreachable];"###, .project, [.pin 29407]⟩,
  ⟨.pin 57282, 11, r###"_16 = Parser::<'_>::peek(move _17) -> [return: bb15, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 57282, 12, r###"_12 = Span::new(copy _2, move _13) -> [return: bb13, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 57282, 13, r###"_11 = FrontendError::syntax::<&str>(const "unterminated character class", move _12) -> [return: bb14, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 57282, 19, r###"_21 = Parser::<'_>::bump(copy _1) -> [return: bb20, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 57282, 21, r###"_22 = CharSet::complement(move _24, move _25) -> [return: bb23, unwind unreachable];"###, .project, [.pin 30663]⟩,
  ⟨.pin 57282, 22, r###"_22 = CharSet::clipped(move _26, move _27) -> [return: bb23, unwind unreachable];"###, .project, [.pin 30701]⟩,
  ⟨.pin 57282, 24, r###"_31 = Span::new(copy _2, move _32) -> [return: bb25, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 57282, 25, r###"_28 = Expr::new(move _29, move _31) -> [return: bb26, unwind unreachable];"###, .project, [.pin 28317]⟩,
  ⟨.pin 57282, 27, r###"_36 = Parser::<'_>::parse_class_atom(copy _1, copy _2, move _37) -> [return: bb28, unwind unreachable];"###, .project, [.pin 57855]⟩,
  ⟨.pin 57282, 31, r###"_42 = Parser::<'_>::peek(move _43) -> [return: bb33, unwind unreachable];"###, .project, [.pin 53957]⟩,
  ⟨.pin 57282, 38, r###"_46 = Parser::<'_>::peek_n(move _47, const 1_usize) -> [return: bb39, unwind unreachable];"###, .project, [.pin 53984]⟩,
  ⟨.pin 57282, 44, r###"_51 = Parser::<'_>::bump(copy _1) -> [return: bb45, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 57282, 46, r###"_55 = Parser::<'_>::parse_class_atom(copy _1, copy _2, const true) -> [return: bb47, unwind unreachable];"###, .project, [.pin 57855]⟩,
  ⟨.pin 57282, 51, r###"_70 = Span::new(copy _49, move _71) -> [return: bb54, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 57282, 54, r###"_69 = FrontendError::unsupported::<&str>(const "character-class ranges require literal endpoints", move _70) -> [return: bb55, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 57282, 57, r###"_91 = CharSet::from_interval(copy _59, copy _60) -> [return: bb65, unwind unreachable];"###, .project, [.pin 29484]⟩,
  ⟨.pin 57282, 62, r###"_85 = Span::join(move _86, move _87) -> [return: bb63, unwind unreachable];"###, .project, [.pin 27985]⟩,
  ⟨.pin 57282, 63, r###"_73 = FrontendError::syntax::<std::string::String>(move _74, move _85) -> [return: bb64, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 57282, 65, r###"_88 = CharSet::union(move _89, copy _90) -> [return: bb66, unwind unreachable];"###, .project, [.pin 30035]⟩,
  ⟨.pin 57282, 69, r###"_92 = CharSet::union(move _93, copy _94) -> [return: bb70, unwind unreachable];"###, .project, [.pin 30035]⟩,
  ⟨.pin 57855, 0, r###"_8 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 54020]⟩,
  ⟨.pin 57855, 1, r###"_7 = std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>(move _8, move _9) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 58128]⟩,
  ⟨.pin 57855, 8, r###"_14 = Span::new(copy _4, move _15) -> [return: bb9, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 57855, 11, r###"_19 = ClassAtom::literal(const ']', copy _14) -> [return: bb12, unwind unreachable];"###, .project, [.pin 58163]⟩,
  ⟨.pin 57855, 14, r###"_23 = Parser::<'_>::parse_escape(copy _1, const true) -> [return: bb16, unwind unreachable];"###, .project, [.pin 56705]⟩,
  ⟨.pin 57855, 15, r###"_39 = Parser::<'_>::literal_expr(move _40, copy _5, copy _14) -> [return: bb25, unwind unreachable];"###, .project, [.pin 57159]⟩,
  ⟨.pin 57855, 22, r###"_29 = ClassAtom::literal(copy _28, move _30) -> [return: bb23, unwind unreachable];"###, .project, [.pin 58163]⟩,
  ⟨.pin 57855, 29, r###"_44 = ClassAtom::literal(copy _5, copy _14) -> [return: bb30, unwind unreachable];"###, .project, [.pin 58163]⟩,
  ⟨.pin 58128, 1, r###"_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"###, .project, [.pin 27974]⟩,
  ⟨.pin 58128, 2, r###"_0 = FrontendError::syntax::<&str>(const "unterminated character class", move _2) -> [return: bb3, unwind unreachable];"###, .project, [.pin 53596]⟩,
  ⟨.pin 58163, 0, r###"_3 = CharSet::singleton(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 29421]⟩,
  ⟨.pin 58181, 1, r###"_0 = reject_nested_anchor(copy _1) -> [return: bb25, unwind unreachable];"###, .project, [.pin 58374]⟩,
  ⟨.pin 58181, 13, r###"_27 = reject_nested_anchor(copy _14) -> [return: bb22, unwind unreachable];"###, .project, [.pin 58374]⟩,
  ⟨.pin 58181, 16, r###"_22 = FrontendError::unsupported::<&str>(const "'^' is only supported at the beginning of the whole regex", move _23) -> [return: bb20, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 58181, 19, r###"_24 = FrontendError::unsupported::<&str>(const "'$' is only supported at the end of the whole regex", move _25) -> [return: bb21, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 58374, 5, r###"_4 = FrontendError::unsupported::<&str>(const "anchors are only supported at the outer full-expression boundary", move _5) -> [return: bb6, unwind unreachable];"###, .project, [.pin 53612]⟩,
  ⟨.pin 58374, 12, r###"_15 = reject_nested_anchor(copy _13) -> [return: bb14, unwind unreachable];"###, .project, [.pin 58374]⟩,
  ⟨.pin 58374, 19, r###"_0 = reject_nested_anchor(move _19) -> [return: bb17, unwind unreachable];"###, .project, [.pin 58374]⟩,
  ⟨.pin 67787, 2, r###"_10 = <OrientationProbeStatistics as Clone>::clone(copy _11) -> [return: bb3, unwind unreachable];"###, .project, [.pin 66940]⟩,
  ⟨.pin 67787, 3, r###"_12 = <std::option::Option<OrientationProbeStatistics> as Clone>::clone(copy _13) -> [return: bb4, unwind unreachable];"###, .callback, [.pin 66940]⟩,
  ⟨.pin 35225, 10, r###"_23 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Alphabet>(copy _24, const "alphabet", copy _25) -> [return: bb12, unwind unreachable];"###, .callback, [.pin 33070]⟩,
  ⟨.pin 4681, 0, r###"_0 = AbstractionBackend::<AutomataBackend>::with_inner(const AutomataBackend) -> [return: bb1, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.pin 4693, 0, r###"_0 = AbstractionBackend::<AutomataBackend>::new() -> [return: bb1, unwind unreachable];"###, .project, [.pin 4681]⟩,
  ⟨.pin 7475, 3, r###"_6 = reverse_string(copy _7) -> [return: bb4, unwind unreachable];"###, .project, [.pin 7452]⟩]

def chunk7 : List Site := [
  ⟨.pin 23264, 0, r###"_2 = <Vec<Reg> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 23318, 0, r###"_0 = <Vec<Reg> as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 70134]⟩,
  ⟨.pin 23336, 0, r###"_0 = <Vec<Reg> as Hash>::hash::<__H>(copy _3, copy _2) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 70110]⟩,
  ⟨.pin 23366, 0, r###"_3 = Reg::kind(move _4) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 23366, 5, r###"_0 = LinearForm::empty() -> [return: bb9, unwind unreachable];"###, .project, [.pin 23352]⟩,
  ⟨.pin 23486, 2, r###"_0 = <std::slice::Iter<'_, Reg> as Iterator>::any::<for<'a> fn(&'a Reg) -> bool {Reg::nullable}>(move _2, Reg::nullable) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 70871]⟩,
  ⟨.pin 23566, 5, r###"_4 = <Reg as Clone>::clone(copy _3) -> [return: bb7, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 23566, 11, r###"_14 = <Reg as Clone>::clone(copy _12) -> [return: bb12, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 23675, 0, r###"_3 = Reg::kind(move _4) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 23990, 0, r###"_3 = Reg::kind(copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 23990, 7, r###"_8 = <Reg as Clone>::clone(copy _2) -> [return: bb8, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24065, 3, r###"_7 = Reg::eps() -> [return: bb4, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 24065, 4, r###"_5 = walk(copy _1, copy _6, copy _8, copy _9, copy _10) -> [return: bb5, unwind unreachable];"###, .project, [.pin 24213]⟩,
  ⟨.pin 24065, 9, r###"_14 = std::slice::<impl [Reg]>::sort_by::<for<'a, 'b> fn(&'a Reg, &'b Reg) -> std::cmp::Ordering {reg_ord}>(copy _15, reg_ord) -> [return: bb10, unwind unreachable];"###, .callback, [.pin 71088]⟩,
  ⟨.pin 24158, 0, r###"_6 = Reg::kind(copy _2) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 24158, 6, r###"_9 = <Reg as Clone>::clone(copy _2) -> [return: bb7, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24158, 7, r###"_0 = HashSet::<(usize, Reg)>::insert(copy _4, move _8) -> [return: bb8, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 24213, 2, r###"_50 = Reg::kind(copy _2) -> [return: bb43, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 24213, 5, r###"_10 = Reg::kind(copy _2) -> [return: bb6, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 24213, 10, r###"_8 = <Reg as Clone>::clone(copy _7) -> [return: bb11, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24213, 12, r###"_12 = <Reg as Clone>::clone(copy _7) -> [return: bb13, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24213, 13, r###"_13 = <Reg as Clone>::clone(copy _2) -> [return: bb14, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24213, 14, r###"_8 = Reg::then(move _12, move _13) -> [return: bb15, unwind unreachable];"###, .project, [.pin 70814]⟩,
  ⟨.pin 24213, 16, r###"_15 = Reg::kind(move _16) -> [return: bb17, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 24213, 21, r###"_18 = HashSet::<Reg>::insert(copy _5, move _19) -> [return: bb22, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 24213, 24, r###"_22 = visit(move _23, copy _2, copy _3, copy _4) -> [return: bb25, unwind unreachable];"###, .project, [.pin 24158]⟩,
  ⟨.pin 24213, 27, r###"_25 = walk(copy _26, copy _2, copy _3, copy _4, copy _5) -> [return: bb28, unwind unreachable];"###, .project, [.pin 24213]⟩,
  ⟨.pin 24213, 29, r###"_27 = visit(move _28, copy _2, copy _3, copy _4) -> [return: bb30, unwind unreachable];"###, .project, [.pin 24158]⟩,
  ⟨.pin 24213, 32, r###"_30 = walk(copy _31, copy _2, copy _3, copy _4, copy _5) -> [return: bb59, unwind unreachable];"###, .project, [.pin 24213]⟩,
  ⟨.pin 24213, 33, r###"_33 = visit(move _34, copy _2, copy _3, copy _4) -> [return: bb34, unwind unreachable];"###, .project, [.pin 24158]⟩,
  ⟨.pin 24213, 42, r###"_45 = walk(copy _44, copy _2, copy _3, copy _4, copy _5) -> [return: bb40, unwind unreachable];"###, .project, [.pin 24213]⟩,
  ⟨.pin 24213, 47, r###"_48 = <Reg as Clone>::clone(copy _47) -> [return: bb53, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24213, 49, r###"_54 = <Reg as Clone>::clone(copy _47) -> [return: bb50, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24213, 50, r###"_55 = <Reg as Clone>::clone(copy _2) -> [return: bb51, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24213, 52, r###"_48 = Reg::concat(move _52) -> [return: bb53, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 24213, 54, r###"_56 = visit(move _57, copy _59, copy _3, copy _4) -> [return: bb55, unwind unreachable];"###, .project, [.pin 24158]⟩,
  ⟨.pin 24213, 57, r###"_60 = walk(copy _61, copy _62, copy _3, copy _4, copy _5) -> [return: bb58, unwind unreachable];"###, .project, [.pin 24213]⟩,
  ⟨.pin 24622, 0, r###"_8 = <Reg as Clone>::clone(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24622, 1, r###"_4 = HashMap::<(Reg, char), RawForm>::get::<(Reg, char)>(move _5, copy _6) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 24622, 3, r###"_0 = <RawForm as Clone>::clone(copy _10) -> [return: bb4, unwind unreachable];"###, .project, [.pin 23566]⟩,
  ⟨.pin 24622, 6, r###"_12 = Reg::kind(copy _1) -> [return: bb7, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 24622, 9, r###"_42 = partial_der(copy _41, copy _2, copy _3) -> [return: bb39, unwind unreachable];"###, .project, [.pin 24622]⟩,
  ⟨.pin 24622, 12, r###"_15 = CharSet::contains(copy _14, copy _2) -> [return: bb14, unwind unreachable];"###, .project, [.pin 29951]⟩,
  ⟨.pin 24622, 13, r###"_11 = RawForm::empty() -> [return: bb40, unwind unreachable];"###, .project, [.pin 23666]⟩,
  ⟨.pin 24622, 15, r###"_16 = Reg::eps() -> [return: bb16, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 24622, 16, r###"_11 = RawForm::singleton(move _16) -> [return: bb40, unwind unreachable];"###, .project, [.pin 23675]⟩,
  ⟨.pin 24622, 17, r###"_11 = RawForm::empty() -> [return: bb40, unwind unreachable];"###, .project, [.pin 23666]⟩,
  ⟨.pin 24622, 19, r###"_19 = <std::slice::Iter<'_, Reg> as Iterator>::map::<RawForm, {closure@src/antimirov.rs:465:53: 465:56}>(move _20, move _22) -> [return: bb20, unwind unreachable];"###, .callback, [.pin 24906]⟩]

def chunk8 : List Site := [
  ⟨.pin 24622, 20, r###"_18 = <std::iter::Map<std::slice::Iter<'_, Reg>, {closure@src/antimirov.rs:465:53: 465:56}> as Iterator>::collect::<Vec<RawForm>>(move _19) -> [return: bb21, unwind unreachable];"###, .callback, [.pin 24906]⟩,
  ⟨.pin 24622, 21, r###"_11 = RawForm::union_many(move _18) -> [return: bb40, unwind unreachable];"###, .project, [.pin 23825]⟩,
  ⟨.pin 24622, 23, r###"_11 = RawForm::empty() -> [return: bb40, unwind unreachable];"###, .project, [.pin 23666]⟩,
  ⟨.pin 24622, 27, r###"_27 = Reg::eps() -> [return: bb31, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 24622, 29, r###"_30 = std::slice::<impl [Reg]>::to_vec(copy _31) -> [return: bb30, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 24622, 30, r###"_27 = Reg::concat(move _30) -> [return: bb31, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 24622, 31, r###"_34 = partial_der(copy _26, copy _2, copy _3) -> [return: bb32, unwind unreachable];"###, .project, [.pin 24622]⟩,
  ⟨.pin 24622, 32, r###"_33 = RawForm::then_all(move _34, copy _35) -> [return: bb33, unwind unreachable];"###, .project, [.pin 23990]⟩,
  ⟨.pin 24622, 33, r###"_36 = Reg::nullable(copy _26) -> [return: bb34, unwind unreachable];"###, .project, [.pin 70871]⟩,
  ⟨.pin 24622, 35, r###"_39 = partial_der(copy _40, copy _2, copy _3) -> [return: bb36, unwind unreachable];"###, .project, [.pin 24622]⟩,
  ⟨.pin 24622, 36, r###"_37 = RawForm::union(move _38, move _39) -> [return: bb37, unwind unreachable];"###, .project, [.pin 23738]⟩,
  ⟨.pin 24622, 39, r###"_11 = RawForm::then_all(move _42, copy _1) -> [return: bb40, unwind unreachable];"###, .project, [.pin 23990]⟩,
  ⟨.pin 24622, 40, r###"_45 = <Reg as Clone>::clone(copy _1) -> [return: bb41, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 24622, 41, r###"_46 = <RawForm as Clone>::clone(move _47) -> [return: bb42, unwind unreachable];"###, .project, [.pin 23566]⟩,
  ⟨.pin 24622, 42, r###"_43 = HashMap::<(Reg, char), RawForm>::insert(copy _3, move _44, move _46) -> [return: bb43, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 24906, 0, r###"_0 = partial_der(copy _2, move _3, copy _5) -> [return: bb1, unwind unreachable];"###, .project, [.pin 24622]⟩,
  ⟨.pin 24927, 2, r###"_7 = <std::slice::Iter<'_, Reg> as Iterator>::map::<RawForm, {closure@src/antimirov.rs:499:43: 499:46}>(move _8, move _11) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 24979]⟩,
  ⟨.pin 24927, 3, r###"_6 = <std::iter::Map<std::slice::Iter<'_, Reg>, {closure@src/antimirov.rs:499:43: 499:46}> as Iterator>::collect::<Vec<RawForm>>(move _7) -> [return: bb4, unwind unreachable];"###, .callback, [.pin 24979]⟩,
  ⟨.pin 24927, 4, r###"_5 = RawForm::union_many(move _6) -> [return: bb5, unwind unreachable];"###, .project, [.pin 23825]⟩,
  ⟨.pin 24927, 5, r###"_0 = RawForm::flatten(move _4) -> [return: bb6, unwind unreachable];"###, .project, [.pin 24065]⟩,
  ⟨.pin 24979, 0, r###"_0 = partial_der(copy _2, move _3, copy _5) -> [return: bb1, unwind unreachable];"###, .project, [.pin 24622]⟩,
  ⟨.pin 27078, 0, r###"_0 = match_antimirov(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];"###, .project, [.pin 27274]⟩,
  ⟨.pin 27095, 1, r###"_5 = <LinearForm as Clone>::clone(move _6) -> [return: bb2, unwind unreachable];"###, .project, [.pin 23264]⟩,
  ⟨.pin 27095, 2, r###"_3 = HashMap::<LinearForm, usize>::insert(move _4, move _5, const 0_usize) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 23336, .pin 23318]⟩,
  ⟨.pin 27172, 0, r###"_4 = HashMap::<LinearForm, usize>::get::<LinearForm>(move _5, copy _6) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 23336, .pin 23318]⟩,
  ⟨.pin 27172, 7, r###"_16 = <LinearForm as Clone>::clone(move _17) -> [return: bb8, unwind unreachable];"###, .project, [.pin 23264]⟩,
  ⟨.pin 27172, 9, r###"_18 = HashMap::<LinearForm, usize>::insert(move _19, move _20, copy _12) -> [return: bb10, unwind unreachable];"###, .callback, [.pin 23336, .pin 23318]⟩,
  ⟨.pin 27274, 2, r###"_9 = from_expr(copy _1) -> [return: bb3, unwind unreachable];"###, .project, [.pin 71584]⟩,
  ⟨.pin 27274, 3, r###"_8 = LinearForm::singleton(move _9) -> [return: bb4, unwind unreachable];"###, .project, [.pin 23366]⟩,
  ⟨.pin 27274, 4, r###"_7 = LinearFormInterner::new(move _8) -> [return: bb5, unwind unreachable];"###, .project, [.pin 27095]⟩,
  ⟨.pin 27274, 25, r###"_45 = partial_der_form(copy _46, copy _20, copy _49) -> [return: bb26, unwind unreachable];"###, .project, [.pin 24927]⟩,
  ⟨.pin 27274, 26, r###"_50 = LinearFormInterner::intern(move _51, copy _45, move _52) -> [return: bb27, unwind unreachable];"###, .project, [.pin 27172]⟩,
  ⟨.pin 27274, 35, r###"_70 = LinearForm::is_empty(copy _71) -> [return: bb36, unwind unreachable];"###, .project, [.pin 23471]⟩,
  ⟨.pin 27274, 40, r###"_81 = LinearForm::nullable(copy _78) -> [return: bb41, unwind unreachable];"###, .project, [.pin 23486]⟩,
  ⟨.pin 28014, 0, r###"_2 = <ExprKind as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 28328]⟩,
  ⟨.pin 28014, 1, r###"_4 = <Span as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"###, .project, [.pin 27708]⟩,
  ⟨.pin 28116, 7, r###"_8 = <CharSet as Clone>::clone(copy _7) -> [return: bb10, unwind unreachable];"###, .project, [.pin 29194]⟩,
  ⟨.pin 28116, 13, r###"_11 = <Rev<std::slice::Iter<'_, Expr>> as Iterator>::map::<Expr, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}>(move _12, Expr::reversed) -> [return: bb14, unwind unreachable];"###, .callback, [.pin 28116]⟩,
  ⟨.pin 28116, 14, r###"_10 = <std::iter::Map<Rev<std::slice::Iter<'_, Expr>>, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}> as Iterator>::collect::<Vec<Expr>>(move _11) -> [return: bb15, unwind unreachable];"###, .callback, [.pin 28116]⟩,
  ⟨.pin 28116, 17, r###"_17 = <std::slice::Iter<'_, Expr> as Iterator>::map::<Expr, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}>(move _18, Expr::reversed) -> [return: bb18, unwind unreachable];"###, .callback, [.pin 28116]⟩,
  ⟨.pin 28116, 18, r###"_16 = <std::iter::Map<std::slice::Iter<'_, Expr>, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}> as Iterator>::collect::<Vec<Expr>>(move _17) -> [return: bb19, unwind unreachable];"###, .callback, [.pin 28116]⟩,
  ⟨.pin 28116, 24, r###"_24 = Expr::reversed(move _25) -> [return: bb20, unwind unreachable];"###, .project, [.pin 28116]⟩,
  ⟨.pin 28328, 4, r###"_14 = <Box<Expr> as Clone>::clone(copy _11) -> [return: bb13, unwind unreachable];"###, .callback, [.pin 28014]⟩,
  ⟨.pin 28328, 5, r###"_10 = <Vec<Expr> as Clone>::clone(copy _9) -> [return: bb12, unwind unreachable];"###, .callback, [.pin 28014]⟩,
  ⟨.pin 28328, 6, r###"_8 = <Vec<Expr> as Clone>::clone(copy _7) -> [return: bb11, unwind unreachable];"###, .callback, [.pin 28014]⟩,
  ⟨.pin 28328, 7, r###"_6 = <CharSet as Clone>::clone(copy _5) -> [return: bb10, unwind unreachable];"###, .project, [.pin 29194]⟩,
  ⟨.pin 29254, 0, r###"_0 = <Vec<Interval> as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 28916]⟩,
  ⟨.pin 29272, 0, r###"_0 = <Vec<Interval> as Hash>::hash::<__H>(copy _3, copy _2) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 28950]⟩]

def chunk9 : List Site := [
  ⟨.pin 36294, 0, r###"_5 = <Reg as Clone>::clone(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 36294, 1, r###"_6 = HashMap::<(Reg, char), Reg>::get::<(Reg, char)>(move _7, copy _8) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 36294, 3, r###"_0 = <Reg as Clone>::clone(copy _10) -> [return: bb4, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 36294, 5, r###"_12 = Reg::kind(copy _1) -> [return: bb6, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 36294, 11, r###"_15 = CharSet::contains(copy _14, copy _2) -> [return: bb13, unwind unreachable];"###, .project, [.pin 29951]⟩,
  ⟨.pin 36294, 12, r###"_11 = Reg::null() -> [return: bb46, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 36294, 14, r###"_11 = Reg::eps() -> [return: bb46, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 36294, 15, r###"_11 = Reg::null() -> [return: bb46, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 36294, 17, r###"_11 = Reg::null() -> [return: bb46, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 36294, 21, r###"_19 = Reg::eps() -> [return: bb25, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 36294, 23, r###"_22 = std::slice::<impl [Reg]>::to_vec(copy _23) -> [return: bb24, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 36294, 24, r###"_19 = Reg::concat(move _22) -> [return: bb25, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 36294, 26, r###"_28 = derivative::<impl Reg>::derivative(copy _18, copy _2, copy _3) -> [return: bb27, unwind unreachable];"###, .project, [.pin 36294]⟩,
  ⟨.pin 36294, 27, r###"_29 = <Reg as Clone>::clone(move _30) -> [return: bb28, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 36294, 29, r###"_25 = Reg::concat(move _26) -> [return: bb30, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 36294, 30, r###"_31 = Reg::nullable(copy _18) -> [return: bb31, unwind unreachable];"###, .project, [.pin 70871]⟩,
  ⟨.pin 36294, 33, r###"_34 = derivative::<impl Reg>::derivative(move _35, copy _2, copy _3) -> [return: bb34, unwind unreachable];"###, .project, [.pin 36294]⟩,
  ⟨.pin 36294, 35, r###"_11 = Reg::alt(move _32) -> [return: bb37, unwind unreachable];"###, .project, [.pin 70558]⟩,
  ⟨.pin 36294, 39, r###"_38 = <std::slice::Iter<'_, Reg> as Iterator>::map::<Reg, {closure@src/derivative.rs:108:44: 108:47}>(move _39, move _41) -> [return: bb40, unwind unreachable];"###, .callback, [.pin 36702]⟩,
  ⟨.pin 36294, 40, r###"_37 = <std::iter::Map<std::slice::Iter<'_, Reg>, {closure@src/derivative.rs:108:44: 108:47}> as Iterator>::collect::<Vec<Reg>>(move _38) -> [return: bb41, unwind unreachable];"###, .callback, [.pin 36702]⟩,
  ⟨.pin 36294, 41, r###"_11 = Reg::alt(move _37) -> [return: bb46, unwind unreachable];"###, .project, [.pin 70558]⟩,
  ⟨.pin 36294, 42, r###"_46 = derivative::<impl Reg>::derivative(copy _43, copy _2, copy _3) -> [return: bb43, unwind unreachable];"###, .project, [.pin 36294]⟩,
  ⟨.pin 36294, 43, r###"_47 = <Reg as Clone>::clone(copy _1) -> [return: bb44, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 36294, 45, r###"_11 = Reg::concat(move _44) -> [return: bb46, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 36294, 46, r###"_50 = <Reg as Clone>::clone(move _51) -> [return: bb47, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 36294, 47, r###"_48 = HashMap::<(Reg, char), Reg>::insert(copy _3, move _49, move _50) -> [return: bb48, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 36702, 0, r###"_0 = derivative::<impl Reg>::derivative(copy _2, move _3, copy _5) -> [return: bb1, unwind unreachable];"###, .project, [.pin 36294]⟩,
  ⟨.pin 38750, 0, r###"_0 = match_brzozowski(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];"###, .project, [.pin 38946]⟩,
  ⟨.pin 38767, 1, r###"_5 = <Reg as Clone>::clone(move _6) -> [return: bb2, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 38767, 2, r###"_3 = HashMap::<Reg, usize>::insert(move _4, move _5, const 0_usize) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 38844, 0, r###"_4 = HashMap::<Reg, usize>::get::<Reg>(move _5, copy _6) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 38844, 7, r###"_16 = <Reg as Clone>::clone(move _17) -> [return: bb8, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 38844, 9, r###"_18 = HashMap::<Reg, usize>::insert(move _19, move _20, copy _12) -> [return: bb10, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 38946, 2, r###"_8 = from_expr(copy _1) -> [return: bb3, unwind unreachable];"###, .project, [.pin 71584]⟩,
  ⟨.pin 38946, 3, r###"_7 = ResidualInterner::new(move _8) -> [return: bb4, unwind unreachable];"###, .project, [.pin 38767]⟩,
  ⟨.pin 38946, 24, r###"_44 = derivative::<impl Reg>::derivative(copy _45, copy _19, copy _48) -> [return: bb25, unwind unreachable];"###, .project, [.pin 36294]⟩,
  ⟨.pin 38946, 25, r###"_49 = ResidualInterner::intern(move _50, copy _44, move _51) -> [return: bb26, unwind unreachable];"###, .project, [.pin 38844]⟩,
  ⟨.pin 38946, 34, r###"_70 = Reg::kind(copy _71) -> [return: bb35, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 38946, 42, r###"_82 = Reg::nullable(copy _79) -> [return: bb43, unwind unreachable];"###, .project, [.pin 70871]⟩,
  ⟨.pin 50974, 0, r###"_2 = <CharSet as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 29194]⟩,
  ⟨.pin 51037, 1, r###"_4 = <Vec<Transition> as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"###, .callback, [.pin 50974]⟩,
  ⟨.pin 51289, 0, r###"_3 = <State as Default>::default() -> [return: bb1, unwind unreachable];"###, .project, [.pin 51103]⟩,
  ⟨.pin 51289, 2, r###"_2 = std::vec::from_elem::<State>(move _3, move _4) -> [return: bb3, unwind unreachable];"###, .callback, [.pin 51037]⟩,
  ⟨.pin 51289, 23, r###"_41 = <CharSet as Clone>::clone(move _42) -> [return: bb24, unwind unreachable];"###, .project, [.pin 29194]⟩,
  ⟨.pin 69602, 2, r###"_10 = <Reg as Clone>::clone(copy _9) -> [return: bb11, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 69602, 3, r###"_8 = <Vec<Reg> as Clone>::clone(copy _7) -> [return: bb10, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 69602, 4, r###"_6 = <Vec<Reg> as Clone>::clone(copy _5) -> [return: bb9, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 69602, 5, r###"_4 = <CharSet as Clone>::clone(copy _3) -> [return: bb8, unwind unreachable];"###, .project, [.pin 29194]⟩]

def chunk10 : List Site := [
  ⟨.pin 69824, 8, r###"_0 = <&Reg as PartialEq>::eq(move _26, move _27) -> [return: bb12, unwind unreachable];"###, .callback, [.pin 70134]⟩,
  ⟨.pin 69824, 9, r###"_0 = <&Vec<Reg> as PartialEq>::eq(move _22, move _23) -> [return: bb12, unwind unreachable];"###, .callback, [.pin 70134]⟩,
  ⟨.pin 69824, 10, r###"_0 = <&Vec<Reg> as PartialEq>::eq(move _18, move _19) -> [return: bb12, unwind unreachable];"###, .callback, [.pin 70134]⟩,
  ⟨.pin 69824, 11, r###"_0 = <&CharSet as PartialEq>::eq(move _14, move _15) -> [return: bb12, unwind unreachable];"###, .callback, [.pin 29254]⟩,
  ⟨.pin 69976, 2, r###"_0 = <Reg as Hash>::hash::<__H>(copy _10, copy _2) -> [return: bb6, unwind unreachable];"###, .project, [.pin 70110]⟩,
  ⟨.pin 69976, 3, r###"_0 = <Vec<Reg> as Hash>::hash::<__H>(copy _9, copy _2) -> [return: bb6, unwind unreachable];"###, .callback, [.pin 70110]⟩,
  ⟨.pin 69976, 4, r###"_0 = <Vec<Reg> as Hash>::hash::<__H>(copy _8, copy _2) -> [return: bb6, unwind unreachable];"###, .callback, [.pin 70110]⟩,
  ⟨.pin 69976, 5, r###"_0 = <CharSet as Hash>::hash::<__H>(copy _7, copy _2) -> [return: bb6, unwind unreachable];"###, .project, [.pin 29272]⟩,
  ⟨.pin 70037, 1, r###"_3 = <RegKind as Hash>::hash::<DefaultHasher>(copy _1, copy _4) -> [return: bb2, unwind unreachable];"###, .project, [.pin 69976]⟩,
  ⟨.pin 70134, 6, r###"_0 = <RegKind as PartialEq>::eq(move _10, move _13) -> [return: bb7, unwind unreachable];"###, .project, [.pin 69824]⟩,
  ⟨.pin 70212, 0, r###"_2 = compute_hash(copy _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70037]⟩,
  ⟨.pin 70239, 0, r###"_0 = Reg::wrap(move _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70212]⟩,
  ⟨.pin 70253, 0, r###"_0 = Reg::wrap(move _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70212]⟩,
  ⟨.pin 70267, 0, r###"_2 = CharSet::is_empty(move _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 30805]⟩,
  ⟨.pin 70267, 2, r###"_0 = Reg::null() -> [return: bb4, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 70267, 3, r###"_0 = Reg::wrap(move _4) -> [return: bb4, unwind unreachable];"###, .project, [.pin 70212]⟩,
  ⟨.pin 70311, 0, r###"_2 = Reg::kind(move _3) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 70311, 2, r###"_0 = Reg::wrap(move _5) -> [return: bb5, unwind unreachable];"###, .project, [.pin 70212]⟩,
  ⟨.pin 70311, 4, r###"_0 = Reg::eps() -> [return: bb5, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 70363, 6, r###"_10 = Reg::kind(move _11) -> [return: bb8, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 70363, 11, r###"_0 = Reg::null() -> [return: bb24, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 70363, 13, r###"_15 = <std::slice::Iter<'_, Reg> as Iterator>::cloned::<'_, Reg>(move _16) -> [return: bb14, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 70363, 14, r###"_5 = <Vec<Reg> as Extend<Reg>>::extend::<Cloned<std::slice::Iter<'_, Reg>>>(move _14, move _15) -> [return: bb15, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 70363, 19, r###"_0 = Reg::wrap(move _24) -> [return: bb31, unwind unreachable];"###, .project, [.pin 70212]⟩,
  ⟨.pin 70363, 21, r###"_0 = Reg::eps() -> [return: bb31, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 70558, 6, r###"_10 = Reg::kind(move _11) -> [return: bb8, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 70558, 12, r###"_15 = <std::slice::Iter<'_, Reg> as Iterator>::cloned::<'_, Reg>(move _16) -> [return: bb13, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 70558, 13, r###"_5 = <Vec<Reg> as Extend<Reg>>::extend::<Cloned<std::slice::Iter<'_, Reg>>>(move _14, move _15) -> [return: bb14, unwind unreachable];"###, .callback, [.pin 70067]⟩,
  ⟨.pin 70558, 22, r###"_30 = HashSet::<Reg>::insert(move _31, copy _29) -> [return: bb20, unwind unreachable];"###, .callback, [.pin 70110, .pin 70134]⟩,
  ⟨.pin 70558, 27, r###"_35 = std::slice::<impl [Reg]>::sort_by::<for<'a, 'b> fn(&'a Reg, &'b Reg) -> std::cmp::Ordering {reg_ord}>(copy _36, reg_ord) -> [return: bb28, unwind unreachable];"###, .callback, [.pin 71088]⟩,
  ⟨.pin 70558, 30, r###"_0 = Reg::wrap(move _42) -> [return: bb37, unwind unreachable];"###, .project, [.pin 70212]⟩,
  ⟨.pin 70558, 32, r###"_0 = Reg::null() -> [return: bb37, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 70814, 2, r###"_0 = Reg::concat(move _3) -> [return: bb3, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 70871, 0, r###"_2 = Reg::kind(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 70871, 8, r###"_0 = <std::slice::Iter<'_, Reg> as Iterator>::all::<for<'a> fn(&'a Reg) -> bool {Reg::nullable}>(move _5, Reg::nullable) -> [return: bb11, unwind unreachable];"###, .callback, [.pin 70871]⟩,
  ⟨.pin 70871, 10, r###"_0 = <std::slice::Iter<'_, Reg> as Iterator>::any::<for<'a> fn(&'a Reg) -> bool {Reg::nullable}>(move _9, Reg::nullable) -> [return: bb11, unwind unreachable];"###, .callback, [.pin 70871]⟩,
  ⟨.pin 71088, 0, r###"_6 = Reg::kind(copy _1) -> [return: bb1, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 71088, 1, r###"_7 = Reg::kind(copy _2) -> [return: bb2, unwind unreachable];"###, .project, [.pin 70195]⟩,
  ⟨.pin 71088, 2, r###"_10 = rank(copy _3) -> [return: bb3, unwind unreachable];"###, .project, [.pin 71535]⟩,
  ⟨.pin 71088, 3, r###"_12 = rank(copy _4) -> [return: bb4, unwind unreachable];"###, .project, [.pin 71535]⟩,
  ⟨.pin 71088, 15, r###"_0 = reg_ord(copy _78, copy _79) -> [return: bb54, unwind unreachable];"###, .project, [.pin 71088]⟩,
  ⟨.pin 71088, 18, r###"_24 = CharSet::intervals(copy _22) -> [return: bb20, unwind unreachable];"###, .project, [.pin 29936]⟩,
  ⟨.pin 71088, 20, r###"_25 = CharSet::intervals(copy _23) -> [return: bb21, unwind unreachable];"###, .project, [.pin 29936]⟩,
  ⟨.pin 71088, 50, r###"_76 = reg_ord(copy _74, copy _75) -> [return: bb52, unwind unreachable];"###, .project, [.pin 71088]⟩,
  ⟨.pin 71584, 5, r###"_8 = <CharSet as Clone>::clone(copy _7) -> [return: bb9, unwind unreachable];"###, .project, [.pin 29194]⟩,
  ⟨.pin 71584, 6, r###"_5 = CharSet::singleton(move _6) -> [return: bb8, unwind unreachable];"###, .project, [.pin 29421]⟩,
  ⟨.pin 71584, 7, r###"_0 = Reg::eps() -> [return: bb25, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 71584, 8, r###"_0 = Reg::atom(move _5) -> [return: bb25, unwind unreachable];"###, .project, [.pin 70267]⟩]

def chunk11 : List Site := [
  ⟨.pin 71584, 9, r###"_0 = Reg::atom(move _8) -> [return: bb25, unwind unreachable];"###, .project, [.pin 70267]⟩,
  ⟨.pin 71584, 11, r###"_0 = Reg::eps() -> [return: bb25, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 71584, 14, r###"_12 = <std::slice::Iter<'_, Expr> as Iterator>::map::<Reg, for<'a> fn(&'a Expr) -> Reg {from_expr}>(move _13, from_expr) -> [return: bb15, unwind unreachable];"###, .callback, [.pin 71584]⟩,
  ⟨.pin 71584, 15, r###"_11 = <std::iter::Map<std::slice::Iter<'_, Expr>, for<'a> fn(&'a Expr) -> Reg {from_expr}> as Iterator>::collect::<Vec<Reg>>(move _12) -> [return: bb16, unwind unreachable];"###, .callback, [.pin 71584]⟩,
  ⟨.pin 71584, 16, r###"_0 = Reg::concat(move _11) -> [return: bb25, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 71584, 18, r###"_0 = Reg::null() -> [return: bb25, unwind unreachable];"###, .project, [.pin 70239]⟩,
  ⟨.pin 71584, 21, r###"_18 = <std::slice::Iter<'_, Expr> as Iterator>::map::<Reg, for<'a> fn(&'a Expr) -> Reg {from_expr}>(move _19, from_expr) -> [return: bb22, unwind unreachable];"###, .callback, [.pin 71584]⟩,
  ⟨.pin 71584, 22, r###"_17 = <std::iter::Map<std::slice::Iter<'_, Expr>, for<'a> fn(&'a Expr) -> Reg {from_expr}> as Iterator>::collect::<Vec<Reg>>(move _18) -> [return: bb23, unwind unreachable];"###, .callback, [.pin 71584]⟩,
  ⟨.pin 71584, 23, r###"_0 = Reg::alt(move _17) -> [return: bb25, unwind unreachable];"###, .project, [.pin 70558]⟩,
  ⟨.pin 71584, 24, r###"_0 = expand_repeat(move _24, move _26, move _27) -> [return: bb25, unwind unreachable];"###, .project, [.pin 71781]⟩,
  ⟨.pin 71584, 27, r###"_24 = from_expr(move _25) -> [return: bb24, unwind unreachable];"###, .project, [.pin 71584]⟩,
  ⟨.pin 71781, 7, r###"_14 = <Reg as Clone>::clone(move _15) -> [return: bb9, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 71781, 11, r###"_19 = Reg::star(move _20) -> [return: bb12, unwind unreachable];"###, .project, [.pin 70311]⟩,
  ⟨.pin 71781, 13, r###"_0 = Reg::concat(move _21) -> [return: bb24, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 71781, 18, r###"_0 = Reg::concat(move _37) -> [return: bb24, unwind unreachable];"###, .project, [.pin 70363]⟩,
  ⟨.pin 71781, 19, r###"_34 = Reg::eps() -> [return: bb20, unwind unreachable];"###, .project, [.pin 70253]⟩,
  ⟨.pin 71781, 20, r###"_35 = <Reg as Clone>::clone(move _36) -> [return: bb21, unwind unreachable];"###, .project, [.pin 70067]⟩,
  ⟨.pin 71781, 22, r###"_31 = Reg::alt(move _32) -> [return: bb23, unwind unreachable];"###, .project, [.pin 70558]⟩,
  ⟨.pin 53264, 9, r###"_21 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<FrontendErrorKind>(copy _22, const "kind", copy _23) -> [return: bb11, unwind unreachable];"###, .callback, [.pin 52992]⟩,
  ⟨.pin 64676, 39, r###"_54 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<FrontendError>>(copy _55, const "error", copy _56) -> [return: bb40, unwind unreachable];"###, .callback, [.pin 53264]⟩,
  ⟨.pin 66000, 46, r###"_73 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Alphabet>(copy _74, const "alphabet", copy _75) -> [return: bb48, unwind unreachable];"###, .callback, [.pin 33070]⟩,
  ⟨.pin 66000, 50, r###"_79 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Timings>(copy _80, const "timings", copy _81) -> [return: bb52, unwind unreachable];"###, .callback, [.pin 65335]⟩,
  ⟨.pin 67954, 30, r###"_50 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<OrientationProbeStatistics>(copy _51, const "forward", copy _52) -> [return: bb32, unwind unreachable];"###, .callback, [.pin 67183]⟩,
  ⟨.pin 67954, 38, r###"_58 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<OrientationProbeStatistics>>(copy _59, const "reversed", copy _60) -> [return: bb39, unwind unreachable];"###, .callback, [.pin 67183]⟩,
  ⟨.pin 68483, 28, r###"_42 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<OrientationSelection>>(copy _43, const "orientation_selection", copy _44) -> [return: bb29, unwind unreachable];"###, .callback, [.pin 67954]⟩,
  ⟨.pin 69034, 25, r###"_44 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<BackendInfo>(copy _45, const "backend", copy _46) -> [return: bb27, unwind unreachable];"###, .callback, [.pin 68483]⟩,
  ⟨.pin 69034, 29, r###"_50 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Query>(copy _51, const "query", copy _52) -> [return: bb31, unwind unreachable];"###, .callback, [.pin 5478]⟩,
  ⟨.pin 69034, 33, r###"_56 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Verdict>(copy _57, const "verdict", copy _58) -> [return: bb35, unwind unreachable];"###, .callback, [.pin 64115]⟩,
  ⟨.pin 69034, 41, r###"_64 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<Witness>>(copy _65, const "witness", copy _66) -> [return: bb42, unwind unreachable];"###, .callback, [.pin 64308]⟩,
  ⟨.pin 69034, 48, r###"_75 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Diagnostic>(copy _76, const "diagnostic", copy _77) -> [return: bb49, unwind unreachable];"###, .callback, [.pin 64676]⟩,
  ⟨.pin 69034, 51, r###"_81 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Statistics>(copy _82, const "statistics", copy _83) -> [return: bb53, unwind unreachable];"###, .callback, [.pin 66000]⟩,
  ⟨.pin 69034, 55, r###"_87 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Semantics>(copy _88, const "semantics", copy _89) -> [return: bb57, unwind unreachable];"###, .callback, [.pin 66629]⟩,
  ⟨.cli 16620, 1, r###"_5 = load_config(move _6) -> [return: bb2, unwind unreachable];"###, .project, [.cli 18639]⟩,
  ⟨.cli 16620, 2, r###"_4 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:464:18: 464:25}>(move _5, const ZeroSized: {closure@src/main.rs:464:18: 464:25}) -> [return: bb3, unwind unreachable];"###, .callback, [.cli 17882]⟩,
  ⟨.cli 16620, 6, r###"_11 = apply_overrides(copy _12, copy _13) -> [return: bb8, unwind unreachable];"###, .project, [.cli 18704]⟩,
  ⟨.cli 16620, 8, r###"_16 = Config::validate(move _17) -> [return: bb9, unwind unreachable];"###, .project, [.pin 36201]⟩,
  ⟨.cli 16620, 9, r###"_15 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:467:18: 467:25}>(move _16, const ZeroSized: {closure@src/main.rs:467:18: 467:25}) -> [return: bb10, unwind unreachable];"###, .callback, [.cli 17939]⟩,
  ⟨.cli 16620, 14, r###"_25 = toml::to_string_pretty::<Config>(copy _26) -> [return: bb15, unwind unreachable];"###, .callback, [.pin 35225]⟩,
  ⟨.cli 16620, 15, r###"_24 = Result::<std::string::String, toml::ser::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:470:64: 470:71}>(move _25, const ZeroSized: {closure@src/main.rs:470:64: 470:71}) -> [return: bb16, unwind unreachable];"###, .callback, [.cli 17996]⟩,
  ⟨.cli 16620, 41, r###"_67 = AbstractionBackend::<AutomataBackend>::with_inner(const AutomataBackend) -> [return: bb44, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.cli 16620, 44, r###"_68 = AbstractionBackend::<MinimizedBackend>::with_inner(const MinimizedBackend) -> [return: bb45, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.cli 16620, 45, r###"_69 = AbstractionBackend::<DerivativeBackend>::with_inner(const DerivativeBackend) -> [return: bb46, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.cli 16620, 46, r###"_70 = AbstractionBackend::<AntimirovBackend>::with_inner(const AntimirovBackend) -> [return: bb47, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.cli 16620, 47, r###"_71 = AbstractionBackend::<AntichainBackend>::with_inner(const AntichainBackend) -> [return: bb48, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.cli 16620, 48, r###"_72 = AbstractionBackend::<HkcBackend>::with_inner(const HkcBackend) -> [return: bb49, unwind unreachable];"###, .project, [.pin 4705]⟩,
  ⟨.cli 16620, 65, r###"_95 = <OrientationArg as Into<Orientation>>::into(move _96) -> [return: bb66, unwind unreachable];"###, .project, [.cli 7230]⟩,
  ⟨.cli 16620, 66, r###"_94 = OrientedBackend::<'_>::new(copy _73, move _95) -> [return: bb67, unwind unreachable];"###, .project, [.pin 7247]⟩,
  ⟨.cli 16620, 76, r###"_102 = analyze_match_with_backend(copy _109, copy _110, copy _111, copy _97) -> [return: bb83, unwind unreachable];"###, .project, [.pin 14920]⟩]

def chunk12 : List Site := [
  ⟨.cli 16620, 83, r###"_101 = Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>(move _102, render_analysis_error) -> [return: bb84, unwind unreachable];"###, .callback, [.cli 19168]⟩,
  ⟨.cli 16620, 89, r###"_141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];"###, .callback, [.pin 69034]⟩,
  ⟨.cli 16620, 90, r###"_140 = Result::<std::string::String, serde_json::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:554:70: 554:77}>(move _141, const ZeroSized: {closure@src/main.rs:554:70: 554:77}) -> [return: bb91, unwind unreachable];"###, .callback, [.cli 18055]⟩,
  ⟨.cli 16620, 96, r###"_150 = Timings::refresh_total(move _151) -> [return: bb97, unwind unreachable];"###, .project, [.pin 65743]⟩,
  ⟨.cli 16620, 97, r###"_153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];"###, .project, [.cli 18819]⟩,
  ⟨.cli 16620, 100, r###"_160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];"###, .project, [.cli 18819]⟩,
  ⟨.cli 16620, 110, r###"_175 = render_text(copy _176, move _177) -> [return: bb111, unwind unreachable];"###, .project, [.cli 19536]⟩,
  ⟨.cli 16620, 113, r###"_182 = Timings::refresh_total(move _183) -> [return: bb114, unwind unreachable];"###, .project, [.pin 65743]⟩,
  ⟨.cli 16620, 117, r###"_189 = render_timing_line(copy _190) -> [return: bb118, unwind unreachable];"###, .project, [.cli 19058]⟩,
  ⟨.cli 16620, 127, r###"_208 = policy_fails(move _209, move _210) -> [return: bb128, unwind unreachable];"###, .project, [.cli 20787]⟩,
  ⟨.cli 17882, 0, r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<ConfigError>(copy _12) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 35792]⟩,
  ⟨.cli 17939, 0, r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<ConfigError>(copy _12) -> [return: bb1, unwind unreachable];"###, .callback, [.pin 35792]⟩,
  ⟨.cli 18639, 1, r###"_0 = Config::load_raw(copy _3) -> [return: bb8, unwind unreachable];"###, .project, [.pin 36070]⟩,
  ⟨.cli 18639, 5, r###"_0 = Config::load_raw(copy _4) -> [return: bb8, unwind unreachable];"###, .project, [.pin 36070]⟩,
  ⟨.cli 18639, 6, r###"_7 = <Config as Default>::default() -> [return: bb7, unwind unreachable];"###, .project, [.pin 35584]⟩,
  ⟨.cli 18704, 1, r###"_5 = <AlphabetArg as Into<Alphabet>>::into(copy _4) -> [return: bb2, unwind unreachable];"###, .project, [.cli 8406]⟩,
  ⟨.cli 19168, 23, r###"_42 = <std::env::Args as Iterator>::map::<std::string::String, {closure@src/main.rs:720:22: 720:27}>(move _43, const ZeroSized: {closure@src/main.rs:720:22: 720:27}) -> [return: bb24, unwind unreachable];"###, .callback, [.cli 19482]⟩,
  ⟨.cli 19168, 24, r###"_41 = <std::iter::Map<std::env::Args, {closure@src/main.rs:720:22: 720:27}> as Iterator>::collect::<Vec<std::string::String>>(move _42) -> [return: bb25, unwind unreachable];"###, .callback, [.cli 19482]⟩,
  ⟨.cli 16388, 3, r###"_3 = rewrite_draw_option(copy _4) -> [return: bb4, unwind unreachable];"###, .project, [.cli 15689]⟩,
  ⟨.cli 16388, 5, r###"_7 = expand_benchmark_file(copy _8) -> [return: bb6, unwind unreachable];"###, .project, [.cli 15191]⟩,
  ⟨.cli 16388, 10, r###"_6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];"###, .callback, [.cli 274, .cli 322, .cli 346]⟩,
  ⟨.cli 16388, 11, r###"_6 = <Cli as Parser>::parse_from::<Vec<std::string::String>, std::string::String>(copy _12) -> [return: bb30, unwind unreachable];"###, .callback, [.cli 274, .cli 322, .cli 346]⟩,
  ⟨.cli 16388, 15, r###"_23 = run(move _24) -> [return: bb16, unwind unreachable];"###, .project, [.cli 16620]⟩,
  ⟨.cli 274, 1, r###"_0 = <Cli as clap::Args>::augment_args(copy _1) -> [return: bb2, unwind unreachable];"###, .project, [.cli 2328]⟩,
  ⟨.cli 322, 1, r###"_0 = <Cli as FromArgMatches>::from_arg_matches_mut(copy _2) -> [return: bb2, unwind unreachable];"###, .project, [.cli 346]⟩,
  ⟨.cli 346, 7, r###"_16 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:71:11: 71:15}>(move _17, const ZeroSized: {closure@src/main.rs:71:11: 71:15}) -> [return: bb8, unwind unreachable];"###, .callback, [.cli 933]⟩,
  ⟨.cli 346, 14, r###"_23 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:75:12: 75:16}>(move _24, const ZeroSized: {closure@src/main.rs:75:12: 75:16}) -> [return: bb15, unwind unreachable];"###, .callback, [.cli 954]⟩,
  ⟨.cli 346, 20, r###"_30 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:79:19: 79:23}>(move _31, const ZeroSized: {closure@src/main.rs:79:19: 79:23}) -> [return: bb21, unwind unreachable];"###, .callback, [.cli 975]⟩,
  ⟨.cli 346, 26, r###"_37 = Option::<FailOn>::ok_or_else::<clap::error::Error, {closure@src/main.rs:83:14: 83:20}>(move _38, const ZeroSized: {closure@src/main.rs:83:14: 83:20}) -> [return: bb27, unwind unreachable];"###, .callback, [.cli 996]⟩,
  ⟨.cli 346, 33, r###"_46 = Option::<BackendArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:93:14: 93:24}>(move _47, const ZeroSized: {closure@src/main.rs:93:14: 93:24}) -> [return: bb34, unwind unreachable];"###, .callback, [.cli 1017]⟩,
  ⟨.cli 346, 39, r###"_53 = Option::<OrientationArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:100:18: 100:32}>(move _54, const ZeroSized: {closure@src/main.rs:100:18: 100:32}) -> [return: bb40, unwind unreachable];"###, .callback, [.cli 1038]⟩,
  ⟨.cli 346, 45, r###"_60 = Option::<AbstractionInnerArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:111:24: 111:43}>(move _61, const ZeroSized: {closure@src/main.rs:111:24: 111:43}) -> [return: bb46, unwind unreachable];"###, .callback, [.cli 1059]⟩,
  ⟨.cli 346, 53, r###"_71 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:126:15: 126:19}>(move _72, const ZeroSized: {closure@src/main.rs:126:15: 126:19}) -> [return: bb54, unwind unreachable];"###, .callback, [.cli 1081]⟩,
  ⟨.cli 346, 58, r###"_79 = Option::<&str>::map::<bool, for<'a> fn(&'a str) -> bool {<Command as Subcommand>::has_subcommand}>(move _80, <Command as Subcommand>::has_subcommand) -> [return: bb59, unwind unreachable];"###, .callback, [.cli 14907]⟩,
  ⟨.cli 346, 61, r###"_83 = <Command as FromArgMatches>::from_arg_matches_mut(copy _1) -> [return: bb62, unwind unreachable];"###, .project, [.cli 8870]⟩,
  ⟨.cli 2328, 35, r###"_49 = <&&&&&clap::builder::_infer_ValueParser_for<AlphabetArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _51) -> [return: bb36, unwind unreachable];"###, .callback, [.cli 8080, .cli 8133, .cli 8159]⟩,
  ⟨.cli 2328, 36, r###"_46 = Arg::value_parser::<EnumValueParser<AlphabetArg>>(move _47, const EnumValueParser::<AlphabetArg>(PhantomData::<AlphabetArg>)) -> [return: bb37, unwind unreachable];"###, .callback, [.cli 8080, .cli 8133, .cli 8159]⟩,
  ⟨.cli 2328, 130, r###"_217 = <&&&&&clap::builder::_infer_ValueParser_for<FailOn> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _219) -> [return: bb131, unwind unreachable];"###, .callback, [.cli 8435, .cli 8530, .cli 8560]⟩,
  ⟨.cli 2328, 131, r###"_212 = Arg::value_parser::<EnumValueParser<FailOn>>(move _213, const EnumValueParser::<FailOn>(PhantomData::<FailOn>)) -> [return: bb132, unwind unreachable];"###, .callback, [.cli 8435, .cli 8530, .cli 8560]⟩,
  ⟨.cli 2328, 154, r###"_259 = <&&&&&clap::builder::_infer_ValueParser_for<BackendArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _261) -> [return: bb155, unwind unreachable];"###, .callback, [.cli 7264, .cli 7389, .cli 7429]⟩,
  ⟨.cli 2328, 155, r###"_254 = Arg::value_parser::<EnumValueParser<BackendArg>>(move _255, const EnumValueParser::<BackendArg>(PhantomData::<BackendArg>)) -> [return: bb156, unwind unreachable];"###, .callback, [.cli 7264, .cli 7389, .cli 7429]⟩,
  ⟨.cli 2328, 167, r###"_281 = <&&&&&clap::builder::_infer_ValueParser_for<OrientationArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _283) -> [return: bb168, unwind unreachable];"###, .callback, [.cli 7029, .cli 7100, .cli 7128]⟩,
  ⟨.cli 2328, 168, r###"_276 = Arg::value_parser::<EnumValueParser<OrientationArg>>(move _277, const EnumValueParser::<OrientationArg>(PhantomData::<OrientationArg>)) -> [return: bb169, unwind unreachable];"###, .callback, [.cli 7029, .cli 7100, .cli 7128]⟩,
  ⟨.cli 2328, 180, r###"_303 = <&&&&&clap::builder::_infer_ValueParser_for<AbstractionInnerArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _305) -> [return: bb181, unwind unreachable];"###, .callback, [.cli 7778, .cli 7876, .cli 7910]⟩,
  ⟨.cli 2328, 181, r###"_298 = Arg::value_parser::<EnumValueParser<AbstractionInnerArg>>(move _299, const EnumValueParser::<AbstractionInnerArg>(PhantomData::<AbstractionInnerArg>)) -> [return: bb182, unwind unreachable];"###, .callback, [.cli 7778, .cli 7876, .cli 7910]⟩,
  ⟨.cli 2328, 192, r###"_323 = <&&&&&clap::builder::_infer_ValueParser_for<DrawKindArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _325) -> [return: bb193, unwind unreachable];"###, .callback, [.cli 8206, .cli 8283, .cli 8311]⟩,
  ⟨.cli 2328, 193, r###"_320 = Arg::value_parser::<EnumValueParser<DrawKindArg>>(move _321, const EnumValueParser::<DrawKindArg>(PhantomData::<DrawKindArg>)) -> [return: bb194, unwind unreachable];"###, .callback, [.cli 8206, .cli 8283, .cli 8311]⟩,
  ⟨.cli 2328, 226, r###"_382 = <Command as Subcommand>::augment_subcommands(copy _359) -> [return: bb227, unwind unreachable];"###, .project, [.cli 11606]⟩]

def chunk13 : List Site := [
  ⟨.cli 8846, 1, r###"_0 = <Command as FromArgMatches>::from_arg_matches_mut(copy _2) -> [return: bb2, unwind unreachable];"###, .project, [.cli 8870]⟩,
  ⟨.cli 8870, 7, r###"_15 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:263:20: 263:26}>(move _16, const ZeroSized: {closure@src/main.rs:263:20: 263:26}) -> [return: bb8, unwind unreachable];"###, .callback, [.cli 9827]⟩,
  ⟨.cli 8870, 18, r###"_30 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:265:20: 265:26}>(move _31, const ZeroSized: {closure@src/main.rs:265:20: 265:26}) -> [return: bb19, unwind unreachable];"###, .callback, [.cli 9848]⟩,
  ⟨.cli 8870, 23, r###"_37 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:265:35: 265:41}>(move _38, const ZeroSized: {closure@src/main.rs:265:35: 265:41}) -> [return: bb24, unwind unreachable];"###, .callback, [.cli 9869]⟩,
  ⟨.cli 8870, 34, r###"_52 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:267:21: 267:27}>(move _53, const ZeroSized: {closure@src/main.rs:267:21: 267:27}) -> [return: bb35, unwind unreachable];"###, .callback, [.cli 9890]⟩,
  ⟨.cli 8870, 39, r###"_59 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:267:36: 267:42}>(move _60, const ZeroSized: {closure@src/main.rs:267:36: 267:42}) -> [return: bb40, unwind unreachable];"###, .callback, [.cli 9911]⟩,
  ⟨.cli 8870, 50, r###"_74 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:269:22: 269:28}>(move _75, const ZeroSized: {closure@src/main.rs:269:22: 269:28}) -> [return: bb51, unwind unreachable];"###, .callback, [.cli 9932]⟩,
  ⟨.cli 8870, 55, r###"_81 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:269:37: 269:43}>(move _82, const ZeroSized: {closure@src/main.rs:269:37: 269:43}) -> [return: bb56, unwind unreachable];"###, .callback, [.cli 9953]⟩,
  ⟨.cli 8870, 66, r###"_96 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:271:24: 271:30}>(move _97, const ZeroSized: {closure@src/main.rs:271:24: 271:30}) -> [return: bb67, unwind unreachable];"###, .callback, [.cli 9974]⟩,
  ⟨.cli 8870, 71, r###"_103 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:271:39: 271:45}>(move _104, const ZeroSized: {closure@src/main.rs:271:39: 271:45}) -> [return: bb72, unwind unreachable];"###, .callback, [.cli 9995]⟩,
  ⟨.cli 8870, 87, r###"_124 = Option::<DrawKindArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:277:15: 277:26}>(move _125, const ZeroSized: {closure@src/main.rs:277:15: 277:26}) -> [return: bb88, unwind unreachable];"###, .callback, [.cli 10016]⟩,
  ⟨.cli 8870, 92, r###"_131 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:279:16: 279:22}>(move _132, const ZeroSized: {closure@src/main.rs:279:16: 279:22}) -> [return: bb93, unwind unreachable];"###, .callback, [.cli 10037]⟩,
  ⟨.cli 11606, 146, r###"_245 = <&&&&&clap::builder::_infer_ValueParser_for<DrawKindArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _247) -> [return: bb147, unwind unreachable];"###, .callback, [.cli 8206, .cli 8283, .cli 8311]⟩,
  ⟨.cli 11606, 147, r###"_239 = Arg::value_parser::<EnumValueParser<DrawKindArg>>(move _240, const EnumValueParser::<DrawKindArg>(PhantomData::<DrawKindArg>)) -> [return: bb148, unwind unreachable];"###, .callback, [.cli 8206, .cli 8283, .cli 8311]⟩,
  ⟨.cli 15191, 13, r###"_18 = Result::<std::string::String, std::io::Error>::map_err::<std::string::String, {closure@src/main.rs:325:18: 325:25}>(move _19, move _20) -> [return: bb14, unwind unreachable];"###, .callback, [.cli 15558]⟩,
  ⟨.cli 15191, 19, r###"_25 = strip_comment_lines(copy _26) -> [return: bb20, unwind unreachable];"###, .project, [.cli 16003]⟩,
  ⟨.cli 15191, 21, r###"_31 = tokenize_args(copy _32) -> [return: bb22, unwind unreachable];"###, .project, [.cli 16070]⟩,
  ⟨.cli 15191, 22, r###"_30 = Result::<Vec<std::string::String>, std::string::String>::map_err::<std::string::String, {closure@src/main.rs:328:18: 328:25}>(move _31, move _34) -> [return: bb23, unwind unreachable];"###, .callback, [.cli 15624]⟩,
  ⟨.cli 16003, 1, r###"_5 = <std::str::Lines<'_> as Iterator>::filter::<{closure@src/main.rs:378:17: 378:23}>(move _6, const ZeroSized: {closure@src/main.rs:378:17: 378:23}) -> [return: bb2, unwind unreachable];"###, .callback, [.cli 16048]⟩,
  ⟨.cli 16003, 2, r###"_4 = <Filter<std::str::Lines<'_>, {closure@src/main.rs:378:17: 378:23}> as Iterator>::collect::<Vec<&str>>(move _5) -> [return: bb3, unwind unreachable];"###, .callback, [.cli 16048]⟩,
  ⟨.cli 19536, 1, r###"_6 = Verdict::as_str(move _7) -> [return: bb2, unwind unreachable];"###, .project, [.pin 64171]⟩,
  ⟨.cli 19536, 6, r###"_11 = Result::<std::string::String, serde_json::Error>::unwrap_or_else::<{closure@src/main.rs:737:66: 737:69}>(move _12, const ZeroSized: {closure@src/main.rs:737:66: 737:69}) -> [return: bb7, unwind unreachable];"###, .callback, [.cli 20643]⟩,
  ⟨.cli 19536, 50, r###"_85 = <Query as PartialEq>::eq(move _86, move _87) -> [return: bb51, unwind unreachable];"###, .project, [.pin 5461]⟩,
  ⟨.cli 19536, 52, r###"_82 = <Verdict as PartialEq>::eq(move _88, move _89) -> [return: bb54, unwind unreachable];"###, .project, [.pin 64098]⟩,
  ⟨.cli 19536, 80, r###"_146 = <Verdict as PartialEq>::eq(move _147, move _148) -> [return: bb81, unwind unreachable];"###, .project, [.pin 64098]⟩,
  ⟨.cli 19536, 82, r###"_158 = Option::<usize>::map::<std::string::String, {closure@src/main.rs:783:22: 783:29}>(move _159, const ZeroSized: {closure@src/main.rs:783:22: 783:29}) -> [return: bb83, unwind unreachable];"###, .callback, [.cli 20665]⟩,
  ⟨.cli 19536, 83, r###"_157 = Option::<std::string::String>::unwrap_or_else::<{closure@src/main.rs:784:33: 784:35}>(move _158, const ZeroSized: {closure@src/main.rs:784:33: 784:35}) -> [return: bb84, unwind unreachable];"###, .callback, [.cli 20680]⟩,
  ⟨.cli 19536, 97, r###"_177 = Option::<&OrientationProbeStatistics>::map::<std::string::String, {closure@src/main.rs:794:22: 794:29}>(move _178, const ZeroSized: {closure@src/main.rs:794:22: 794:29}) -> [return: bb98, unwind unreachable];"###, .callback, [.cli 20698]⟩,
  ⟨.cli 19536, 98, r###"_176 = Option::<std::string::String>::unwrap_or_else::<{closure@src/main.rs:800:33: 800:35}>(move _177, const ZeroSized: {closure@src/main.rs:800:33: 800:35}) -> [return: bb99, unwind unreachable];"###, .callback, [.cli 20768]⟩,
  ⟨.cli 20787, 2, r###"_0 = <Verdict as PartialEq>::ne(move _7, move _8) -> [return: bb8, unwind unreachable];"###, .callback, [.pin 64098]⟩,
  ⟨.cli 20787, 4, r###"_0 = <Verdict as PartialEq>::eq(move _4, move _5) -> [return: bb8, unwind unreachable];"###, .project, [.pin 64098]⟩]

def sites : List Site := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13


def check : Bool := sites.all Site.check

theorem checked {s} (h : check = true) (inside : s ∈ sites) : s.check = true :=
  List.all_eq_true.mp h s inside

theorem closed {f : Files} {p} (ok : load f = some p) (h : check = true)
    {s} (inside : s ∈ sites) {r} (mem : r ∈ s.callees) :
    ∃ (text : String) (b : Body), r.image f = text.toUTF8 ∧
      Bound b (Artifact.rows text) ∧ b.first = r.line :=
  Site.callee ok (checked h inside) mem

end RegexRel.SourceMatch.ProcessPin.Calls
