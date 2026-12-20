module

public import RegexRel.SourceMatch.ArgvEvents
public import RegexRel.SourceMatch.ProcessPin

/-!
# Entry block projection

The full printed functions are checked by ProcessPin. These additional
projections expose the particular terminators for the ordinary path. The
meaning assigned to these operations, including calls hidden in library
code and the lowering of Rust to printed MIR, is a frontend contract.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Argv

open PublicPin (Body Bound)
open MatchRelG3CliEndpoint (Input Format)

/-- Extract named MIR sites without searching for similar instructions. -/
def sites (body : Body) (expected : List (Nat × String)) : Bool :=
  expected.all fun (index, text) =>
    (body.blocks[index]?.map PublicPin.Block.terminator) == some text

theorem sites_iff {body : Body} {expected : List (Nat × String)} :
    sites body expected = true ↔ ∀ index text, (index, text) ∈ expected →
      (body.blocks[index]?.map PublicPin.Block.terminator) = some text := by
  simp [sites, List.all_eq_true]

def mainSites : List (Nat × String) := [
  (0, r###"_2 = args() -> [return: bb1, unwind unreachable];"###),
  (1, r###"_1 = <std::env::Args as Iterator>::collect::<Vec<std::string::String>>(move _2) -> [return: bb2, unwind unreachable];"###),
  (3, r###"_3 = rewrite_draw_option(copy _4) -> [return: bb4, unwind unreachable];"###),
  (5, r###"_7 = expand_benchmark_file(copy _8) -> [return: bb6, unwind unreachable];"###),
  (6, r###"switchInt(move _11) -> [0: bb8, 1: bb9, otherwise: bb7];"###),
  (8, r###"switchInt(move _10) -> [0: bb10, 1: bb11, otherwise: bb7];"###),
  (10, r###"_6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];"###),
  (30, r###"switchInt(move _39) -> [0: bb15, 1: bb15, otherwise: bb7];"###),
  (15, r###"_23 = run(move _24) -> [return: bb16, unwind unreachable];"###)]

def drawSites : List (Nat × String) := [
  (0, r###"assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", move _4, const 1_usize) -> [success: bb1, unwind unreachable];"###),
  (1, r###"_2 = Vec::<std::string::String>::with_capacity(move _3) -> [return: bb2, unwind unreachable];"###),
  (2, r###"goto -> bb3;"###),
  (3, r###"switchInt(move _8) -> [0: bb38, otherwise: bb4];"###),
  (4, r###"assert(move _14, "index out of bounds: the length is {} but the index is {}", move _13, copy _12) -> [success: bb5, unwind unreachable];"###),
  (5, r###"switchInt(move _15) -> [0: bb6, otherwise: bb34];"###),
  (7, r###"_16 = core::str::<impl str>::strip_prefix::<&str>(copy _17, const "--draw=") -> [return: bb8, unwind unreachable];"###),
  (8, r###"switchInt(move _18) -> [1: bb9, 0: bb17, otherwise: bb39];"###),
  (17, r###"_29 = <&std::string::String as PartialEq<&str>>::eq(move _30, move _31) -> [return: bb18, unwind unreachable];"###),
  (18, r###"switchInt(move _29) -> [0: bb34, otherwise: bb19];"###),
  (34, r###"_61 = <std::string::String as Clone>::clone(copy _11) -> [return: bb35, unwind unreachable];"###),
  (35, r###"_59 = Vec::<std::string::String>::push(move _60, move _61) -> [return: bb36, unwind unreachable];"###),
  (36, r###"assert(!move (_62.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _6, const 1_usize) -> [success: bb37, unwind unreachable];"###),
  (37, r###"goto -> bb3;"###),
  (38, r###"return;"###)]

def benchmarkSites : List (Nat × String) := [
  (0, r###"switchInt(move _2) -> [0: bb2, otherwise: bb1];"###),
  (1, r###"goto -> bb45;"###),
  (2, r###"_6 = core::slice::<impl [std::string::String]>::last(copy _1) -> [return: bb3, unwind unreachable];"###),
  (3, r###"_5 = Option::<&std::string::String>::unwrap(move _6) -> [return: bb4, unwind unreachable];"###),
  (5, r###"_7 = core::slice::<impl [&str]>::contains(move _8, copy _10) -> [return: bb6, unwind unreachable];"###),
  (6, r###"switchInt(move _7) -> [0: bb8, otherwise: bb7];"###),
  (7, r###"goto -> bb45;"###),
  (9, r###"_13 = Path::is_file(copy _14) -> [return: bb10, unwind unreachable];"###),
  (10, r###"switchInt(move _13) -> [0: bb12, otherwise: bb11];"###),
  (11, r###"_19 = std::fs::read_to_string::<&std::string::String>(copy _5) -> [return: bb13, unwind unreachable];"###),
  (12, r###"goto -> bb45;"###)]

def startupSites : List (Nat × String) := [
  (1, r###"_5 = load_config(move _6) -> [return: bb2, unwind unreachable];"###),
  (6, r###"_11 = apply_overrides(copy _12, copy _13) -> [return: bb8, unwind unreachable];"###),
  (8, r###"_16 = Config::validate(move _17) -> [return: bb9, unwind unreachable];"###),
  (12, r###"switchInt(move _21) -> [0: bb23, otherwise: bb14];"###),
  (14, r###"_25 = toml::to_string_pretty::<Config>(copy _26) -> [return: bb15, unwind unreachable];"###),
  (21, r###"_30 = std::io::_print(move _31) -> [return: bb22, unwind unreachable];"###)]

def loadSites : List (Nat × String) := [
  (0, r###"switchInt(move _2) -> [1: bb1, 0: bb2, otherwise: bb9];"###),
  (1, r###"_0 = Config::load_raw(copy _3) -> [return: bb8, unwind unreachable];"###),
  (2, r###"_4 = Path::new::<str>(move _5) -> [return: bb3, unwind unreachable];"###),
  (3, r###"_6 = Path::is_file(copy _4) -> [return: bb4, unwind unreachable];"###),
  (4, r###"switchInt(move _6) -> [0: bb6, otherwise: bb5];"###),
  (5, r###"_0 = Config::load_raw(copy _4) -> [return: bb8, unwind unreachable];"###),
  (6, r###"_7 = <Config as Default>::default() -> [return: bb7, unwind unreachable];"###)]

def Checked (f : ProcessPin.Files) (body : Body) (expected : List (Nat × String)) : Prop :=
  (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧ Bound body (Artifact.rows text)) ∧
  ∀ index text, (index, text) ∈ expected →
    (body.blocks[index]?.map PublicPin.Block.terminator) = some text

structure Projection (f : ProcessPin.Files) : Prop where
  main : Checked f PublicPin.cli16388 mainSites
  draw : Checked f ProcessPin.cli15689 drawSites
  benchmark : Checked f ProcessPin.cli15191 benchmarkSites
  startup : Checked f PublicPin.cli16620 startupSites
  load : Checked f PublicPin.cli18639 loadSites
  reservedNames : ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
    Bound ProcessPin.cli15152 (Artifact.rows text)

theorem projection {f : ProcessPin.Files} {p} (pin : ProcessPin.load f = some p) : Projection f :=
  ⟨⟨ProcessPin.main_bound pin, sites_iff.mp rfl⟩,
   ⟨ProcessPin.rewrite_bound pin, sites_iff.mp rfl⟩,
   ⟨ProcessPin.expand_bound pin, sites_iff.mp rfl⟩,
   ⟨ProcessPin.run_bound pin, sites_iff.mp rfl⟩,
   ⟨ProcessPin.config_bound pin, sites_iff.mp rfl⟩,
   ProcessPin.reserved_bound pin⟩

/-- At the ith ordinary iteration the output vector contains exactly the
first i arguments. Both conditional branches into draw handling fail, the
clone is in bounds, and bb36 can increment without wrapping. -/
def SafeCopy (args : List String) : Prop :=
  args.length + 1 < 2^64 ∧
  ∀ i, i < args.length → ∃ a,
    args[i]? = some a ∧ "--draw=".toList.isPrefixOf a.toList = false ∧
    a ≠ "--draw" ∧ args.take i ++ [a] = args.take (i + 1) ∧
    i + 1 ≤ args.length + 1 ∧ i + 1 < 2^64

theorem copy_safe {args : List String} (native : Native args) (plain : Plain args) :
    SafeCopy args := by
  have capacity := native.vector
  refine ⟨by omega, ?_⟩
  intro i h
  obtain ⟨prefixTest, exactTest⟩ := plain args[i] (List.getElem_mem h)
  exact ⟨args[i], List.getElem?_eq_getElem h, prefixTest, exactTest,
    (List.take_succ_eq_append_getElem h).symm, by omega, by omega⟩

theorem pinned_entry {f : ProcessPin.Files} {p} (pin : ProcessPin.load f = some p)
    {svc : Services} {args : List String} {input : Input} (h : Ordinary svc args input)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    Projection f ∧ SafeCopy args ∧ rewrite args = args ∧
    observe svc args = some (.matched input.options input.pattern input.subject) ∧
    decode svc args = some input ∧
    trace svc args fs fmt = entry svc args ++ (configEvents input fs fmt ++ renderEvents input fs) ∧
    startup svc args fs fmt = some (Config.startup input fs fmt) :=
  ⟨projection pin, copy_safe h.native h.plain, rewrite_plain h.plain,
    (observe_plain h.plain h.keep).trans (congrArg some h.clap),
    decode_exact h, trace_exact h fs fmt, startup_exact h fs fmt⟩

end RegexRel.SourceMatch.Argv
