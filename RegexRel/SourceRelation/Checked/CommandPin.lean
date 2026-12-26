module

public import RegexRel.SourceMatch.Trust.CallerAdmission11
public import RegexRel.SourceMatch.Trust.SemanticAdmission12
public import RegexRel.SourceMatch.Trust.CommandExit13
public import RegexRel.SourceRelation.Checked.ReachProjection11
public import RegexRel.SourceRelation.Checked.CommandRelation
public import RegexRel.SourceRelation.Checked.CommandConfig
public import RegexRel.SourceRelation.Checked.RenderContinuation

/-!
One Fix 04 capture supplies the argument guards, configuration, both
analyzers, the post-render edits and the exit switch. Record the two
separator promotions independently, since they belong to different Rust
functions. Row numbers refer to the relocated images of this capture.
-/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def cliBoundary : List (Nat × String) := [
  ⟨24802, r###"        _0 = [const "empty", const "match", const "overlap", const "includes", const "equivalent", const "syntax", const "draw", const "help"];"###⟩,
  ⟨24990, r###"        _7 = core::str::<impl str>::starts_with::<char>(copy _8, const '-') -> [return: bb6, unwind unreachable];"###⟩,
  ⟨24994, r###"        switchInt(move _7) -> [0: bb7, otherwise: bb14];"###⟩,
  ⟨25005, r###"        _9 = core::slice::<impl [&str]>::contains(move _10, copy _12) -> [return: bb9, unwind unreachable];"###⟩,
  ⟨25013, r###"        _18 = std::ops::RangeFrom::<usize> { start: const 1_usize };"###⟩,
  ⟨25023, r###"        _14 = <std::slice::Iter<'_, std::string::String> as Iterator>::any::<{closure@src/main.rs:319:33: 319:38}>(move _15, const ZeroSized: {closure@src/main.rs:319:33: 319:38}) -> [return: bb13, unwind unreachable];"###⟩,
  ⟨25027, r###"        switchInt(move _14) -> [0: bb15, otherwise: bb14];"###⟩,
  ⟨25031, r###"        _19 = Option::<Vec<std::string::String>>::None;"###⟩,
  ⟨25049, r###"        _21 = <Cli as Parser>::try_parse_from::<&[std::string::String], &std::string::String>(copy _22) -> [return: bb18, unwind unreachable];"###⟩,
  ⟨25054, r###"        switchInt(move _29) -> [0: bb20, 1: bb19, otherwise: bb35];"###⟩,
  ⟨25063, r###"        _28 = discriminant((((_21 as Ok).0: Cli).17: std::option::Option<Command>));"###⟩,
  ⟨25064, r###"        switchInt(move _28) -> [0: bb21, 1: bb19, otherwise: bb35];"###⟩,
  ⟨25068, r###"        _27 = discriminant((((_21 as Ok).0: Cli).14: std::option::Option<DrawKindArg>));"###⟩,
  ⟨25069, r###"        switchInt(move _27) -> [0: bb22, 1: bb19, otherwise: bb35];"###⟩,
  ⟨25078, r###"        switchInt(move _20) -> [0: bb24, otherwise: bb26];"###⟩,
  ⟨25305, r###"        _4 = const expand_benchmark_file::{closure#0}::promoted[0];"###⟩,
  ⟨25306, r###"        _0 = <&std::string::String as PartialEq<&str>>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"###⟩,
  ⟨25318, r###"        _1 = const "--";"###⟩,
  ⟨25579, r###"        _17 = const rewrite_draw_option::promoted[1];"###⟩,
  ⟨25580, r###"        _15 = <&std::string::String as PartialEq<&str>>::eq(move _16, move _17) -> [return: bb6, unwind unreachable];"###⟩,
  ⟨25584, r###"        switchInt(move _15) -> [0: bb9, otherwise: bb7];"###⟩,
  ⟨25590, r###"        _21 = std::ops::RangeFrom::<usize> { start: move _22 };"###⟩,
  ⟨25595, r###"        _18 = Vec::<std::string::String>::extend_from_slice(move _19, copy _20) -> [return: bb43, unwind unreachable];"###⟩,
  ⟨25600, r###"        _23 = Ne(move _24, const 0_usize);"###⟩,
  ⟨25601, r###"        switchInt(move _23) -> [0: bb39, otherwise: bb10];"###⟩,
  ⟨25614, r###"        _26 = core::str::<impl str>::strip_prefix::<&str>(copy _27, const "--draw=") -> [return: bb13, unwind unreachable];"###⟩,
  ⟨25796, r###"        _1 = const "--";"###⟩,
  ⟨25905, r###"        _4 = expand_benchmark_file(copy _5) -> [return: bb4, unwind unreachable];"###⟩,
  ⟨25919, r###"        switchInt(move _7) -> [0: bb8, 1: bb9, otherwise: bb5];"###⟩,
  ⟨25954, r###"        _13 = rewrite_draw_option(copy _14) -> [return: bb14, unwind unreachable];"###⟩,
  ⟨25958, r###"        _3 = <Cli as Parser>::parse_from::<Vec<std::string::String>, std::string::String>(move _13) -> [return: bb31, unwind unreachable];"###⟩,
  ⟨27023, r###"        _175 = render_text(copy _176, move _177) -> [return: bb111, unwind unreachable];"###⟩,
  ⟨27045, r###"        _184 = shows_statistics(copy _185, move _186) -> [return: bb115, unwind unreachable];"###⟩,
  ⟨27049, r###"        switchInt(move _184) -> [0: bb121, otherwise: bb116];"###⟩,
  ⟨27055, r###"        _191 = render_timing_line(copy _192) -> [return: bb117, unwind unreachable];"###⟩,
  ⟨27064, r###"        _187 = std::string::String::push_str(move _188, copy _189) -> [return: bb119, unwind unreachable];"###⟩,
  ⟨27073, r###"        _193 = std::string::String::push(move _194, const '\n') -> [return: bb121, unwind unreachable];"###⟩]

def libraryBoundary : List (Nat × String) := [
  ⟨16090, r###"        _19 = const "RR_UNSUPPORTED";"###⟩,
  ⟨76553, r###"        _10 = (const "RR_BUILD_DEPTH_LIMIT", move _14);"###⟩,
  ⟨76559, r###"        _10 = (const "RR_BUILD_TIMEOUT", move _13);"###⟩,
  ⟨76565, r###"        _10 = (const "RR_BUILD_STATE_LIMIT", move _12);"###⟩,
  ⟨78114, r###"        _0 = const "automata construction reached the AST nesting limit";"###⟩,
  ⟨78119, r###"        _0 = const "automata construction reached the configured timeout";"###⟩,
  ⟨78124, r###"        _0 = const "automata construction reached the NFA state limit";"###⟩]

structure Certificate (pin : Canonical.Capture) where
  relation : Relation42.Certificate pin
  callers : CallerAdmission11.Image (Artifact.rows pin.mir)
  semantic : SemanticAdmission12.Image (Artifact.rows pin.mir)
  routes : Reach11.Image pin.mir relation.command.trace.cli
  additional : PublicPin.checkImage pin.files.builtin.publicFiles.nfa.mir Reach.supplements = true
  startup : StartupRoute.Program pin.mir relation.command.trace.cli
  json : RenderContinuation.Image pin.mir relation.command.trace.cli
  json04 : json.code = RenderContinuation.canonical04
  cliSites : ClockSites.fixed (Artifact.rows relation.command.trace.cli).toArray cliBoundary = true
  libSites : ClockSites.fixed (Artifact.rows pin.mir).toArray libraryBoundary = true
  exitSemantic : CommandExit13.Image (Artifact.rows relation.command.trace.cli)

variable {pin : Canonical.Capture}

def Certificate.matcher (c : Certificate pin) : Match42.Certificate pin.files.builtin.publicFiles :=
  ⟨c.relation.frontend.live,c.additional⟩

/-- Reuse the online parser selected by Match's actual allocation trace. -/
def Certificate.atomImage (c : Certificate pin) :=
  ParserClassAllocation.classImage c.matcher.live.parser.parser.base

def Certificate.cursor (c : Certificate pin) :=
  c.atomImage.base.base.norm.classes.sh.esc.cls.cursor

def extend (r : Relation42.Certificate pin) : Option (Certificate pin) := do
  let cli := r.command.trace.cli
  let callers ← CallerAdmission11.load (Artifact.rows pin.mir)
  let semantic ← SemanticAdmission12.load (Artifact.rows pin.mir)
  let exitSemantic ← CommandExit13.load (Artifact.rows cli)
  let routes ← Reach11.decode pin.mir cli
  let start ← StartupRoute.decode pin.mir cli
  let json ← RenderContinuation.decode pin.mir cli
  if h : PublicPin.checkImage pin.files.builtin.publicFiles.nfa.mir Reach.supplements = true then
    if shape : json.code = RenderContinuation.canonical04 then
      if fixed : ClockSites.fixed (Artifact.rows cli).toArray cliBoundary = true then
        if lib : ClockSites.fixed (Artifact.rows pin.mir).toArray libraryBoundary = true then
          return ⟨r,callers,semantic,routes,h,start,json,shape,fixed,lib,exitSemantic⟩
        else none
      else none
    else none
  else none

def certify (pin : Canonical.Capture) : Option (Certificate pin) :=
  GuardAdmission10.enter Fix04.PublicPin.pinBodies fun _ =>
    CallerAdmission11.enter Fix04.PublicPin.pinBodies fun _ =>
      SemanticAdmission12.enter Fix04.PublicPin.pinBodies fun _ =>
        (Relation42.certify pin).bind extend

theorem certify_iff {c : Certificate pin} :
    certify pin = some c ↔
    ∃ r, Relation42.certify pin = some r ∧ extend r = some c := by
  unfold certify GuardAdmission10.enter
  rw [dite_eq_left c.matcher.live.guards.build.semantic]
  unfold CallerAdmission11.enter
  rw [ite_eq_left c.callers.admitted]
  unfold SemanticAdmission12.enter
  rw [ite_eq_left c.semantic.admitted]
  exact Option.bind_eq_some_iff

theorem capture (c : Certificate pin) :
    Fix04.ProcessPin.load pin.files = some pin.lookup ∧
    pin.files.builtin.publicFiles.nfa.mir = pin.mir.toUTF8 ∧
    pin.files.builtin.publicFiles.cli = c.relation.command.trace.cli.toUTF8 ∧
    c.matcher.live = c.relation.frontend.live ∧
    Match42.Coverage pin.files.builtin.publicFiles := by
  obtain ⟨loaded,lib,cli⟩ := Relation42.loaded c.relation
  exact ⟨loaded,lib,cli,rfl,Match42.coverage c.matcher⟩

theorem cli_site (c : Certificate pin) {i : Nat} {line : String} (site : (i,line) ∈ cliBoundary) :
    (Artifact.rows c.relation.command.trace.cli).toArray[i-1]? = some line :=
  ClockSites.fixed_exact c.cliSites site

theorem library_site (c : Certificate pin) {i : Nat} {line : String} (site : (i,line) ∈ libraryBoundary) :
    (Artifact.rows pin.mir).toArray[i-1]? = some line :=
  ClockSites.fixed_exact c.libSites site

theorem separator_sites (c : Certificate pin) :
    let a := (Artifact.rows c.relation.command.trace.cli).toArray
    a[25318-1]? = some r#"        _1 = const "--";"# ∧
    a[25796-1]? = some r#"        _1 = const "--";"# := by
  exact ⟨cli_site c (by decide +kernel),cli_site c (by decide +kernel)⟩

end RegexRel.SourceRelation.Checked.Command42
