module

public import RegexRel.SourceMatch.BuildRun
public import RegexRel.SourceMatch.BuildBudget

/-!
# Source construction on an admitted parser result

The parser's own tree, including anchors, is sent into the captured
Builder. A successful invocation moves the final state vector, start
and accept into the graph. The logical and numeric resource conditions
here are separate from runtime allocation and stack availability.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustNfaArena (Nfa Resources ArenaWF NfaWF edgeCount interpret)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost plan)
open MatchRelC1NfaResource (ArenaLayouts PlanLayouts FitsLayout builder_prefix_wf)
open MatchRelC1ReverseSeed (intervalBytes)
open MatchRelC2Compile
open MatchRelG3RawNfa (NativeConfig native_parse_sound native_room)

namespace Build

/-- The value trace and the mutable vector replay agree for all locally
valid singleton box addresses. Prefix obligations cover the arena even
while a fragment is still being built. -/
structure Evidence (rs : Resources) (pattern : String) (tree : Parsed) (g : Nfa) : Prop where
  states : g.states.length = stateCost rs.wordMax tree.expr
  edges : edgeCount g.states = edgeCost rs.wordMax tree.expr
  stack : ∀ child frames, Active tree.expr child frames → frames ≤ pattern.toList.length + 2
  repeatCounters : ∀ body lo upper span frames,
    Active tree.expr (.repeat body lo upper span) frames →
    RangeSafe 0 lo ∧ ∀ hi, upper = some hi → RangeSafe lo hi
  traced : ∃ finished : Trace.Fragment rs,
    (∀ box, invoke box (plan rs.wordMax tree.expr).depth rs (.initial rs) tree.expr = some finished) ∧
    finished.graph = g ∧ replay (writes finished.storage.history) = some (pack g.states) ∧
    (∀ snapshot ∈ finished.storage.history.snapshots, ArenaWF rs snapshot ∧ ArenaLayouts snapshot) ∧
    ∀ a b label, Write.transition a b label ∈ writes finished.storage.history →
      RustNfaArena.labelAdmitted label = true ∧ FitsLayout intervalBytes label.val.length

theorem evidence {rs : Resources} {cfg : NativeConfig} {pattern : String} {tree : Parsed} {g : Nfa}
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (ran : pinnedRoot.execute pinnedBuilder.buildFrom rs tree.expr = some g)
    (states : g.states.length = stateCost rs.wordMax tree.expr)
    (edges : edgeCount g.states = edgeCost rs.wordMax tree.expr)
    (layout : PlanLayouts g.states.length (edgeCount g.states)) :
    Evidence rs pattern tree g := by
  obtain ⟨finished, traced, eq, snapshots⟩ := Trace.captured_build_layouts ran layout
  have accepted := (native_parse_sound cfg pattern tree parsed).1
  refine ⟨states, edges, fun _ _ path => stack_bound parsed accepted path,
    fun _ _ _ _ _ path => repeat_ranges accepted path,
    finished, ?_, eq, ?_, ?_, fun _ _ _ => clone_layout finished.storage.history⟩
  · intro box
    rw [invoke_eq]
    exact traced
  · rw [← eq]
    exact replay_exact finished.storage.history
  · intro arena present
    exact ⟨builder_prefix_wf (finished.storage.history.certifies_snapshots _ present),
      snapshots _ present⟩

end Build

/-- The graph is produced with exactly the planned counts. Its language
is the language of the input pattern under the supplied raw policy. -/
theorem from_expr_source_graph {rs : Resources} {cfg : NativeConfig} {pattern : String}
    {tree : Parsed} (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) (space : Build.Space rs tree) :
    ∃ g, Build.run rs tree = some g ∧ ∃ wf : NfaWF rs g,
      PlanLayouts g.states.length (edgeCount g.states) ∧
      (interpret g wf).toMathlib.accepts = RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList ∧
      Build.Evidence rs pattern tree g := by
  have fits := native_room rs cfg pattern machine parsed space.1
  obtain ⟨accepted, envelope⟩ := (MatchArena.preflight ..).mp fits
  obtain ⟨g, ran, wf, states, edges, _⟩ :=
    linked_compile_represents rs tree.expr accepted envelope
  have compiled := (linked_compile_exact rs tree.expr).symm.trans ran
  have layout : PlanLayouts g.states.length (edgeCount g.states) := by
    rw [states, edges]
    exact space.2
  exact ⟨g, (Build.fromExpr_eq ..).trans compiled, wf, layout,
    (MatchArena.coherent compiled).sameLanguage.trans (native_parse_sound cfg pattern tree parsed).2,
    Build.evidence (cfg := cfg) parsed ran states edges layout⟩

end RegexRel.SourceMatch
