module

public import RegexRel.MatchRelC2BuilderTraceRefine

@[expose] public section

namespace RegexRel.MatchRelC2Compile.Trace

open RustNfaArena (Arena State Resources Nfa edgeCount readState labelAdmitted)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustNfaCompile (stateCost edgeCost)
open RustParserAnchors (eraseAnchors)
open MatchRelC1NfaResource (ArenaLayouts PlanLayouts arena_layouts builder_prefix_wf)
open RustAstAdapter (Expr)

private theorem state_effect {rs : Resources} {before after : Arena} {id : Nat}
    (ran : allocate rs before = some (id, after)) :
    after.length = before.length + 1 ∧ edgeCount after = edgeCount before := by
  unfold allocate at ran
  split at ran
  · have same : before ++ [RustNfaBuilderPrimitives.blank] = after :=
      congrArg Prod.snd (Option.some.inj ran)
    rw [← same]
    constructor
    · simp
    · simp [edgeCount, RustNfaBuilderPrimitives.blank]
  · cases ran

private theorem transition_effect {rs : Resources} {before after : Arena} {source target : Nat}
    {label : RustAstAdapter.CheckedSet}
    (ran : appendTransition rs before source target label = some after) :
    after.length = before.length ∧ edgeCount before ≤ edgeCount after := by
  cases stored : readState before source with
  | none => simp [appendTransition, stored] at ran
  | some row =>
    by_cases valid : target < before.length ∧ labelAdmitted label = true
    · cases empty : label.val.isEmpty with
      | true =>
        have eq : before = after := by simpa [appendTransition, stored, valid, empty] using ran
        rw [← eq]
        exact ⟨rfl, Nat.le_refl _⟩
      | false =>
        have good : source < before.length :=
          List.getElem?_eq_some_iff.mp stored |>.choose
        have ranShape :
            before.set source {row with transitions := row.transitions ++ [⟨label, target⟩]} = after :=
          (by simpa [appendTransition, stored, valid, empty] using ran :
            edgeCount before < rs.edgeSlots ∧
              before.set source {row with transitions := row.transitions ++ [⟨label, target⟩]} = after).2
        have found : before[source] = row := Option.some.inj
          ((List.getElem?_eq_getElem good).symm.trans stored)
        have changed : after = before.set source (MatchSource.push (.labeled source target label) before[source]) := by
          rw [← ranShape, found]
          rfl
        rw [changed, List.length_set, MatchSource.set_count _ _ good]
        exact ⟨rfl, Nat.le_succ _⟩
    · simp [appendTransition, stored, valid] at ran

/-- All intermediate lengths and total edge counts are bounded by the
successful result. Therefore the compiler may keep its original configured
budgets even when the layout argument uses exact plan counts. -/
theorem History.snapshot_counts {rs : Resources} {arena : Arena} (h : History rs arena) :
    ∀ snapshot ∈ h.snapshots, snapshot.length ≤ arena.length ∧ edgeCount snapshot ≤ edgeCount arena := by
  induction h with
  | start =>
    intro snapshot present
    rcases List.mem_singleton.mp present with rfl
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | state prior id ran ih =>
    intro snapshot present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨beforeLength, beforeCost⟩ := ih _ earlier
      obtain ⟨afterLength, afterCost⟩ := state_effect ran
      omega
  | epsilon prior source target ran ih =>
    intro snapshot present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨beforeLength, beforeCost⟩ := ih _ earlier
      obtain ⟨_, _, _, _, afterLength, afterCost⟩ := RustNfaBuilderPrimitives.epsilon_effect ran
      omega
  | transition prior source target label ran ih =>
    intro snapshot present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨beforeLength, beforeCost⟩ := ih _ earlier
      obtain ⟨afterLength, afterCost⟩ := transition_effect ran
      omega

theorem History.snapshot_layouts {rs : Resources} {arena : Arena} (h : History rs arena)
    (plan : PlanLayouts arena.length (edgeCount arena)) :
    ∀ snapshot ∈ h.snapshots, ArenaLayouts snapshot := by
  intro snapshot present
  obtain ⟨states, edges⟩ := h.snapshot_counts snapshot present
  exact arena_layouts plan states edges (builder_prefix_wf (h.certifies_snapshots _ present)).labels

theorem captured_build_history {rs : Resources} {expr : Expr} {graph : Nfa}
    (ran : pinnedRoot.execute pinnedBuilder.buildFrom rs expr = some graph) :
    ∃ finished : Fragment rs, buildFrom pinnedBuilder rs (.initial rs) expr = some finished ∧
      finished.graph = graph := by
  rw [← pinned_root_erases] at ran
  exact Option.map_eq_some_iff.mp ran

theorem captured_build_layouts {rs : Resources} {expr : Expr} {graph : Nfa}
    (ran : pinnedRoot.execute pinnedBuilder.buildFrom rs expr = some graph)
    (layout : PlanLayouts graph.states.length (edgeCount graph.states)) :
    ∃ finished : Fragment rs, buildFrom pinnedBuilder rs (.initial rs) expr = some finished ∧
      finished.graph = graph ∧
      ∀ snapshot ∈ finished.storage.history.snapshots, ArenaLayouts snapshot := by
  obtain ⟨finished, traced, eq⟩ := captured_build_history ran
  refine ⟨finished, traced, eq, finished.storage.history.snapshot_layouts ?_⟩
  rw [← eq] at layout
  exact layout

/-- The configured parser and actual captured recursive compiler produce a
trace whose every intermediate vector extent is numerically addressable
under the declared reservation ceilings. -/
theorem configured_build_layouts {j : MatchConfig.Job} {c : MatchConfig.Checked}
    (size : MatchConfig.Sized j.rs.wordMax c.val) {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (room : MatchArena.Room j.rs z.expr)
    (plan : PlanLayouts (stateCost j.rs.wordMax z.expr) (edgeCost j.rs.wordMax z.expr)) :
    ∃ (graph : Nfa) (finished : Fragment j.rs),
      pinnedRoot.execute pinnedBuilder.buildFrom j.rs (eraseAnchors z.expr) = some graph ∧
      buildFrom pinnedBuilder j.rs (.initial j.rs) (eraseAnchors z.expr) = some finished ∧
      finished.graph = graph ∧
      ∀ snapshot ∈ finished.storage.history.snapshots, ArenaLayouts snapshot := by
  have fits := (MatchArena.fit_erased j.rs z.expr).mpr ((MatchArena.parsed_fit size parsed).mpr room)
  obtain ⟨admitted, envelope⟩ := (MatchArena.preflight ..).mp fits
  obtain ⟨graph, ran, wf, states, edges, _⟩ :=
    linked_compile_represents j.rs (eraseAnchors z.expr) admitted envelope
  have precise : PlanLayouts graph.states.length (edgeCount graph.states) := by
    rw [states, edges]
    simpa only [stateCost, edgeCost, MatchArena.plan_erased] using plan
  obtain ⟨finished, traced, eq, bounds⟩ := captured_build_layouts ran precise
  exact ⟨graph, finished, ran, traced, eq, bounds⟩

end RegexRel.MatchRelC2Compile.Trace
