module

public import RegexRel.MatchRelC1NfaResource

@[expose] public section

namespace RegexRel.MatchRelC1NfaResource

open RustNfaArena (Arena ArenaWF Nfa NfaWF State Resources edgeCount)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustNfaCompile (stateCost edgeCost BuildEnvelope SourceAdmissible)
open MatchRelC1ReverseSeed (stateBytes transitionBytes usizeBytes)
open RustParserAnchors (eraseAnchors)

/-- A prefix of the captured reversal tape stores a subsequence of each
completed output vector, including the vectors of duplicated labels. -/
theorem reverse_prefix_row {graph result : Nfa} {rows : Array State} (n : Nat)
    (ran : MatchSource.executeWrites (MatchSource.blankArray graph.states.length)
      ((MatchSource.flattenRows 0 graph.states).take n) = some rows)
    (finished : MatchSource.reverseArray graph = some result)
    (i : Nat) (inside : i < rows.toList.length) :
    ∃ destination ∈ result.states,
      (rows.toList[i]'inside).epsilon.Sublist destination.epsilon ∧
      (rows.toList[i]'inside).transitions.Sublist destination.transitions := by
  have size := (reverse_prefix_counts graph n ran).1
  have source : i < graph.states.length := size ▸ inside
  obtain ⟨hi, eps, labels⟩ := MatchSource.reverse_vectors finished i source
  have blank : i < (MatchSource.blankArray graph.states.length).size := by
    simpa [MatchSource.blankArray] using source
  have image := MatchSource.execute_row ran i blank
  have init : (MatchSource.blankArray graph.states.length)[i]'blank = (⟨[], []⟩ : State) := by
    simp [MatchSource.blankArray]
  rw [init] at image
  have epsPrefix : (rows.toList[i]'inside).epsilon =
      ((MatchSource.flattenRows 0 graph.states).take n).filterMap (MatchSource.epsAt i) := by
    rw [Array.getElem_toList, image, MatchSource.fold_eps]
    rfl
  have labelPrefix : (rows.toList[i]'inside).transitions =
      ((MatchSource.flattenRows 0 graph.states).take n).filterMap (MatchSource.labelsAt i) := by
    rw [Array.getElem_toList, image, MatchSource.fold_labels]
    rfl
  refine ⟨result.states[i], List.getElem_mem hi, ?_, ?_⟩
  · rw [epsPrefix, eps]
    exact List.Sublist.filterMap _ (List.take_sublist ..)
  · rw [labelPrefix, labels]
    exact List.Sublist.filterMap _ (List.take_sublist ..)

theorem all_reverse_prefix_layouts {graph : Nfa} {rs : Resources} (wf : NfaWF rs graph)
    (plan : PlanLayouts graph.states.length (edgeCount graph.states))
    (n : Nat) {rows : Array State}
    (ran : MatchSource.executeWrites (MatchSource.blankArray graph.states.length)
      ((MatchSource.flattenRows 0 graph.states).take n) = some rows) :
    ArenaLayouts rows.toList := by
  obtain ⟨result, finished, _⟩ := MatchSource.array_success wf
  have resultWF := MatchSource.reverse_valid wf finished
  apply reverse_prefix_layouts plan n ran
  intro row member edge found
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨destination, there, _, labels⟩ := reverse_prefix_row n ran finished i hi
  exact resultWF.labels destination there edge (labels.subset found)

/-- A certified execution prefix consists of successful builder primitive
calls. Logical limits can be tightened to the exact planned counts. -/
inductive BuilderPrefix (rs : Resources) : Arena → Prop where
  | start : BuilderPrefix rs []
  | state {before after : Arena} {id : Nat} :
      BuilderPrefix rs before → allocate rs before = some (id, after) → BuilderPrefix rs after
  | epsilon {before after : Arena} {source target : Nat} :
      BuilderPrefix rs before →
      appendEpsilon rs before source target = some after → BuilderPrefix rs after
  | transition {before after : Arena} {source target : Nat} {label : RustAstAdapter.CheckedSet} :
      BuilderPrefix rs before →
      appendTransition rs before source target label = some after → BuilderPrefix rs after

theorem builder_prefix_wf {rs : Resources} {arena : Arena} (trace : BuilderPrefix rs arena) :
    ArenaWF rs arena := by
  induction trace with
  | start =>
    exact ⟨by simp, by simp, by simp [edgeCount], by simp, by simp, by simp⟩
  | @state before after id _ allocated ih =>
    unfold allocate at allocated
    split at allocated
    next room =>
      have same : before ++ [RustNfaBuilderPrimitives.blank] = after :=
        congrArg Prod.snd (Option.some.inj allocated)
      exact same ▸ (RustNfaBuilderPrimitives.allocate_contract rs before ih room.1 room.2).2.1
    · cases allocated
  | @epsilon before after source target _ appended ih =>
    obtain ⟨old, read, targetValid, _, _, _⟩ := RustNfaBuilderPrimitives.epsilon_effect appended
    have room : edgeCount before < rs.edgeSlots := by
      have success := appended
      simp [appendEpsilon, read] at success
      exact success.1.2
    obtain ⟨eq, valid, _⟩ :=
      RustNfaBuilderPrimitives.epsilon_contract rs before source target old ih read targetValid room
    rw [eq] at appended
    exact Option.some.inj appended ▸ valid
  | @transition before after source target label _ appended ih =>
    cases read : RustNfaArena.readState before source with
    | none => simp [appendTransition, read] at appended
    | some old =>
      by_cases valid : target < before.length ∧ RustNfaArena.labelAdmitted label = true
      · cases empty : label.val.isEmpty with
        | true =>
          have same : before = after := by simpa [appendTransition, read, valid, empty] using appended
          exact same ▸ ih
        | false =>
          have room : edgeCount before < rs.edgeSlots := by
            have success := appended
            simp [appendTransition, read, valid, empty] at success
            exact success.1
          obtain ⟨eq, wf, _⟩ := RustNfaBuilderPrimitives.transition_contract rs before source target
            old label ih read valid.1 valid.2 empty room
          rw [eq] at appended
          exact Option.some.inj appended ▸ wf
      · simp [appendTransition, read, valid] at appended

def exactSlots (word : Nat) (expr : RustAstAdapter.Expr) : Resources :=
  ⟨stateCost word expr, edgeCost word expr, word⟩

theorem exact_slots_prefix_layouts {word : Nat} {expr : RustAstAdapter.Expr} {arena : Arena}
    (plan : PlanLayouts (stateCost word expr) (edgeCost word expr))
    (trace : BuilderPrefix (exactSlots word expr) arena) : ArenaLayouts arena := by
  have wf := builder_prefix_wf trace
  exact arena_layouts plan wf.stateSlots wf.edgeSlots wf.labels

/-- The captured compiler succeeds at exact logical counts for an accepted
configured pattern. Every certified builder prefix at those same limits
has addressable State and row reservation ceilings. -/
theorem configured_exact_builder {j : MatchConfig.Job} {c : MatchConfig.Checked}
    (size : MatchConfig.Sized j.rs.wordMax c.val) {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (room : MatchArena.Room j.rs z.expr)
    (plan : PlanLayouts (stateCost j.rs.wordMax z.expr) (edgeCost j.rs.wordMax z.expr)) :
    let rs := exactSlots j.rs.wordMax (eraseAnchors z.expr)
    (∃ graph, MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom
      rs (eraseAnchors z.expr) = some graph ∧ ArenaLayouts graph.states) ∧
    (∀ arena, BuilderPrefix rs arena → ArenaLayouts arena) := by
  let expr := eraseAnchors z.expr
  let rs := exactSlots j.rs.wordMax expr
  have fits := (MatchArena.fit_erased j.rs z.expr).mpr ((MatchArena.parsed_fit size parsed).mpr room)
  have env : BuildEnvelope rs [] expr :=
    ⟨by simp [rs, exactSlots], by simpa [rs, exactSlots] using fits.2.2.1,
      by simp [rs, exactSlots, edgeCount]⟩
  have newPlan : PlanLayouts (stateCost j.rs.wordMax expr) (edgeCost j.rs.wordMax expr) := by
    simpa only [expr, stateCost, edgeCost, MatchArena.plan_erased] using plan
  obtain ⟨graph, run, wf, _, _, _⟩ :=
    MatchRelC2Compile.linked_compile_represents rs expr fits.1 env
  exact ⟨⟨graph, run, arena_layouts newPlan wf.stateSlots wf.edgeSlots wf.labels⟩,
    fun _ trace => exact_slots_prefix_layouts newPlan trace⟩

end RegexRel.MatchRelC1NfaResource
