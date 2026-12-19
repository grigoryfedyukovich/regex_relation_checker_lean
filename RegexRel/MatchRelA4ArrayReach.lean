module

public import RegexRel.MatchRelA4AcceptArrays
public import RegexRel.MatchArena
public import RegexRel.RustNfaMatch

@[expose] public section
namespace RegexRel.MatchRelA4ArrayReach

open RustNfaArena (Nfa NfaWF Resources)
open RustNfaSubset (Canonical)
open RustNfaClosure (Reach)
open MatchRelA4AcceptArrays (methods accept_membership)
open MatchOrient (Mode send)
open RustPublicParsedMatch (sourceWord)

theorem vector_fits {count : Nat} {ids : List Nat} (distinct : ids.Nodup)
    (inside : ∀ id ∈ ids, id < count) : ids.length ≤ count := by
  have setBound : ids.toFinset ⊆ Finset.range count := by
    intro id member
    exact Finset.mem_range.mpr (inside id (List.mem_toFinset.mp member))
  have size := Finset.card_le_card setBound
  rwa [List.toFinset_card_of_nodup distinct, Finset.card_range] at size

theorem start_total {rs : Resources} {g : Nfa} (wf : NfaWF rs g) :
    ∃ ids, methods.start g rs.stateSlots = some ids ∧ Canonical g.states.length ids ∧
      ids.length ≤ g.states.length ∧ ∀ id, id ∈ ids ↔ Reach g [g.start] id := by
  obtain ⟨ids, ran, canonical, reaches⟩ := RustNfaStep.startSubset_contract wf rs.stateSlots wf.stateSlots
  refine ⟨ids, ?_, canonical, vector_fits (canonical.1.imp Nat.ne_of_lt) canonical.2, reaches⟩
  rw [MatchRelA4AcceptArrays.methods_eq, MatchRelA4StepArrays.methods_exact, MatchRelA4Linked.linked_start, ran]

/-- The step first builds a concrete target array with in-range distinct
    IDs in traversal order, and returns canonical ascending closure IDs. -/
theorem step_total {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (subset : List Nat) (canonical : Canonical g.states.length subset) (scalar : Scalar) :
    ∃ seeds ids,
      MatchRelA4StepArrays.targets MatchRelA4StepCaptured.captured MatchRelA4StepRefine.lookup
        g rs.stateSlots subset scalar = some seeds ∧
      seeds.Nodup ∧ seeds.length ≤ g.states.length ∧ (∀ id ∈ seeds, id < g.states.length) ∧
      (∀ id, id ∈ seeds ↔ RustNfaStep.direct g scalar subset id) ∧
      methods.advance g rs.stateSlots subset scalar = some ids ∧ Canonical g.states.length ids ∧
      ids.length ≤ g.states.length ∧ ∀ id, id ∈ ids ↔ Reach g seeds id := by
  obtain ⟨seeds, chosen, distinct, inside, direct⟩ :=
    RustNfaStep.targets_contract wf rs.stateSlots wf.stateSlots scalar subset canonical.2
  obtain ⟨ids, closed, ordered, unique, width, reached⟩ :=
    RustNfaSubset.closure_canonical rs g wf rs.stateSlots wf.stateSlots seeds inside
  refine ⟨seeds, ids, ?_, distinct, vector_fits distinct inside, inside, direct, ?_, ordered, width, reached⟩
  · rw [MatchRelA4StepArrays.targets_exact, MatchRelA4StepRefine.translated_targets, chosen]
  · rw [MatchRelA4AcceptArrays.methods_eq, MatchRelA4StepArrays.methods_exact, MatchRelA4Linked.linked_advance]
    simp [RustNfaStep.step, chosen, closed]

/-- Every reached subset in either orientation is within the stored arena
    and discharges the acceptance guard. Nothing about successful execution
    of a concrete timed call is used as a premise. -/
theorem oriented_prefix_bounds {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (mode : Mode) (subject : String) (machine : rs.wordMax < 2^64) :
    let graph := MatchArena.routedGraph g mode
    let word := sourceWord (send mode subject)
    ∃ start states, methods.start graph rs.stateSlots = some start ∧
      RustNfaMatch.prefixStates graph rs.stateSlots word start = some states ∧
      states.length = subject.length + 1 ∧
      ∀ ids ∈ states, Canonical graph.states.length ids ∧ ids.length < 2^64 ∧
        methods.accept graph ids = some (decide (graph.accept ∈ ids)) := by
  let graph := MatchArena.routedGraph g mode
  have routed : NfaWF rs graph := by
    cases mode with
    | auto | forward => exact wf
    | reversed => exact MatchArena.mirror_wf wf
  obtain ⟨start, ran, ordering, _, _⟩ := start_total routed
  obtain ⟨states, walked, trace, ordered⟩ := RustNfaMatch.checked_prefix_states routed routed.stateSlots ordering
    (word := sourceWord (send mode subject))
  refine ⟨start, states, ran, walked, ?_, ?_⟩
  · rw [RustNfaMatch.route_count trace, MatchOrient.send_length]
  · intro ids visited
    have canonical := ordered ids visited
    have fit := ((vector_fits (canonical.1.imp Nat.ne_of_lt) canonical.2).trans routed.wordBound).trans_lt machine
    exact ⟨canonical, fit, accept_membership graph ids canonical⟩

end RegexRel.MatchRelA4ArrayReach
