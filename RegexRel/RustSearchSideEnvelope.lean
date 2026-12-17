module

public import RegexRel.RustOwnedAutomataSourceContract

@[expose] public section

namespace RegexRel.RustSearchSideEnvelope

open RustAstAdapter RustNfaArena RustNfaCompile RustSearchMachine
open RustSearchResourceEnvelope (ActualCall arenaResources maxLabelWidth Budget reserve Reservation)
open RustSearchCallbacks (Inputs)

def pairStates (word : Nat) (left right : Expr) : Nat :=
  stateCost word left + stateCost word right

def stateCap (word : Nat) (left right : Expr) : Nat :=
  2 ^ pairStates word left right

def fanout (word : Nat) (left right : Expr) : Nat :=
  2 + 4 * (maxLabelWidth left * stateCost word left + maxLabelWidth right * stateCost word right)

def resources (word cap : Nat) (left right : Expr) : Reservation :=
  let states := pairStates word left right
  let branching := fanout word left right
  ⟨arenaResources word left right, max (maxLabelWidth left) (maxLabelWidth right), states,
    branching, cap, cap * states, cap, cap * branching, cap * (branching + 1)⟩

structure WordFits (word : Nat) (left right : Expr) : Prop where
  visited : stateCap word left right + 1 ≤ word
  transitions : stateCap word left right * fanout word left right ≤ word
  polls : stateCap word left right * (fanout word left right + 1) ≤ word

theorem word_fits_iff (word : Nat) (left right : Expr) :
    WordFits word left right ↔ stateCap word left right * (fanout word left right + 1) ≤ word := by
  refine ⟨WordFits.polls, fun polls => ⟨?_, ?_, polls⟩⟩
  · have positive : 0 < stateCap word left right := Nat.pow_pos (by decide)
    have branches : 1 ≤ fanout word left right := by unfold fanout; omega
    have work := Nat.mul_le_mul_left (stateCap word left right) branches
    simp only [Nat.mul_one] at work
    rw [Nat.mul_add, Nat.mul_one] at polls
    omega
  · exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans polls

theorem fixed_word_width_iff (wordBits : Nat) (left right : Expr) :
    WordFits (2 ^ wordBits - 1) left right ↔
      stateCap (2 ^ wordBits - 1) left right * (fanout (2 ^ wordBits - 1) left right + 1) < 2 ^ wordBits := by
  rw [word_fits_iff]
  have positive : 0 < (2 : Nat) ^ wordBits := Nat.pow_pos (by decide)
  omega

private theorem actual_call_bounds (word bytes heap : Nat) {original source : Expr}
    (width : 0 < bytes) (sort : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap original)
    (valid : SourceAdmissible word original) (call : ActualCall bytes heap original source) :
    SourceAdmissible word source ∧ stateCost word source ≤ stateCost word original ∧
      maxLabelWidth source ≤ maxLabelWidth original := by
  cases call with
  | original => exact ⟨valid, le_rfl, le_rfl⟩
  | normalized =>
    rename_i ran
    have retained := RustSearchResourceEnvelope.admissible_transforms word bytes heap original _ width sort ran valid
    exact ⟨retained.1, RustSearchResourceEnvelope.normalize_stateCost_le word bytes heap original _ width sort ran,
      retained.2.2.1⟩
  | abstract result code lookup ran =>
    have retained := (RustSearchResourceEnvelope.admissible_transforms word bytes heap original result width sort ran valid).2.2.2 code lookup
    have normalized := RustSearchResourceEnvelope.normalize_stateCost_le word bytes heap original result width sort ran
    exact ⟨retained.1, (RustSearchResourceEnvelope.abstract_stateCost_le code lookup word result).trans normalized,
      retained.2.2⟩

private theorem compile_footprint (arena : Resources) (expr : Expr) (sourceOK : SourceAdmissible arena.wordMax expr)
    (room : BuildEnvelope arena [] expr) (width : Nat) (labels : RustNfaLabelBudget.Covers width expr) :
    ∃ compiled, RustNfaBackend.compile arena expr = some compiled ∧
      compiled.nfa.states.length = stateCost arena.wordMax expr ∧
      RustNfaOutgoing.intervals (RustNfaOutgoing.labels compiled.nfa.states) ≤
        width * (2 * stateCost arena.wordMax expr) := by
  obtain ⟨nfa, built, valid, states, edges, _⟩ := from_expr_contract arena expr sourceOK room
  have checked := (checkNfa_iff arena nfa).mpr valid
  have each := RustNfaLabelBudget.from_expr_labels _ labels built
  have intervals := RustNfaLabelBudget.arena_intervals width nfa.states each
  rw [edges] at intervals
  refine ⟨⟨nfa, ⟨arena, arena.stateSlots, valid, valid.stateSlots⟩⟩,
    by simp [RustNfaBackend.compile, built, checked], states, ?_⟩
  exact intervals.trans (Nat.mul_le_mul_left _ (uniform_edge_bound _ _))

private theorem compile_call (word bytes heap : Nat) (left right : Expr) {root expr : Expr}
    (side : root = left ∨ root = right)
    (input : Inputs word bytes heap left right) (valid : SourceAdmissible word root)
    (sort : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap root)
    (call : ActualCall bytes heap root expr) :
    ∃ compiled, RustNfaBackend.compile (arenaResources word left right) expr = some compiled ∧
      compiled.nfa.states.length ≤ stateCost word root ∧
      RustNfaOutgoing.intervals (RustNfaOutgoing.labels compiled.nfa.states) ≤
        maxLabelWidth root * (2 * stateCost word root) := by
  obtain ⟨admitted, states, labelBound⟩ := actual_call_bounds word bytes heap input.elementWidth sort valid call
  obtain ⟨floor, labels⟩ := RustSearchResourceEnvelope.fits_label_budget expr
    (RustSearchResourceEnvelope.input_fits word expr admitted) (RustSearchResourceEnvelope.label_floor expr)
  have sideCap : stateCost word root ≤ (arenaResources word left right).stateSlots := by
    rcases side with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have fits : BuildEnvelope (arenaResources word left right) [] expr := by
    have count := states.trans sideCap
    have edges := (uniform_edge_bound word expr).trans (Nat.mul_le_mul_left 2 count)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [arenaResources, List.length_nil, Nat.zero_add] using count
    · simpa only [arenaResources, List.length_nil, Nat.zero_add] using count.trans input.word
    · simpa [edgeCount, arenaResources] using edges
  obtain ⟨compiled, ran, count, intervals⟩ :=
    compile_footprint (arenaResources word left right) expr admitted fits (maxLabelWidth root)
      ⟨floor.trans labelBound, fun label span h => (labels label span h).trans labelBound⟩
  exact ⟨compiled, ran, count.trans_le states,
    intervals.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 states))⟩

/-- Compiler checks and modeled forward search use each original side's
footprint. The cap and timely polls suffice for every actual transform. -/
theorem side_envelope_admits (word bytes heap deadline : Nat) (left right first second : Expr)
    (kind : ProductQuery) (budget : Budget) (clock : RustSearchExpand.ObservationSupply)
    (input : Inputs word bytes heap left right)
    (wordRoom : WordFits word left right)
    (storage : budget.admits (resources word (stateCap word left right) left right))
    (timely : ∀ i < stateCap word left right * (fanout word left right + 1), clock i < deadline)
    (callA : ActualCall bytes heap left first) (callB : ActualCall bytes heap right second) :
    ∃ a b, RustNfaBackend.compile (arenaResources word left right) first = some a ∧
      RustNfaBackend.compile (arenaResources word left right) second = some b ∧
      ∃ report, RustSearchDriver.run (query := .product kind a.nfa b.nfa) (a.side, b.side)
        (stateCap word left right) deadline clock = some report ∧ RustSearchResources.Definitive report ∧
        RustSearchDriver.StoreSafe (query := .product kind a.nfa b.nfa) (a.side, b.side) (stateCap word left right) report ∧
        report.after.generated ≤ budget.word ∧ report.after.observations ≤ budget.clockObservations := by
  obtain ⟨a, ranA, statesA, labelsA⟩ := compile_call word bytes heap left right (.inl rfl) input input.leftSource input.leftSort callA
  obtain ⟨b, ranB, statesB, labelsB⟩ := compile_call word bytes heap left right (.inr rfl) input input.rightSource input.rightSort callB
  let query := Query.product kind a.nfa b.nfa
  let profile : Profile query := (a.side, b.side)
  let cap := stateCap word left right
  have enough : RustSearchResources.keyBudget query ≤ cap :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add statesA statesB)
  have bounded : RustSearchResources.fanout query ≤ fanout word left right := by
    dsimp [query, RustSearchResources.fanout, RustSearchResources.globalIntervals, fanout]
    calc
      _ ≤ 2 + 2 * (maxLabelWidth left * (2 * stateCost word left) +
          maxLabelWidth right * (2 * stateCost word right)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add labelsA labelsB)) _
      _ = _ := by
        rw [Nat.mul_left_comm (maxLabelWidth left) 2, Nat.mul_left_comm (maxLabelWidth right) 2,
          ← Nat.mul_add, ← Nat.mul_assoc]
  have generated := Nat.mul_le_mul_left cap bounded
  have observed := Nat.mul_le_mul_left cap (Nat.add_le_add_right bounded 1)
  have arithmetic := generated.trans wordRoom.transitions
  obtain ⟨report, ran, definitive⟩ := RustSearchResources.run_complete_of_envelope
    profile cap deadline word clock enough arithmetic (fun i before => timely i (before.trans_le observed))
  have positive : 0 < cap := Nat.pow_pos (by decide)
  obtain ⟨_, work, polls, _, safe⟩ := RustSearchResources.run_resource_bounds
    profile cap deadline word clock positive arithmetic report ran
  exact ⟨a, b, ranA, ranB, report, ran, definitive, safe,
    work.trans (generated.trans storage.2.2.2.2.2.1),
    polls.trans (observed.trans storage.2.2.2.2.2.2)⟩

theorem no_larger_than_shared_max (word : Nat) (left right : Expr) :
    stateCap word left right ≤ RustOwnedAutomataSourceContract.stateCap word left right ∧
    fanout word left right ≤ (reserve word 1 left right).representativeSlots ∧
    pairStates word left right ≤ (reserve word 1 left right).closureSlots := by
  let s := max (stateCost word left) (stateCost word right)
  let w := max (maxLabelWidth left) (maxLabelWidth right)
  have states : pairStates word left right ≤ 2 * s := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have a : maxLabelWidth left * stateCost word left ≤ w * s :=
    Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have b : maxLabelWidth right * stateCost word right ≤ w * s :=
    Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨Nat.pow_le_pow_right (by decide) states, ?_, states⟩
  change fanout word left right ≤ 2 + 2 * (w * (2 * (2 * s)))
  calc
    _ ≤ 2 + 4 * (w * s + w * s) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add a b)) _
    _ = _ := by
      rw [← Nat.two_mul (w * s), Nat.mul_left_comm w 2, Nat.mul_left_comm w 2]
      omega

theorem no_larger_search_reserves (word : Nat) (left right : Expr) (budget : Budget)
    (old : budget.admits (reserve word (RustOwnedAutomataSourceContract.stateCap word left right) left right)) :
    budget.admits (resources word (stateCap word left right) left right) := by
  obtain ⟨cap, branching, closure⟩ := no_larger_than_shared_max word left right
  obtain ⟨cl, reps, queue, stored, witness, work, polls⟩ := old
  exact ⟨closure.trans cl, branching.trans reps, cap.trans queue, (Nat.mul_le_mul cap closure).trans stored,
    cap.trans witness, (Nat.mul_le_mul cap branching).trans work,
    (Nat.mul_le_mul cap (Nat.add_le_add_right branching 1)).trans polls⟩

private theorem canonical_length {count : Nat} {ids : List Nat}
    (valid : RustNfaSubset.Canonical count ids) : ids.length ≤ count := by
  have unique : ids.Nodup := List.Pairwise.imp Nat.ne_of_lt valid.1
  have included : ids ⊆ List.range count := fun id found => List.mem_range.mpr (valid.2 id found)
  simpa using unique.length_le_of_subset included

def keyCells : (query : Query) → Key query → Nat
  | .single _, key => key.length
  | .product _ _ _, (a, b) => a.length + b.length

theorem valid_key_cells (query : Query) (key : Key query) (valid : Valid query key) :
    keyCells query key ≤ stateCount query := by
  cases query with
  | single => exact canonical_length valid
  | product => exact Nat.add_le_add (canonical_length valid.1) (canonical_length valid.2)

theorem ready_storage_fits {query : Query} {profile : Profile query} {cap states : Nat}
    {after : RustSearchInit.State query} (ready : RustSearchExpand.Ready profile cap after)
    (width : stateCount query ≤ states) :
    after.store.queue.length ≤ cap ∧ after.store.visited.length ≤ cap ∧
    (∀ key ∈ after.store.visited, keyCells query key ≤ states) ∧
    after.store.visited.length * states ≤ cap * states ∧
    ∀ id < after.store.nodes.length, ∀ witness,
      RustSearchWitness.reconstruct after.store id = some witness → witness.length ≤ cap := by
  have nodes : after.store.nodes.length ≤ cap := ready.store.nodesFit
  have visited : after.store.visited.length ≤ cap := ready.counts.trans_le nodes
  refine ⟨ready.queue.trans nodes, visited, fun key member =>
    (valid_key_cells query key (ready.store.admitted key member)).trans width,
    Nat.mul_le_mul_right _ visited, ?_⟩
  intro id inRange witness reconstructed
  exact (RustSearchWitness.reconstruct_length after.store ready.parents id inRange witness reconstructed).1.trans
    (inRange.le.trans nodes)

namespace Controls

open RustNfaCompile.Controls (literalA span)

def asymmetric (n : Nat) : Expr := .repeat literalA n (some n) span

theorem asymmetric_counts (word n : Nat) :
    stateCap word (asymmetric n) literalA = 2 ^ (4 + 2 * n) ∧
      RustOwnedAutomataSourceContract.stateCap word (asymmetric n) literalA = 2 ^ (4 + 4 * n) ∧
      fanout word (asymmetric n) literalA = 18 + 8 * n := by
  simp [asymmetric, stateCap, pairStates, RustOwnedAutomataSourceContract.stateCap,
    arenaResources, fanout, stateCost, plan, literalA, maxLabelWidth, RustSearchResourceEnvelope.labelWidth,
    RustSourceCandidates.subexprs]
  omega

theorem asymmetric_cap_strict (word n : Nat) (positive : 0 < n) :
    stateCap word (asymmetric n) literalA < RustOwnedAutomataSourceContract.stateCap word (asymmetric n) literalA := by
  obtain ⟨new, old, _⟩ := asymmetric_counts word n
  rw [new, old]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem asymmetric_fanout_strict (word n : Nat) (positive : 0 < n) :
    fanout word (asymmetric n) literalA < (reserve word 1 (asymmetric n) literalA).representativeSlots := by
  rw [(asymmetric_counts word n).2.2]
  simp [reserve, arenaResources, asymmetric, stateCost, plan, literalA, maxLabelWidth,
    RustSearchResourceEnvelope.labelWidth, RustSourceCandidates.subexprs]
  omega

theorem asymmetric_word32_separation :
    WordFits (2 ^ 32 - 1) (asymmetric 9) literalA ∧
    2 ^ 32 - 1 < RustOwnedAutomataSourceContract.stateCap (2 ^ 32 - 1) (asymmetric 9) literalA := by
  rw [word_fits_iff]
  obtain ⟨new, old, branch⟩ := asymmetric_counts (2 ^ 32 - 1) 9
  rw [new, old, branch]
  decide +kernel

end Controls
end RegexRel.RustSearchSideEnvelope
