module

public import RegexRel.RustNfaStep

@[expose] public section

namespace RegexRel.MatchRelC2

open RustNfaArena
open RustNfaClosure
open RustNfaSubset (Canonical)

def visitedIds (work : Worklist) : Set Nat := {id | Marked work id}

theorem allocated_bitmap (nfa : Nfa) :
    let work := initial nfa.states.length
    work.marks.length = nfa.states.length ∧ visitedIds work = ∅ ∧
      ∀ id, work.marks[id]? = some false ↔ id < nfa.states.length := by
  refine ⟨by simp [initial], ?_, ?_⟩
  · ext id
    change Marked (initial nfa.states.length) id ↔ False
    constructor
    · intro marked
      simpa [initial] using ((initial_valid nfa []).visible id).mp marked
    · exact False.elim
  · intro id
    change (List.replicate nfa.states.length false)[id]? = some false ↔ _
    simp [List.getElem?_replicate]

theorem scan_bitmap {nfa : Nfa} {seeds done : List Nat} {capacity : Nat}
    (room : nfa.states.length ≤ capacity) (targets : List Nat)
    (validTargets : ∀ id ∈ targets, id < nfa.states.length ∧ Reach nfa seeds id)
    (work : Worklist) (valid : Invariant nfa seeds done work) :
    ∃ next, scan capacity targets work = some next ∧ Invariant nfa seeds done next ∧
      visitedIds next = visitedIds work ∪ {id | id ∈ targets} := by
  induction targets generalizing work with
  | nil => exact ⟨work, rfl, valid, by simp⟩
  | cons target rest ih =>
    obtain ⟨bound, reached⟩ := validTargets target (by simp)
    obtain ⟨updated, stored, updateValid, marks⟩ := mark_contract valid room bound reached
    obtain ⟨next, ran, nextValid, exactMarks⟩ :=
      ih (fun id h => validTargets id (List.mem_cons_of_mem _ h)) updated updateValid
    refine ⟨next, by simp [scan, stored, ran], nextValid, ?_⟩
    ext id
    rw [exactMarks]
    change (Marked updated id ∨ id ∈ rest) ↔ (Marked work id ∨ id ∈ target :: rest)
    rw [marks, List.mem_cons]
    tauto

theorem mark_already_seen {work : Worklist} {capacity id : Nat} (seen : Marked work id) :
    mark capacity id work = some work := by
  simp only [Marked] at seen
  simp [mark, seen]

theorem seed_bitmap {nfa : Nfa} {capacity : Nat} (room : nfa.states.length ≤ capacity)
    (seeds : List Nat) (validSeeds : ∀ id ∈ seeds, id < nfa.states.length) :
    ∃ work, scan capacity seeds (initial nfa.states.length) = some work ∧
      Invariant nfa seeds [] work ∧ work.pending.Nodup ∧
      (∀ id, Marked work id ↔ id ∈ seeds) ∧ (∀ id, id ∈ work.pending ↔ id ∈ seeds) := by
  obtain ⟨work, ran, inv, exactMarks⟩ := scan_bitmap room seeds
    (fun id mem => ⟨validSeeds id mem, .seed mem⟩) _ (initial_valid nfa seeds)
  have marks : ∀ id, Marked work id ↔ id ∈ seeds := by
    intro id
    change id ∈ visitedIds work ↔ _
    rw [exactMarks, (allocated_bitmap nfa).2.1]
    simp
  refine ⟨work, ran, inv, by simpa using inv.unique, marks, ?_⟩
  intro id
  simpa using (inv.visible id).symm.trans (marks id)

theorem pop_ready {nfa : Nfa} {seeds done : List Nat} {work : Worklist} {id : Nat}
    {rest : List Nat} (valid : Invariant nfa seeds done work) (top : work.pending = id :: rest) :
    id < nfa.states.length ∧ Reach nfa seeds id ∧
      Invariant nfa seeds (id :: done) {work with pending := rest} := by
  have present : id ∈ work.pending ++ done := by rw [top]; simp
  have reorder : (work.pending ++ done).Perm (rest ++ id :: done) := by
    rw [top]
    exact List.perm_middle.symm
  refine ⟨valid.bounded id present, valid.sound id ((valid.visible id).mpr present), ?_⟩
  exact ⟨valid.size, reorder.nodup_iff.mp valid.unique,
    fun q h => valid.bounded q (reorder.mem_iff.mpr h),
    fun q => (valid.visible q).trans reorder.mem_iff, valid.sound⟩

theorem scan_popped_row {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    {seeds done : List Nat} {work : Worklist} {id capacity : Nat} {rest : List Nat}
    (room : nfa.states.length ≤ capacity) (valid : Invariant nfa seeds done work)
    (expanded : Expanded nfa done work) (top : work.pending = id :: rest) :
    ∃ row next, readState nfa.states id = some row ∧
      scan capacity row.epsilon {work with pending := rest} = some next ∧
      Invariant nfa seeds (id :: done) next ∧ Expanded nfa (id :: done) next ∧
      visitedIds next = visitedIds work ∪ {target | target ∈ row.epsilon} := by
  obtain ⟨bound, reached, popped⟩ := pop_ready valid top
  let row := nfa.states[id]
  have read : readState nfa.states id = some row := read_state_admitted _ _ bound
  obtain ⟨next, scanned, inv, marks⟩ := scan_bitmap room row.epsilon
    (fun target h => ⟨wf.epsilonTargets row (List.getElem_mem bound) target h,
      .step reached ⟨row, read, h⟩⟩) _ popped
  refine ⟨row, next, read, scanned, inv, ?_, marks⟩
  intro origin seen target edge
  change target ∈ visitedIds next
  rw [marks]
  rcases List.mem_cons.mp seen with rfl | previous
  · obtain ⟨stored, found, h⟩ := edge
    have same : stored = row := Option.some.inj (found.symm.trans read)
    exact Or.inr (same ▸ h)
  · exact Or.inl (expanded origin previous target edge)

def remainingPops (nfa : Nfa) (done : List Nat) : Nat :=
  nfa.states.length - done.length

theorem pop_measure_decreases {nfa : Nfa} {seeds done : List Nat} {work : Worklist}
    {id : Nat} {rest : List Nat} (valid : Invariant nfa seeds done work)
    (top : work.pending = id :: rest) :
    remainingPops nfa (id :: done) + 1 = remainingPops nfa done := by
  have within := count_bound valid
  rw [top, List.length_cons] at within
  simp only [remainingPops, List.length_cons]
  omega

theorem completed_visit_set {nfa : Nfa} {seeds done : List Nat} {work : Worklist}
    (valid : Invariant nfa seeds done work) (expanded : Expanded nfa done work)
    (empty : work.pending = []) (seeded : ∀ id ∈ seeds, Marked work id) :
    visitedIds work = {id | Reach nfa seeds id} := by
  ext id
  change Marked work id ↔ Reach nfa seeds id
  refine ⟨valid.sound id, ?_⟩
  intro reached
  induction reached with
  | seed h => exact seeded _ h
  | step earlier edge ih =>
    have prior := (valid.visible _).mp ih
    rw [empty, List.nil_append] at prior
    exact expanded _ prior _ edge

theorem enumerate_visited (nfa : Nfa) (work : Worklist)
    (size : work.marks.length = nfa.states.length) :
    let ids := RustNfaSubset.enumerateMarks work.marks
    Canonical nfa.states.length ids ∧ ids.Nodup ∧ ids.length ≤ nfa.states.length ∧
      {id | id ∈ ids} = visitedIds work := by
  obtain ⟨order, nodup, count, exactMarks⟩ := RustNfaSubset.enumerate_marks_contract work.marks
  refine ⟨size ▸ order, nodup, size ▸ count, ?_⟩
  ext id
  exact exactMarks id

theorem label_test_spec (scalar : Scalar) (edge : Transition) :
    RustNfaStep.labelMatches scalar edge = true ↔
      ∃ interval ∈ edge.label.val, interval.lo ≤ scalar.val ∧ scalar.val ≤ interval.hi := by
  simpa only [RustNfaStep.labelMatches, Interval.contains_iff] using
    RustIntervals.test_iff edge.label.val scalar edge.label.property.1 edge.label.property.2

theorem labeled_targets_exact {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (subset : List Nat)
    (inside : ∀ id ∈ subset, id < nfa.states.length) (scalar : Scalar) :
    ∃ targets, RustNfaStep.targets nfa capacity scalar subset = some targets ∧
      targets.Nodup ∧ (∀ id ∈ targets, id < nfa.states.length) ∧
      ∀ id, id ∈ targets ↔ ∃ origin ∈ subset, ∃ row, readState nfa.states origin = some row ∧
        ∃ edge ∈ row.transitions, edge.target = id ∧
          ∃ interval ∈ edge.label.val, interval.lo ≤ scalar.val ∧ scalar.val ≤ interval.hi := by
  obtain ⟨targets, found, unique, valid, exact⟩ :=
    RustNfaStep.targets_contract wf capacity room scalar subset inside
  refine ⟨targets, found, unique, valid, fun id => (exact id).trans ?_⟩
  simp only [RustNfaStep.direct, label_test_spec]
  constructor
  · rintro ⟨origin, active, row, read, edge, stored, hit, target⟩
    exact ⟨origin, active, row, read, edge, stored, target, hit⟩
  · rintro ⟨origin, active, row, read, edge, stored, target, hit⟩
    exact ⟨origin, active, row, read, edge, stored, hit, target⟩

private theorem reach_transfer {left right : Nfa} {first second : List Nat} {id : Nat}
    (seeds : ∀ q, q ∈ first → q ∈ second)
    (edges : ∀ p q, Epsilon left p q → Epsilon right p q)
    (reached : Reach left first id) : Reach right second id := by
  induction reached with
  | seed present => exact .seed (seeds _ present)
  | step prior edge ih => exact .step ih (edges _ _ edge)

theorem step_eq_of_target_sets {leftResources rightResources : Resources} {left right : Nfa}
    (leftWf : NfaWF leftResources left) (rightWf : NfaWF rightResources right)
    (size : left.states.length = right.states.length)
    (capacity : Nat) (room : left.states.length ≤ capacity) (subset : List Nat) (scalar : Scalar)
    (canonical : Canonical left.states.length subset)
    (epsilon : ∀ p q, Epsilon left p q ↔ Epsilon right p q)
    (direct : ∀ q, RustNfaStep.direct left scalar subset q ↔ RustNfaStep.direct right scalar subset q) :
    ∃ ids, RustNfaStep.step left capacity subset scalar = some ids ∧
      RustNfaStep.step right capacity subset scalar = some ids ∧ Canonical left.states.length ids := by
  obtain ⟨first, leftIds, leftMove, leftOrder, firstKnown, leftClosed⟩ :=
    RustNfaStep.step_contract leftWf capacity room subset scalar canonical
  obtain ⟨second, rightIds, rightMove, rightOrder, secondKnown, rightClosed⟩ :=
    RustNfaStep.step_contract rightWf capacity (size ▸ room) subset scalar (size ▸ canonical)
  have seeds (q : Nat) : q ∈ first ↔ q ∈ second :=
    (firstKnown q).trans ((direct q).trans (secondKnown q).symm)
  have same : leftIds = rightIds := by
    apply (RustNfaSubset.canonical_eq_iff_set_eq leftOrder (size.symm ▸ rightOrder)).mpr
    intro q
    rw [leftClosed, rightClosed]
    exact ⟨reach_transfer (fun i => (seeds i).mp) (fun p r => (epsilon p r).mp),
      reach_transfer (fun i => (seeds i).mpr) (fun p r => (epsilon p r).mpr)⟩
  exact ⟨leftIds, leftMove, same.symm ▸ rightMove, leftOrder⟩

namespace Controls

open RustNfaStep.Controls (snow snowEdge)

theorem parallel_moves :
    let first : Nfa := ⟨[⟨[], [snowEdge]⟩, ⟨[2], []⟩, ⟨[], []⟩], 0, 2⟩
    let repeated : Nfa := ⟨[⟨[], [snowEdge, snowEdge]⟩, ⟨[2, 2], []⟩, ⟨[], []⟩], 0, 2⟩
    RustNfaStep.step first 3 [0] snow = some [1, 2] ∧
      RustNfaStep.step repeated 3 [0] snow = some [1, 2] := by decide +kernel

end Controls

theorem prefix_acceptance {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (inputPrefix : List Scalar) :
    ∃ ids, RustNfaStep.runWord nfa capacity inputPrefix = some ids ∧
      Canonical nfa.states.length ids ∧
      RustNfaSubset.accepting nfa ids = some (decide (nfa.accept ∈ ids)) := by
  obtain ⟨ids, found, ordered, _⟩ := RustNfaStep.run_word_contract wf capacity room inputPrefix
  exact ⟨ids, found, ordered, RustNfaSubset.isAccepting_correct nfa ids ordered⟩

theorem accepting_empty (nfa : Nfa) : RustNfaSubset.accepting nfa [] = some false := rfl

theorem full_fold_matches (nfa : Nfa) (capacity : Nat) (word : List Scalar) :
    (RustNfaStep.runWord nfa capacity word).bind (RustNfaSubset.accepting nfa) =
      RustNfaStep.«matches» nfa capacity word := by
  simp [RustNfaStep.«matches», RustNfaStep.runWord, Option.bind_assoc,
    RustNfaStep.early_exit_preserves_result]

theorem graph_steps_refine {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) :
    let reference := (interpret nfa wf).toMathlib
    ∃ initial, RustNfaStep.startSubset nfa capacity = some initial ∧
      Canonical nfa.states.length initial ∧ RustNfaStep.represented nfa initial = reference.eval [] ∧
      (∀ subset scalar, Canonical nfa.states.length subset →
        ∃ next, RustNfaStep.step nfa capacity subset scalar = some next ∧
          Canonical nfa.states.length next ∧
          RustNfaStep.represented nfa next = reference.stepSet (RustNfaStep.represented nfa subset) scalar) ∧
      ∀ word, ∃ final answer, RustNfaStep.runFrom nfa capacity word initial = some final ∧
        Canonical nfa.states.length final ∧ RustNfaStep.represented nfa final = reference.eval word ∧
        RustNfaSubset.accepting nfa final = some answer ∧
        RustNfaStep.«matches» nfa capacity word = some answer ∧ (answer = true ↔ word ∈ reference.accepts) := by
  obtain ⟨initial, started, ordered, initialModel⟩ := RustNfaStep.start_semantic wf capacity room
  refine ⟨initial, started, ordered, initialModel, RustNfaStep.step_semantic wf capacity room, ?_⟩
  intro word
  obtain ⟨final, evaluated, canonical, reference⟩ := RustNfaStep.run_word_contract wf capacity room word
  obtain ⟨answer, matched, correct⟩ := RustNfaStep.matches_correct wf capacity room word
  have ran : RustNfaStep.runFrom nfa capacity word initial = some final := by
    simpa [RustNfaStep.runWord, started] using evaluated
  have searched := (full_fold_matches nfa capacity word).trans matched
  rw [evaluated] at searched
  exact ⟨final, answer, ran, canonical, reference, searched, matched, correct⟩

end RegexRel.MatchRelC2
