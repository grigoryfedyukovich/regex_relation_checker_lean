module

public import RegexRel.RustNfaStep

@[expose] public section

namespace RegexRel.RustNfaOutgoing

open RustNfaArena
open RustAstAdapter (CheckedSet)
open RustNfaSubset (Canonical)

def selectedRows (arena : Arena) : List Nat → Option (List State)
  | [] => some []
  | id :: rest => do
    let row ← readState arena id
    let tail ← selectedRows arena rest
    pure (row :: tail)

def labels (rows : List State) : List CheckedSet :=
  rows.flatMap (fun row => row.transitions.map Transition.label)

def outgoing (nfa : Nfa) (subset : List Nat) : Option (List CheckedSet) :=
  (selectedRows nfa.states subset).map labels

def product (left right : Nfa) (first second : List Nat) : Option (List CheckedSet) := do
  let leftLabels ← outgoing left first
  let rightLabels ← outgoing right second
  pure (leftLabels ++ rightLabels)

private theorem remove_skipped_row (first : State) (tail : Arena) (ids : List Nat)
    (positive : ∀ id ∈ ids, 0 < id) :
    selectedRows (first :: tail) ids = selectedRows tail (ids.map Nat.pred) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have firstPositive := positive id (by simp)
    cases id with
    | zero => omega
    | succ id =>
      have previous := ih (fun later member => positive later (List.mem_cons_of_mem _ member))
      simp [selectedRows, readState, previous]

private theorem lower_bounds (count : Nat) (ids : List Nat)
    (positive : ∀ id ∈ ids, 0 < id) (original : Canonical (count + 1) ids) :
    Canonical count (ids.map Nat.pred) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_map]
    induction ids with
    | nil => exact .nil
    | cons id rest ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp original.1
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro later member
        have basis := positive id (by simp)
        have large := head later member
        simp only [Nat.pred_eq_sub_one]
        omega
      · exact ih (fun id member => positive id (List.mem_cons_of_mem _ member))
          ⟨tail, fun id member => original.2 id (List.mem_cons_of_mem _ member)⟩
  · intro id included
    obtain ⟨prior, member, rfl⟩ := List.mem_map.mp included
    have inside := original.2 prior member
    have nonzero := positive prior member
    simp only [Nat.pred_eq_sub_one]
    omega

theorem selected_sublist (arena : Arena) (ids : List Nat)
    (canonical : Canonical arena.length ids) :
    ∃ rows, selectedRows arena ids = some rows ∧ rows.Sublist arena := by
  induction arena generalizing ids with
  | nil =>
    cases ids with
    | nil => exact ⟨[], rfl, .slnil⟩
    | cons id rest => have impossible := canonical.2 id (by simp); simp at impossible
  | cons first tail ih =>
    cases ids with
    | nil => exact ⟨[], rfl, List.nil_sublist _⟩
    | cons id rest =>
      obtain ⟨ordered, more⟩ := List.pairwise_cons.mp canonical.1
      have remaining : Canonical (tail.length + 1) rest :=
        ⟨more, fun candidate present => canonical.2 candidate (List.mem_cons_of_mem _ present)⟩
      cases id with
      | zero =>
        obtain ⟨rows, selected, subset⟩ :=
          ih _ (lower_bounds tail.length rest ordered remaining)
        have shorten := remove_skipped_row first tail rest ordered
        exact ⟨first :: rows, by simp [selectedRows, readState, shorten, selected], subset.cons_cons _⟩
      | succ id =>
        have allPositive : ∀ candidate ∈ id.succ :: rest, 0 < candidate := by
          intro candidate present
          rcases List.mem_cons.mp present with rfl | present
          · omega
          · have := ordered candidate present
            omega
        obtain ⟨rows, selected, subset⟩ :=
          ih _ (lower_bounds tail.length _ allPositive canonical)
        exact ⟨rows, (remove_skipped_row first tail _ allPositive).trans selected, subset.cons _⟩

theorem row_membership {arena : Arena} {ids : List Nat} {rows : List State}
    (selected : selectedRows arena ids = some rows) (row : State) :
    row ∈ rows ↔ ∃ id ∈ ids, readState arena id = some row := by
  induction ids generalizing rows with
  | nil => cases selected; simp
  | cons id rest ih =>
    cases found : readState arena id with
    | none => simp [selectedRows, found] at selected
    | some first =>
      cases tail : selectedRows arena rest with
      | none => simp [selectedRows, found, tail] at selected
      | some other =>
        have actual : first :: other = rows := by simpa [selectedRows, found, tail] using selected
        subst rows
        constructor
        · intro member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨id, by simp, found⟩
          · obtain ⟨origin, inRest, looked⟩ := (ih tail).mp member
            exact ⟨origin, List.mem_cons_of_mem _ inRest, looked⟩
        · rintro ⟨origin, member, looked⟩
          rcases List.mem_cons.mp member with rfl | inRest
          · exact List.mem_cons.mpr (Or.inl (Option.some.inj (looked.symm.trans found)))
          · exact List.mem_cons_of_mem _ ((ih tail).mpr ⟨origin, inRest, looked⟩)

def intervals (items : List CheckedSet) : Nat := (items.map (fun set => set.val.length)).sum

private theorem intervals_monotone {a b : List CheckedSet} (part : a.Sublist b) :
    intervals a ≤ intervals b := by
  induction part with
  | slnil => rfl
  | cons item rest ih => simp [intervals] at ih ⊢; omega
  | cons_cons item rest ih => simp [intervals] at ih ⊢; omega

private theorem labels_sublist {a b : List State} (part : a.Sublist b) :
    (labels a).Sublist (labels b) := by
  induction part with
  | slnil => exact .slnil
  | cons item rest ih =>
    simp only [labels, List.flatMap_cons] at ih ⊢
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons item rest ih =>
    simp only [labels, List.flatMap_cons] at ih ⊢
    exact List.Sublist.append (List.Sublist.refl _) ih

theorem outgoing_contract (nfa : Nfa) (subset : List Nat) (canonical : Canonical nfa.states.length subset) :
    ∃ rows, selectedRows nfa.states subset = some rows ∧ outgoing nfa subset = some (labels rows) ∧
      intervals (labels rows) ≤ intervals (labels nfa.states) ∧
      ∀ label, label ∈ labels rows ↔
        ∃ id ∈ subset, ∃ row, readState nfa.states id = some row ∧
          ∃ edge ∈ row.transitions, edge.label = label := by
  obtain ⟨rows, selected, part⟩ := selected_sublist nfa.states subset canonical
  refine ⟨rows, selected, by simp [outgoing, selected], ?_, ?_⟩
  · exact intervals_monotone (labels_sublist part)
  · intro label
    simp only [labels, List.mem_flatMap, List.mem_map, row_membership selected]
    constructor
    · rintro ⟨row, ⟨id, member, read⟩, edge, inside, rfl⟩
      exact ⟨id, member, row, read, edge, inside, rfl⟩
    · rintro ⟨id, member, row, read, edge, inside, rfl⟩
      exact ⟨row, ⟨id, member, read⟩, edge, inside, rfl⟩

theorem product_order (left right : Nfa) (first second : List Nat) (firstLabels secondLabels : List CheckedSet)
    (a : outgoing left first = some firstLabels) (b : outgoing right second = some secondLabels) :
    product left right first second = some (firstLabels ++ secondLabels) := by
  simp [product, a, b]

theorem successor_respects_outgoing {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (reserve : nfa.states.length ≤ capacity) (subset : List Nat)
    (canonical : Canonical nfa.states.length subset)
    (collected : List CheckedSet) (ran : outgoing nfa subset = some collected)
    (a b : Scalar) (agree : ∀ label ∈ collected,
      RustIntervals.test label.val a = RustIntervals.test label.val b) :
    RustNfaStep.step nfa capacity subset a = RustNfaStep.step nfa capacity subset b := by
  obtain ⟨rows, read, exactOutput, bound, member⟩ := outgoing_contract nfa subset canonical
  have same := Option.some.inj (ran.symm.trans exactOutput)
  subst collected
  have directSame (id : Nat) : RustNfaStep.direct nfa a subset id ↔ RustNfaStep.direct nfa b subset id := by
    constructor
    · rintro ⟨origin, fromSubset, row, stored, edge, available, hit, rfl⟩
      have included := (member edge.label).mpr ⟨origin, fromSubset, row, stored, edge, available, rfl⟩
      exact ⟨origin, fromSubset, row, stored, edge, available, (agree _ included).symm.trans hit, rfl⟩
    · rintro ⟨origin, fromSubset, row, stored, edge, available, hit, rfl⟩
      have included := (member edge.label).mpr ⟨origin, fromSubset, row, stored, edge, available, rfl⟩
      exact ⟨origin, fromSubset, row, stored, edge, available, (agree _ included).trans hit, rfl⟩
  let graph := (interpret nfa wf).toMathlib
  let advance := RustNfaStep.represented nfa subset
  have edges : {q | ∃ p ∈ advance, q ∈ graph.step p (some a)} =
      {q | ∃ p ∈ advance, q ∈ graph.step p (some b)} := by
    ext id
    exact ((RustNfaStep.direct_spec wf subset a id).symm.trans (directSame id.val)).trans
      (RustNfaStep.direct_spec wf subset b id)
  have sameStep : graph.stepSet advance a = graph.stepSet advance b := by
    rw [RustNfaStep.stepSet_closure, RustNfaStep.stepSet_closure, edges]
  obtain ⟨first, firstRuns, firstCanonical, firstExact⟩ :=
    RustNfaStep.step_semantic wf capacity reserve subset a canonical
  obtain ⟨second, secondRuns, secondCanonical, secondExact⟩ :=
    RustNfaStep.step_semantic wf capacity reserve subset b canonical
  have cover := firstExact.trans (sameStep.trans secondExact.symm)
  have equal : first = second := (RustNfaSubset.canonical_eq_iff_set_eq firstCanonical secondCanonical).mpr (by
    intro id
    constructor
    · intro present
      let stored : Fin nfa.states.length := ⟨id, firstCanonical.2 id present⟩
      have exactID : stored ∈ RustNfaStep.represented nfa first := present
      change stored ∈ RustNfaStep.represented nfa second
      rwa [← cover]
    · intro present
      let stored : Fin nfa.states.length := ⟨id, secondCanonical.2 id present⟩
      have exactID : stored ∈ RustNfaStep.represented nfa second := present
      change stored ∈ RustNfaStep.represented nfa first
      rwa [cover])
  rw [firstRuns, secondRuns, equal]

namespace Controls

open RustNfaStep.Controls (graph label)

theorem empty_subset : outgoing graph [] = some [] := rfl
theorem no_labels : outgoing graph [2] = some [] := rfl
theorem duplicate_labels : outgoing graph [0, 2] = some [label, label] := rfl
theorem equal_labels_both_sides : product graph graph [0] [1] = some [label, label, label] := rfl
theorem empty_left_side : product graph graph [] [1] = some [label] := rfl

end Controls

end RegexRel.RustNfaOutgoing
