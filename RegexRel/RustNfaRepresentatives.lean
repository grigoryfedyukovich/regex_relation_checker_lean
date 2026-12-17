module

public import RegexRel.RustNfaOutgoing
public import RegexRel.RustDebugFullNormalize

@[expose] public section

namespace RegexRel.RustNfaRepresentatives

open RustAstAdapter (CheckedSet)
open RustNfaArena
open RustNfaSubset (Canonical)
open RustNormalization (dedupAdjacent dedupTail dedupTail_subset)

def raw (labels : List CheckedSet) : List Nat :=
  RustIntervals.rawBoundaries (labels.map Subtype.val)

def insertBoundary (n : Nat) : List Nat → List Nat
  | [] => [n]
  | first :: tail => if n ≤ first then n :: first :: tail else first :: insertBoundary n tail

def sortBoundaries : List Nat → List Nat
  | [] => []
  | first :: tail => insertBoundary first (sortBoundaries tail)

private theorem insert_perm (n : Nat) (items : List Nat) :
    (insertBoundary n items).Perm (n :: items) := by
  induction items with
  | nil => exact .refl _
  | cons first tail ih =>
    by_cases earliest : n ≤ first
    · simp [insertBoundary, earliest]
    · simpa [insertBoundary, earliest] using (ih.cons first).trans (List.Perm.swap n first tail)

private theorem sort_perm (items : List Nat) : (sortBoundaries items).Perm items := by
  induction items with
  | nil => exact .refl _
  | cons first tail ih => exact (insert_perm first _).trans (ih.cons first)

private theorem insert_sorted (n : Nat) (items : List Nat) (sorted : items.Pairwise (· ≤ ·)) :
    (insertBoundary n items).Pairwise (· ≤ ·) := by
  induction items with
  | nil => simp [insertBoundary]
  | cons first tail ih =>
    obtain ⟨bounds, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases earliest : n ≤ first
    · rw [insertBoundary, ite_eq_left earliest]
      exact List.pairwise_cons.mpr ⟨fun value found => (List.mem_cons.mp found).elim
        (fun equal => equal.symm ▸ earliest) (fun member => earliest.trans (bounds value member)), sorted⟩
    · rw [insertBoundary, ite_eq_right earliest]
      refine List.pairwise_cons.mpr ⟨fun value found => ?_, ih tailSorted⟩
      rcases List.mem_cons.mp ((insert_perm n tail).mem_iff.mp found) with rfl | member
      · omega
      · exact bounds value member

private theorem sort_order (items : List Nat) : (sortBoundaries items).Pairwise (· ≤ ·) := by
  induction items with
  | nil => exact .nil
  | cons first tail ih => exact insert_sorted first _ ih

def sortedBoundaries (labels : List CheckedSet) : List Nat :=
  dedupAdjacent (· == ·) (sortBoundaries (raw labels))

def representatives (labels : List CheckedSet) : List Nat :=
  (sortedBoundaries labels).filter fun n =>
    decide (IsScalar n) && labels.any (fun set => RustIntervals.containsRaw set.val n)

private theorem tail_membership (prior id : Nat) (items : List Nat) :
    id ∈ prior :: dedupTail (· == ·) prior items ↔ id ∈ prior :: items := by
  induction items generalizing prior with
  | nil => rfl
  | cons first tail ih =>
    by_cases same : first = prior
    · subst first
      simpa [dedupTail] using ih prior
    · simp only [dedupTail, beq_iff_eq, same, ↓reduceIte, List.mem_cons]
      have rest := ih first
      simp only [List.mem_cons] at rest
      exact or_congr Iff.rfl rest

private theorem adjacent_membership (items : List Nat) (id : Nat) :
    id ∈ dedupAdjacent (· == ·) items ↔ id ∈ items := by
  cases items with
  | nil => rfl
  | cons first tail => exact tail_membership first id tail

private theorem tail_strict (prior : Nat) (items : List Nat) (sorted : (prior :: items).Pairwise (· ≤ ·)) :
    (prior :: dedupTail (· == ·) prior items).Pairwise (· < ·) := by
  induction items generalizing prior with
  | nil => simp [dedupTail]
  | cons first tail ih =>
    obtain ⟨bounds, sortedRest⟩ := List.pairwise_cons.mp sorted
    by_cases same : first = prior
    · subst first
      simpa [dedupTail] using ih prior sortedRest
    · have later := ih first sortedRest
      have strictly : prior < first := Nat.lt_of_le_of_ne (bounds first (by simp)) (Ne.symm same)
      simp only [dedupTail, beq_iff_eq, same, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, (List.pairwise_cons.mp later).1, (List.pairwise_cons.mp later).2⟩
      intro n member
      rcases List.mem_cons.mp member with rfl | laterMember
      · exact strictly
      · exact strictly.trans ((List.pairwise_cons.mp later).1 n laterMember)

theorem representatives_exact (labels : List CheckedSet) (n : Nat) :
    n ∈ representatives labels ↔ n ∈ RustIntervals.representatives (labels.map Subtype.val) := by
  have sorted : n ∈ sortedBoundaries labels ↔ n ∈ raw labels :=
    (adjacent_membership _ n).trans (sort_perm _).mem_iff
  simp [representatives, sorted, RustIntervals.representatives, RustIntervals.boundaries, raw]

theorem representatives_sorted_nodup (labels : List CheckedSet) :
    (representatives labels).Pairwise (· < ·) ∧ (representatives labels).Nodup := by
  have ordered := sort_order (raw labels)
  have ascending : (sortedBoundaries labels).Pairwise (· < ·) := by
    unfold sortedBoundaries
    generalize run : sortBoundaries (raw labels) = values at ordered ⊢
    cases values with
    | nil => exact .nil
    | cons h t => exact tail_strict h t ordered
  have separated : (representatives labels).Pairwise (· < ·) := ascending.filter _
  exact ⟨separated, separated.imp Nat.ne_of_lt⟩

private theorem raw_length (labels : List CheckedSet) :
    (raw labels).length = 2 + 2 * RustNfaOutgoing.intervals labels := by
  have listLength (items : List Interval) :
      (items.flatMap fun i => [i.lo, i.hi + 1]).length = 2 * items.length := by
    induction items with
    | nil => rfl
    | cons first tail ih => simp [ih]; omega
  have count : ((labels.map Subtype.val : List (List Interval)).flatten).length =
      RustNfaOutgoing.intervals labels := by
    induction labels with
    | nil => rfl
    | cons first tail ih => simp [RustNfaOutgoing.intervals] at ih ⊢
  unfold raw RustIntervals.rawBoundaries
  simp only [List.length_cons, listLength, count]
  omega

theorem fanout (labels : List CheckedSet) :
    (representatives labels).length ≤ 2 + 2 * RustNfaOutgoing.intervals labels := by
  have part := RustDebugFullNormalize.dedupAdjacent_sublist (· == ·)
    (sortBoundaries (raw labels))
  have base := part.length_le
  rw [(sort_perm _).length_eq, raw_length] at base
  exact (List.length_filter_le _ _).trans base

theorem endpoint_fits (label : CheckedSet) (bounded : labelAdmitted label = true)
    (interval : Interval) (member : interval ∈ label.val) :
    interval.lo < 2 ^ 32 ∧ interval.hi + 1 ≤ 0x110000 ∧ interval.hi + 1 < 2 ^ 32 := by
  have hi := of_decide_eq_true ((List.all_eq_true.mp bounded) interval member)
  have lo := label.property.1 interval member
  omega

theorem matched_successor {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (subset : List Nat)
    (canonical : Canonical nfa.states.length subset) (labels : List CheckedSet)
    (collected : RustNfaOutgoing.outgoing nfa subset = some labels) (letter : Scalar)
    (hit : ∃ label ∈ labels, RustIntervals.test label.val letter = true) :
    ∃ rep : Scalar, rep.val ∈ representatives labels ∧ rep.val ≤ letter.val ∧
      RustNfaStep.step nfa capacity subset rep = RustNfaStep.step nfa capacity subset letter := by
  let sets := labels.map Subtype.val
  have well : ∀ is ∈ sets, RustIntervals.WellFormed is := by
    rintro _ member
    obtain ⟨checked, _, rfl⟩ := List.mem_map.mp member
    exact checked.property.1
  have separated : ∀ is ∈ sets, RustIntervals.Separated is := by
    rintro _ member
    obtain ⟨checked, _, rfl⟩ := List.mem_map.mp member
    exact checked.property.2
  obtain ⟨label, available, matched⟩ := hit
  have checked : ∃ is ∈ sets, RustIntervals.test is letter = true :=
    ⟨label.val, List.mem_map.mpr ⟨label, available, rfl⟩, matched⟩
  obtain ⟨rep, present, precedes, same⟩ :=
    RustIntervals.representatives_complete sets letter well separated checked
  refine ⟨rep, (representatives_exact labels rep.val).mpr present, precedes, ?_⟩
  apply RustNfaOutgoing.successor_respects_outgoing wf capacity room subset canonical labels collected
  intro observed member
  exact same observed.val (List.mem_map.mpr ⟨observed, member, rfl⟩)

theorem omitted_class {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (subset : List Nat)
    (canonical : Canonical nfa.states.length subset) (labels : List CheckedSet)
    (collected : RustNfaOutgoing.outgoing nfa subset = some labels) (letter : Scalar)
    (miss : ¬ ∃ label ∈ labels, RustIntervals.test label.val letter = true) :
    RustNfaStep.step nfa capacity subset letter = some [] ∧
      ∀ suffix, RustNfaStep.matchesFrom nfa capacity suffix [] = some false := by
  obtain ⟨rows, _, exactLabels, _, member⟩ := RustNfaOutgoing.outgoing_contract nfa subset canonical
  have sameLabels := Option.some.inj (collected.symm.trans exactLabels)
  subst labels
  obtain ⟨seeds, next, ran, _, seedMember, reachable⟩ := RustNfaStep.step_contract wf capacity room subset letter canonical
  have none : seeds = [] := by
    cases seeds with
    | nil => rfl
    | cons first tail =>
      obtain ⟨p, hp, row, read, edge, inside, hit, _⟩ := (seedMember first).mp (by simp)
      exact False.elim (miss ⟨edge.label, (member edge.label).mpr ⟨p, hp, row, read, edge, inside, rfl⟩, hit⟩)
  subst seeds
  have impossible {id : Nat} : RustNfaClosure.Reach nfa [] id → False := by
    intro proof
    induction proof with
    | seed included => simp at included
    | step _ _ ih => exact ih
  have empty : next = [] := by
    cases next with
    | nil => rfl
    | cons first tail => exact False.elim (impossible ((reachable first).mp (by simp)))
  refine ⟨empty ▸ ran, ?_⟩
  intro suffix
  cases suffix with
  | nil => rfl
  | cons first tail => simp [RustNfaStep.matchesFrom, RustNfaStep.step_empty]

theorem successor_coverage {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (subset : List Nat)
    (canonical : Canonical nfa.states.length subset) (labels : List CheckedSet)
    (collected : RustNfaOutgoing.outgoing nfa subset = some labels) (letter : Scalar) :
    (∃ rep : Scalar, rep.val ∈ representatives labels ∧ rep.val ≤ letter.val ∧
      RustNfaStep.step nfa capacity subset rep = RustNfaStep.step nfa capacity subset letter) ∨
    (RustNfaStep.step nfa capacity subset letter = some [] ∧
      ∀ suffix, RustNfaStep.matchesFrom nfa capacity suffix [] = some false) := by
  by_cases hit : ∃ label ∈ labels, RustIntervals.test label.val letter = true
  · exact Or.inl (matched_successor wf capacity room subset canonical labels collected letter hit)
  · exact Or.inr (omitted_class wf capacity room subset canonical labels collected letter hit)

namespace Controls

def gap : CheckedSet := ⟨[⟨0xD800, 0xDFFF⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩
def maxScalar : CheckedSet := ⟨[⟨0x10FFFF, 0x10FFFF⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

theorem no_classes : representatives [] = [] := by decide +kernel
theorem gap_only : representatives [gap] = [] := by decide +kernel
theorem crossing_classes : representatives [RustNfaArena.Controls.crossingLabel] = [0xD7FF, 0xE000] := by decide +kernel
theorem upper_sentinel : sortedBoundaries [maxScalar] = [0xD800, 0xE000, 0x10FFFF, 0x110000] ∧
    representatives [maxScalar] = [0x10FFFF] := by decide +kernel
theorem repeated_boundaries :
    representatives [maxScalar, maxScalar] = representatives [maxScalar] := by decide +kernel

end Controls

end RegexRel.RustNfaRepresentatives
