module

public import RegexRel.RustSearchCoverage
public import RegexRel.RustCharsetNormalize

@[expose] public section

namespace RegexRel.RustAlphabetPartition

open RustAstAdapter (CheckedSet)
open RustIntervals (representativeRaw test)

def orderedBoundaries (labels : List CheckedSet) : List Nat :=
  (RustIntervals.boundaries (labels.map Subtype.val)).sort (· ≤ ·)

theorem boundaries_strict (labels : List CheckedSet) : (orderedBoundaries labels).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

theorem mem_boundaries (labels : List CheckedSet) (n : Nat) :
    n ∈ orderedBoundaries labels ↔ n ∈ RustIntervals.boundaries (labels.map Subtype.val) :=
  Finset.mem_sort (· ≤ ·)

def adjacentFrom (first : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | next :: more => (first, next) :: adjacentFrom next more

def windows : List Nat → List (Nat × Nat)
  | [] => []
  | first :: more => adjacentFrom first more

structure WindowSpec (boundaries : List Nat) (window : Nat × Nat) : Prop where
  start : window.1 ∈ boundaries
  stop : window.2 ∈ boundaries
  nonempty : window.1 < window.2
  interior : ∀ value ∈ boundaries, ¬ (window.1 < value ∧ value < window.2)

private theorem adjacent_spec (first : Nat) (later : List Nat)
    (sorted : (first :: later).Pairwise (· < ·)) (window : Nat × Nat)
    (inside : window ∈ adjacentFrom first later) : WindowSpec (first :: later) window := by
  induction later generalizing first with
  | nil => simp [adjacentFrom] at inside
  | cons next rest ih =>
    obtain ⟨all, tail⟩ := List.pairwise_cons.mp sorted
    simp only [adjacentFrom, List.mem_cons] at inside
    rcases inside with rfl | following
    · refine ⟨by simp, by simp, all _ (by simp), ?_⟩
      intro value member
      rcases List.mem_cons.mp member with rfl | member
      · omega
      · rcases List.mem_cons.mp member with rfl | member
        · omega
        · have above := (List.pairwise_cons.mp tail).1 value member
          omega
    · obtain ⟨a, b, nonempty, clear⟩ := ih next tail following
      refine ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b, nonempty, ?_⟩
      intro value member
      rcases List.mem_cons.mp member with rfl | old
      · have before := all _ a
        omega
      · exact clear value old

theorem windows_sound (boundaries : List Nat) (sorted : boundaries.Pairwise (· < ·))
    (window : Nat × Nat) (inside : window ∈ windows boundaries) : WindowSpec boundaries window := by
  cases boundaries with
  | nil => simp [windows] at inside
  | cons first later => exact adjacent_spec first later sorted window inside

private theorem adjacent_order (first : Nat) (later : List Nat)
    (sorted : (first :: later).Pairwise (· < ·)) :
    (adjacentFrom first later).Pairwise (fun a b => a.1 < a.2 ∧ a.2 ≤ b.1) := by
  induction later generalizing first with
  | nil => simp [adjacentFrom]
  | cons next rest ih =>
    have tail := sorted.tail
    refine List.pairwise_cons.mpr ⟨?_, ih next tail⟩
    intro window member
    have spec := adjacent_spec next rest tail window member
    refine ⟨(List.pairwise_cons.mp sorted).1 next (by simp), ?_⟩
    rcases List.mem_cons.mp spec.start with eq | found
    · exact eq.ge
    · exact ((List.pairwise_cons.mp tail).1 _ found).le

theorem windows_order (boundaries : List Nat) (sorted : boundaries.Pairwise (· < ·)) :
    (windows boundaries).Pairwise (fun a b => a.1 < a.2 ∧ a.2 ≤ b.1) := by
  cases boundaries with
  | nil => simp [windows]
  | cons first later => exact adjacent_order first later sorted

theorem locate (boundaries : List Nat) (sorted : boundaries.Pairwise (· < ·)) (value : Nat)
    (bottom : ∃ b ∈ boundaries, b ≤ value) (top : ∃ b ∈ boundaries, value < b) :
    ∃ window ∈ windows boundaries, window.1 ≤ value ∧ value < window.2 := by
  cases boundaries with
  | nil => simp at bottom
  | cons first later =>
    induction later generalizing first with
    | nil => simp at bottom top; omega
    | cons next rest ih =>
      have tail := sorted.tail
      have firstLe : first ≤ value := by
        obtain ⟨b, member, bounded⟩ := bottom
        rcases List.mem_cons.mp member with rfl | member
        · exact bounded
        · exact ((List.pairwise_cons.mp sorted).1 b member).le.trans bounded
      by_cases hits : value < next
      · exact ⟨(first, next), by simp [windows, adjacentFrom], firstLe, hits⟩
      · have upper : ∃ b ∈ next :: rest, value < b := by
          obtain ⟨b, member, upper⟩ := top
          rcases List.mem_cons.mp member with rfl | member
          · omega
          · exact ⟨b, member, upper⟩
        obtain ⟨window, member, lower, upper⟩ :=
          ih next tail ⟨next, by simp, Nat.le_of_not_gt hits⟩ upper
        exact ⟨window, List.mem_cons_of_mem _ member, lower, upper⟩

def live (labels : List CheckedSet) (value : Nat) : Bool :=
  labels.any (fun label => RustIntervals.containsRaw label.val value)

def emit (labels : List CheckedSet) (window : Nat × Nat) : Option Interval :=
  if IsScalar window.1 ∧ live labels window.1 = true then some ⟨window.1, window.2 - 1⟩ else none

def partition (labels : List CheckedSet) : List Interval :=
  (windows (orderedBoundaries labels)).filterMap (emit labels)

def LabelsBounded (labels : List CheckedSet) : Prop :=
  ∀ label ∈ labels, ∀ interval ∈ label.val, interval.hi ≤ 0x10FFFF

theorem boundary_limit (labels : List CheckedSet) (bounded : LabelsBounded labels)
    (boundary : Nat) (member : boundary ∈ orderedBoundaries labels) : boundary ≤ 0x110000 := by
  have raw := (mem_boundaries _ _).mp member
  simp only [RustIntervals.boundaries, List.mem_toFinset, RustIntervals.rawBoundaries, List.mem_cons] at raw
  rcases raw with rfl | rfl | other
  · decide
  · decide
  · obtain ⟨interval, inSet, atEnd⟩ := List.mem_flatMap.mp other
    obtain ⟨is, original, intervalIn⟩ := List.mem_flatten.mp inSet
    obtain ⟨label, known, rfl⟩ := List.mem_map.mp original
    have high := bounded label known interval intervalIn
    have low := label.property.1 interval intervalIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atEnd
    omega

private theorem representative_is_start (labels : List CheckedSet) (window : Nat × Nat)
    (spec : WindowSpec (orderedBoundaries labels) window) (value : Nat)
    (low : window.1 ≤ value) (high : value < window.2) :
    representativeRaw (labels.map Subtype.val) value = some window.1 := by
  let sets := labels.map Subtype.val
  have start := (mem_boundaries labels _).mp spec.start
  have nonempty : (RustIntervals.eligible sets value).Nonempty :=
    ⟨window.1, Finset.mem_filter.mpr ⟨start, low⟩⟩
  change representativeRaw sets value = _
  cases ran : representativeRaw sets value with
  | none => simp [representativeRaw, nonempty] at ran
  | some rep =>
    obtain ⟨included, bound, largest⟩ := RustIntervals.representativeRaw_spec ran
    have latest := largest _ start low
    have noCut := spec.interior rep ((mem_boundaries labels _).mpr included)
    congr
    omega

private theorem emit_spec (labels : List CheckedSet) (window : Nat × Nat) (cell : Interval)
    (ran : emit labels window = some cell) :
    cell = ⟨window.1, window.2 - 1⟩ ∧ IsScalar window.1 ∧ live labels window.1 = true := by
  unfold emit at ran
  split at ran
  next observed => exact ⟨(Option.some.inj ran).symm, observed⟩
  next _ => contradiction

theorem cell_sound (labels : List CheckedSet) (bounded : LabelsBounded labels)
    (cell : Interval) (inside : cell ∈ partition labels) :
    cell.lo ≤ cell.hi ∧ IsScalar cell.lo ∧ live labels cell.lo = true ∧
      ∀ value, cell.lo ≤ value → value ≤ cell.hi →
        IsScalar value ∧ representativeRaw (labels.map Subtype.val) value = some cell.lo := by
  obtain ⟨window, member, ran⟩ := List.mem_filterMap.mp inside
  have spec := windows_sound _ (boundaries_strict labels) window member
  obtain ⟨rfl, scalar, hit⟩ := emit_spec labels window cell ran
  have bounds := boundary_limit labels bounded _ spec.stop
  have startBeforeStop := spec.nonempty
  refine ⟨by change window.1 ≤ window.2 - 1; omega, scalar, hit, fun value low high => ?_⟩
  change window.1 ≤ value at low
  change value ≤ window.2 - 1 at high
  have point : value < window.2 := by have pos := spec.nonempty; omega
  refine ⟨?_, representative_is_start labels window spec value low point⟩
  obtain ⟨_, side | side⟩ := scalar
  · have cut := (mem_boundaries labels 0xD800).mpr (RustIntervals.surrogate_start_mem _)
    have clear := spec.interior 0xD800 cut
    exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

theorem covering (labels : List CheckedSet) (letter : Scalar) :
    (∃ cell ∈ partition labels, cell.lo ≤ letter.val ∧ letter.val ≤ cell.hi) ↔
      live labels letter.val = true := by
  constructor
  · rintro ⟨cell, inside, low, high⟩
    obtain ⟨window, member, ran⟩ := List.mem_filterMap.mp inside
    have sound := windows_sound _ (boundaries_strict labels) window member
    obtain ⟨rfl, scalar, hit⟩ := emit_spec labels window cell ran
    have pos := sound.nonempty
    change window.1 ≤ letter.val at low
    change letter.val ≤ window.2 - 1 at high
    let rep : Scalar := ⟨window.1, scalar⟩
    have selected := representative_is_start labels window sound letter.val low (by omega)
    obtain ⟨label, known, labelHit⟩ := List.any_eq_true.mp hit
    have knownSet := List.mem_map_of_mem (f := Subtype.val) known
    have equal := RustIntervals.representative_preserves_test
      (value := letter) (r := rep) knownSet label.property.1 label.property.2 selected
    change RustIntervals.containsRaw label.val window.1 = RustIntervals.containsRaw label.val letter.val at equal
    exact List.any_eq_true.mpr ⟨label, known, equal ▸ labelHit⟩
  · intro hit
    obtain ⟨label, known, labelHit⟩ := List.any_eq_true.mp hit
    have knownSet := List.mem_map_of_mem (f := Subtype.val) known
    obtain ⟨interval, inLabel, lower, upper⟩ := RustIntervals.containsRaw_sound _ _ labelHit
    obtain ⟨window, member, low, high⟩ := locate _ (boundaries_strict labels) letter.val
      ⟨interval.lo, (mem_boundaries labels _).mpr (RustIntervals.interval_start_mem knownSet inLabel), lower⟩
      ⟨interval.hi + 1, (mem_boundaries labels _).mpr (RustIntervals.interval_end_succ_mem knownSet inLabel), by omega⟩
    have spec := windows_sound _ (boundaries_strict labels) window member
    have selected := representative_is_start labels window spec letter.val low high
    have scalar := RustIntervals.representativeRaw_isScalar letter.property selected
    let rep : Scalar := ⟨window.1, scalar⟩
    have equal := RustIntervals.representative_preserves_test
      (value := letter) (r := rep) knownSet label.property.1 label.property.2 selected
    change RustIntervals.containsRaw label.val window.1 = RustIntervals.containsRaw label.val letter.val at equal
    have repHits : live labels window.1 = true := List.any_eq_true.mpr ⟨label, known, equal.symm ▸ labelHit⟩
    refine ⟨⟨window.1, window.2 - 1⟩, List.mem_filterMap.mpr ⟨window, member, ?_⟩, low, ?_⟩
    simp [emit, scalar, repHits]
    change letter.val ≤ window.2 - 1
    omega

theorem partition_contract (labels : List CheckedSet) (bounded : LabelsBounded labels) :
    RustIntervals.WellFormed (partition labels) ∧ RustIntervals.Separated (partition labels) ∧
    (∀ letter : Scalar, (∃ cell ∈ partition labels, cell.lo ≤ letter.val ∧ letter.val ≤ cell.hi) ↔
      live labels letter.val = true) ∧
    ∀ cell ∈ partition labels, ∀ value, cell.lo ≤ value → value ≤ cell.hi →
      IsScalar value ∧ ∃ rep : Scalar, rep.val = cell.lo ∧ rep.val ≤ value ∧
        ∀ label ∈ labels, RustIntervals.containsRaw label.val rep.val = RustIntervals.containsRaw label.val value := by
  refine ⟨fun cell inside => (cell_sound labels bounded cell inside).1, ?_, covering labels, ?_⟩
  · apply (windows_order _ (boundaries_strict labels)).filterMap (emit labels)
    intro a b order x first y second
    obtain ⟨rfl, _, _⟩ := emit_spec labels a x first
    obtain ⟨rfl, _, _⟩ := emit_spec labels b y second
    have pos := order.1
    have separated := order.2
    change a.2 - 1 < b.1
    omega
  · intro cell inside value low high
    obtain ⟨_, scalar, _, all⟩ := cell_sound labels bounded cell inside
    obtain ⟨valid, selected⟩ := all value low high
    let rep : Scalar := ⟨cell.lo, scalar⟩
    let letter : Scalar := ⟨value, valid⟩
    refine ⟨valid, rep, rfl, low, fun label known => ?_⟩
    exact RustIntervals.representative_preserves_test (value := letter) (r := rep)
      (List.mem_map_of_mem known) label.property.1 label.property.2 selected

theorem omitted_successor {query : RustSearchMachine.Query} (profile : RustSearchMachine.Profile query)
    (key : RustSearchMachine.Key query) (valid : RustSearchMachine.Valid query key) (labels : List CheckedSet)
    (collected : RustSearchExpand.outgoing query key = some labels) (letter : Scalar)
    (omitted : ¬ ∃ cell ∈ partition labels, cell.lo ≤ letter.val ∧ letter.val ≤ cell.hi) :
    RustSearchMachine.step query profile key letter = some (RustSearchMachine.dead query) := by
  have noHit : ¬ ∃ label ∈ labels, test label.val letter = true := by
    rintro ⟨label, member, yes⟩
    exact omitted ((covering labels letter).mpr (List.any_eq_true.mpr ⟨label, member, yes⟩))
  cases query with
  | single nfa =>
    exact (RustNfaRepresentatives.omitted_class profile.wellFormed profile.capacity profile.reserved key valid
      labels collected letter noHit).1
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    obtain ⟨first, second⟩ := key
    obtain ⟨rowsL, _, branchL, _⟩ := RustNfaOutgoing.outgoing_contract left first valid.1
    obtain ⟨rowsR, _, branchR, _⟩ := RustNfaOutgoing.outgoing_contract right second valid.2
    have paired := RustNfaOutgoing.product_order left right first second _ _ branchL branchR
    have lists := Option.some.inj (collected.symm.trans paired)
    subst labels
    have deadL := (RustNfaRepresentatives.omitted_class a.wellFormed a.capacity a.reserved
      first valid.1 _ branchL letter (fun ⟨label, member, yes⟩ =>
        noHit ⟨label, List.mem_append_left _ member, yes⟩)).1
    have deadR := (RustNfaRepresentatives.omitted_class b.wellFormed b.capacity b.reserved
      second valid.2 _ branchR letter (fun ⟨label, member, yes⟩ =>
        noHit ⟨label, List.mem_append_right _ member, yes⟩)).1
    simp [RustSearchMachine.step, RustSearchMachine.dead, deadL, deadR]

namespace Controls

def upper : Scalar := ⟨0x10FFFF, by decide⟩

theorem upper_sentinel_keeps_last_scalar :
    (⟨0x10FFFF, 0x10FFFF⟩ : Interval) ∈ partition [RustNfaRepresentatives.Controls.maxScalar] := by
  let labels := [RustNfaRepresentatives.Controls.maxScalar]
  have liveUpper : live labels upper.val = true := by decide +kernel
  have finite : LabelsBounded labels := by
    intro label inLabels i member
    obtain rfl := List.mem_singleton.mp inLabels
    obtain rfl := List.mem_singleton.mp member
    rfl
  obtain ⟨cell, inside, low, high⟩ := (covering labels upper).mpr liveUpper
  obtain ⟨ordered, _, headHit, all⟩ := cell_sound labels finite cell inside
  have maxBound := (all cell.hi ordered le_rfl).1.1
  have hit : RustIntervals.containsRaw RustNfaRepresentatives.Controls.maxScalar.val cell.lo = true := by
    simpa [labels, live] using headHit
  obtain ⟨interval, head, above, below⟩ := RustIntervals.containsRaw_sound _ _ hit
  obtain rfl := List.mem_singleton.mp head
  have same : cell = ⟨0x10FFFF, 0x10FFFF⟩ := by
    obtain ⟨start, stop⟩ := cell
    dsimp only [upper] at low high
    change 0x10FFFF ≤ start at above
    change stop ≤ 0x10FFFF at maxBound
    change start ≤ 0x10FFFF at low
    change 0x10FFFF ≤ stop at high
    have one : start = 0x10FFFF := Nat.le_antisymm low above
    have two : stop = 0x10FFFF := Nat.le_antisymm maxBound high
    simp [one, two]
  exact same ▸ inside

end Controls

end RegexRel.RustAlphabetPartition
