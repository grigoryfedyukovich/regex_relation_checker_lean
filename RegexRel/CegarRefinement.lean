module

public import RegexRel.CegarAbstraction
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Executable refinement with stable markers

The hint policy removes every active marker occurring in the optional witness.
When that removes nothing, it removes the first active pool entry. Pool indices
never change. Since candidate selection orders the pool by decreasing tree size,
this fallback respects the selected largest-first order, including its fixed
tie-breaking order.

Progress counts active dictionary entries. Removing an outer target can expose
an inner target that was already active, so visible marker occurrences are not a
valid decreasing measure. A marker-containing hint cannot remain a word of any
refined expression. Marker-free hints have no such general elimination theorem;
the fallback nevertheless guarantees strict dictionary progress.

`partialExpand` is the executable syntactic factorization of refinement. It
replaces a marker by the new abstraction of that marker's original pool entry.
Its semantic interpretation is a uniform language substitution, and applying it
to an old abstraction computes exactly the new abstraction. These results also
cover empty and nullable entries and do not assume that marker languages are
nonempty. Duplicate pools are allowed in the factorization; the separately
stated retained-marker identity theorem uses pool uniqueness, which candidate
selection supplies.
-/

namespace RegexRel.CegarRefinement

open CegarAbstraction

universe u v w
variable {C : Type u} {α : Type v}

/-- Marker identifiers occurring in a word; literal symbols need no equality. -/
def wordMarkers (pool : List (Regex C)) : List (Sum α (Marker pool)) →
    Finset (Marker pool)
  | [] => ∅
  | .inl _ :: rest => wordMarkers pool rest
  | .inr marker :: rest => insert marker (wordMarkers pool rest)

theorem mem_wordMarkers (pool : List (Regex C)) (word : List (Sum α (Marker pool)))
    (marker : Marker pool) :
    marker ∈ wordMarkers pool word ↔ Sum.inr marker ∈ word := by
  induction word with
  | nil => simp [wordMarkers]
  | cons symbol rest ih =>
      cases symbol with
      | inl a => simpa [wordMarkers] using ih
      | inr other => simp [wordMarkers, ih]

def hintMarkers (pool : List (Regex C))
    (hint : Option (List (Sum α (Marker pool)))) : Finset (Marker pool) :=
  match hint with
  | none => ∅
  | some word => wordMarkers pool word

/-- The least surviving stable index is the first active entry in pool order. -/
def firstActive (pool : List (Regex C)) (active : Finset (Marker pool)) :
    Option (Marker pool) :=
  if h : active.Nonempty then some (active.min' h) else none

theorem firstActive_some (pool : List (Regex C)) (active : Finset (Marker pool))
    {marker : Marker pool} (h : firstActive pool active = some marker) :
    marker ∈ active := by
  unfold firstActive at h
  split at h
  next hactive =>
    have heq := Option.some.inj h
    rw [← heq]
    exact Finset.min'_mem active hactive
  next hactive => cases h

theorem firstActive_le (pool : List (Regex C)) (active : Finset (Marker pool))
    {marker other : Marker pool} (h : firstActive pool active = some marker)
    (hother : other ∈ active) : marker ≤ other := by
  unfold firstActive at h
  split at h
  next hactive =>
    have heq := Option.some.inj h
    rw [← heq]
    exact Finset.min'_le active other hother
  next hactive => cases h

/-- For the selector's decreasing-size pool order, the fallback removes a
largest remaining target. Equal-size entries retain their fixed pool order. -/
theorem firstActive_largest (pool : List (Regex C)) (active : Finset (Marker pool))
    (hsorted : pool.Pairwise (fun a b => treeSize b ≤ treeSize a))
    {marker other : Marker pool} (h : firstActive pool active = some marker)
    (hother : other ∈ active) : treeSize (entry pool other) ≤ treeSize (entry pool marker) := by
  rcases lt_or_eq_of_le (firstActive_le pool active h hother) with hlt | heq
  · exact List.pairwise_iff_getElem.mp hsorted marker.val other.val marker.isLt other.isLt hlt
  · subst other
    exact le_rfl

@[simp] theorem firstActive_none_iff (pool : List (Regex C))
    (active : Finset (Marker pool)) : firstActive pool active = none ↔ active = ∅ := by
  simp [firstActive, Finset.not_nonempty_iff_eq_empty]

/-- Remove all hinted active entries, or exactly the first active entry. -/
def removedMarkers (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) : Finset (Marker pool) :=
  let mentioned := active ∩ hintMarkers pool hint
  if mentioned.Nonempty then mentioned
  else
    match firstActive pool active with
    | none => ∅
    | some marker => {marker}

def refineActive (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) : Finset (Marker pool) :=
  active \ removedMarkers pool active hint

theorem removedMarkers_subset (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) :
    removedMarkers pool active hint ⊆ active := by
  unfold removedMarkers
  dsimp only
  split
  next h => exact Finset.inter_subset_left
  next h =>
    cases hfirst : firstActive pool active with
    | none => exact Finset.empty_subset _
    | some marker =>
        exact Finset.singleton_subset_iff.mpr (firstActive_some pool active hfirst)

theorem removedMarkers_nonempty (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) (hactive : active.Nonempty) :
    (removedMarkers pool active hint).Nonempty := by
  unfold removedMarkers
  dsimp only
  split
  next h => exact h
  next h =>
    cases hfirst : firstActive pool active with
    | none =>
        have hempty := (firstActive_none_iff pool active).mp hfirst
        exact False.elim (hactive.ne_empty hempty)
    | some marker => exact Finset.singleton_nonempty marker

theorem refineActive_subset (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) :
    refineActive pool active hint ⊆ active :=
  Finset.sdiff_subset

theorem refineActive_ssubset (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) (hactive : active.Nonempty) :
    refineActive pool active hint ⊂ active :=
  Finset.sdiff_ssubset (removedMarkers_subset pool active hint)
    (removedMarkers_nonempty pool active hint hactive)

/-- Progress is in dictionary cardinality even when hidden inner markers appear. -/
theorem refineActive_card_lt (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) (hactive : active.Nonempty) :
    (refineActive pool active hint).card < active.card :=
  Finset.card_lt_card (refineActive_ssubset pool active hint hactive)

@[simp] theorem refineActive_empty (pool : List (Regex C))
    (hint : Option (List (Sum α (Marker pool)))) : refineActive pool ∅ hint = ∅ := by
  simp [refineActive]

/-- If the hint names an active entry, the policy removes exactly those entries. -/
theorem refineActive_of_mentioned (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool))))
    (h : (active ∩ hintMarkers pool hint).Nonempty) :
    refineActive pool active hint = active \ hintMarkers pool hint := by
  ext marker
  simp only [refineActive, removedMarkers, h, ite_true, Finset.mem_sdiff,
    Finset.mem_inter]
  tauto

/-- A missing, marker-free, or inactive-only hint takes the deterministic fallback. -/
theorem refineActive_of_unmentioned (pool : List (Regex C))
    (active : Finset (Marker pool)) (hint : Option (List (Sum α (Marker pool))))
    (h : active ∩ hintMarkers pool hint = ∅) {marker : Marker pool}
    (hfirst : firstActive pool active = some marker) :
    refineActive pool active hint = active.erase marker := by
  simp [refineActive, removedMarkers, h, hfirst, Finset.sdiff_singleton_eq_erase]

theorem hintMarker_eliminated (pool : List (Regex C)) (active : Finset (Marker pool))
    (hint : Option (List (Sum α (Marker pool)))) {marker : Marker pool}
    (hmarker : marker ∈ hintMarkers pool hint) :
    marker ∉ refineActive pool active hint := by
  by_cases hactive : marker ∈ active
  · have hmentioned : (active ∩ hintMarkers pool hint).Nonempty :=
      ⟨marker, Finset.mem_inter.mpr ⟨hactive, hmarker⟩⟩
    rw [refineActive_of_mentioned pool active hint hmentioned]
    exact Finset.notMem_sdiff_of_mem_right hmarker
  · exact fun h => hactive (refineActive_subset pool active hint h)

theorem witnessMarker_eliminated (pool : List (Regex C)) (active : Finset (Marker pool))
    (word : List (Sum α (Marker pool))) {marker : Marker pool}
    (hmarker : Sum.inr marker ∈ word) :
    marker ∉ refineActive pool active (some word) :=
  hintMarker_eliminated pool active (some word)
    ((mem_wordMarkers pool word marker).mpr hmarker)

/-- Accepted marker symbols must have a syntactic marker occurrence. Literal
classes cannot accept a tagged marker, however broad the class interpretation. -/
theorem marker_mem_of_mem_denote {M : Type w} [DecidableEq M]
    (test : C → α → Bool) (r : Regex (Sum C M)) {word : List (Sum α M)}
    {marker : M} (hword : word ∈ r.denote (taggedTest test))
    (hmarker : Sum.inr marker ∈ word) : marker ∈ markers r := by
  induction r generalizing word with
  | zero => exact False.elim hword
  | eps =>
      have heq := (Language.mem_one word).mp hword
      subst word
      simp at hmarker
  | atom symbol =>
      obtain ⟨a, ha, rfl⟩ := hword
      have heq : Sum.inr marker = a := List.mem_singleton.mp hmarker
      subst a
      cases symbol with
      | inl c => simp [taggedTest] at ha
      | inr other =>
          have heq : other = marker := of_decide_eq_true ha
          simp [markers, heq]
  | alt left right ihl ihr =>
      rcases hword with hword | hword
      · exact Finset.mem_union_left _ (ihl hword hmarker)
      · exact Finset.mem_union_right _ (ihr hword hmarker)
  | concat left right ihl ihr =>
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hword
      rcases List.mem_append.mp hmarker with hxmarker | hymarker
      · exact Finset.mem_union_left _ (ihl hx hxmarker)
      · exact Finset.mem_union_right _ (ihr hy hymarker)
  | star body ih =>
      obtain ⟨pieces, rfl, hpieces⟩ := Language.mem_kstar.mp hword
      obtain ⟨piece, hpiece, hmarker⟩ := List.mem_flatten.mp hmarker
      exact ih (hpieces piece hpiece) hmarker

/-- Every hinted marker disappears even from newly exposed subexpressions. -/
theorem refined_markers_avoid_hint [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (hint : Option (List (Sum α (Marker pool))))
    (r : Regex C) {marker : Marker pool} (hmarker : marker ∈ hintMarkers pool hint) :
    marker ∉ markers (abstract pool (refineActive pool active hint) r) := by
  intro h
  exact hintMarker_eliminated pool active hint hmarker
    (markers_abstract_subset pool (refineActive pool active hint) r h)

theorem refined_markers_subset [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (hint : Option (List (Sum α (Marker pool))))
    (r : Regex C) : markers (abstract pool (refineActive pool active hint) r) ⊆ active :=
  Finset.Subset.trans (markers_abstract_subset pool (refineActive pool active hint) r)
    (refineActive_subset pool active hint)

/-- Exact word elimination applies to marker-containing hints. Marker-free
spurious witnesses instead obtain dictionary progress from the fallback. -/
theorem hint_word_eliminated [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (test : C → α → Bool) (r : Regex C)
    (word : List (Sum α (Marker pool))) {marker : Marker pool}
    (hmarker : Sum.inr marker ∈ word) :
    word ∉ (abstract pool (refineActive pool active (some word)) r).denote
      (taggedTest test) := by
  intro hword
  exact refined_markers_avoid_hint pool active (some word) r
    ((mem_wordMarkers pool word marker).mpr hmarker)
    (marker_mem_of_mem_denote test _ hword hmarker)

/-- Deactivating entries cannot turn a failed lookup into a successful lookup. -/
theorem findMarker_none_of_subset [DecidableEq C] (pool : List (Regex C))
    {active next : Finset (Marker pool)} (hnext : next ⊆ active) (r : Regex C)
    (h : findMarker pool active r = none) : findMarker pool next r = none := by
  apply (findMarker_none_iff pool next r).mpr
  intro marker hmarker
  exact (findMarker_none_iff pool active r).mp h marker (hnext hmarker)

/-- Executable partial expansion from the old tagged syntax to the new one. -/
def partialExpand [DecidableEq C] (pool : List (Regex C))
    (next : Finset (Marker pool)) : Regex (Sum C (Marker pool)) →
    Regex (Sum C (Marker pool)) :=
  Abstraction.replaceAtoms
    (Sum.elim (fun c => .atom (.inl c)) (fun marker => abstract pool next (entry pool marker)))

/-- A concrete syntactic factorization, rather than an assumed semantic field. -/
theorem partialExpand_abstract [DecidableEq C] (pool : List (Regex C))
    {active next : Finset (Marker pool)} (hnext : next ⊆ active) (r : Regex C) :
    partialExpand pool next (abstract pool active r) = abstract pool next r := by
  induction r with
  | zero =>
      cases h : findMarker pool active .zero with
      | none =>
          rw [abstract, h, abstract, findMarker_none_of_subset pool hnext _ h]
          rfl
      | some marker =>
          rw [abstract_of_found pool active _ h]
          change abstract pool next (entry pool marker) = abstract pool next .zero
          rw [(findMarker_some pool active _ h).2]
  | eps =>
      cases h : findMarker pool active .eps with
      | none =>
          rw [abstract, h, abstract, findMarker_none_of_subset pool hnext _ h]
          rfl
      | some marker =>
          rw [abstract_of_found pool active _ h]
          change abstract pool next (entry pool marker) = abstract pool next .eps
          rw [(findMarker_some pool active _ h).2]
  | atom c =>
      cases h : findMarker pool active (.atom c) with
      | none =>
          rw [abstract, h, abstract, findMarker_none_of_subset pool hnext _ h]
          rfl
      | some marker =>
          rw [abstract_of_found pool active _ h]
          change abstract pool next (entry pool marker) = abstract pool next (.atom c)
          rw [(findMarker_some pool active _ h).2]
  | alt left right ihl ihr =>
      cases h : findMarker pool active (.alt left right) with
      | none =>
          rw [abstract, h, abstract, findMarker_none_of_subset pool hnext _ h]
          change Regex.alt (partialExpand pool next (abstract pool active left))
            (partialExpand pool next (abstract pool active right)) =
              Regex.alt (abstract pool next left) (abstract pool next right)
          rw [ihl, ihr]
      | some marker =>
          rw [abstract_of_found pool active _ h]
          change abstract pool next (entry pool marker) = abstract pool next (.alt left right)
          rw [(findMarker_some pool active _ h).2]
  | concat left right ihl ihr =>
      cases h : findMarker pool active (.concat left right) with
      | none =>
          rw [abstract, h, abstract, findMarker_none_of_subset pool hnext _ h]
          change Regex.concat (partialExpand pool next (abstract pool active left))
            (partialExpand pool next (abstract pool active right)) =
              Regex.concat (abstract pool next left) (abstract pool next right)
          rw [ihl, ihr]
      | some marker =>
          rw [abstract_of_found pool active _ h]
          change abstract pool next (entry pool marker) = abstract pool next (.concat left right)
          rw [(findMarker_some pool active _ h).2]
  | star body ih =>
      cases h : findMarker pool active (.star body) with
      | none =>
          rw [abstract, h, abstract, findMarker_none_of_subset pool hnext _ h]
          change Regex.star (partialExpand pool next (abstract pool active body)) =
            Regex.star (abstract pool next body)
          rw [ih]
      | some marker =>
          rw [abstract_of_found pool active _ h]
          change abstract pool next (entry pool marker) = abstract pool next (.star body)
          rw [(findMarker_some pool active _ h).2]

/-- A unique retained entry keeps exactly the same identifier. -/
theorem abstract_retained_entry [DecidableEq C] (pool : List (Regex C))
    (hnodup : pool.Nodup) (next : Finset (Marker pool)) {marker : Marker pool}
    (hmarker : marker ∈ next) :
    abstract pool next (entry pool marker) = .atom (.inr marker) := by
  cases h : findMarker pool next (entry pool marker) with
  | none =>
      exact False.elim ((findMarker_none_iff pool next _).mp h marker hmarker rfl)
  | some found =>
      have hentry := (findMarker_some pool next _ h).2
      have heq : found = marker := (List.nodup_iff_injective_get.mp hnodup) hentry
      subst found
      exact abstract_of_found pool next _ h

theorem partialExpand_retained [DecidableEq C] (pool : List (Regex C))
    (hnodup : pool.Nodup) (next : Finset (Marker pool)) {marker : Marker pool}
    (hmarker : marker ∈ next) :
    partialExpand pool next (.atom (.inr marker)) = .atom (.inr marker) :=
  abstract_retained_entry pool hnodup next hmarker

/-- The language assignment induced by partial expansion. Literals are kept as
single tagged symbols; every old marker gets its new abstract language. -/
def refinementAssignment [DecidableEq C] (pool : List (Regex C))
    (next : Finset (Marker pool)) (test : C → α → Bool) :
    Sum α (Marker pool) → Language (Sum α (Marker pool))
  | .inl a => {[.inl a]}
  | .inr marker => (abstract pool next (entry pool marker)).denote (taggedTest test)

theorem refinement_literal_substitute [DecidableEq C] (pool : List (Regex C))
    (next : Finset (Marker pool)) (test : C → α → Bool) (c : C) :
    Abstraction.substitute (refinementAssignment pool next test)
      ((Regex.atom (Sum.inl c) : Regex (Sum C (Marker pool))).denote (taggedTest test)) =
      (Regex.atom (Sum.inl c) : Regex (Sum C (Marker pool))).denote (taggedTest test) := by
  ext word
  constructor
  · rintro ⟨abstractWord, ⟨a, ha, rfl⟩, hw⟩
    cases a with
    | inl a =>
        have heq : word = [.inl a] := by
          change word ∈ ({[.inl a]} : Language (Sum α (Marker pool)))
          simpa [Abstraction.wordImage, refinementAssignment] using hw
        exact ⟨.inl a, ha, heq⟩
    | inr marker => simp [taggedTest] at ha
  · rintro ⟨a, ha, rfl⟩
    cases a with
    | inl a =>
        refine ⟨[.inl a], ⟨.inl a, ha, rfl⟩, ?_⟩
        simp only [Abstraction.wordImage, refinementAssignment, mul_one]
        rfl
    | inr marker => simp [taggedTest] at ha

/-- The executable marker expansion realizes uniform language substitution. -/
theorem partialExpand_denote [DecidableEq C] (pool : List (Regex C))
    (next : Finset (Marker pool)) (test : C → α → Bool)
    (r : Regex (Sum C (Marker pool))) :
    (partialExpand pool next r).denote (taggedTest test) =
      Abstraction.substitute (refinementAssignment pool next test)
        (r.denote (taggedTest test)) := by
  induction r with
  | zero => simp [partialExpand, Abstraction.replaceAtoms]
  | eps => simp [partialExpand, Abstraction.replaceAtoms]
  | atom symbol =>
      cases symbol with
      | inl c => exact (refinement_literal_substitute pool next test c).symm
      | inr marker =>
          rw [marker_atom_denote, Abstraction.substitute_singleton]
          simp [partialExpand, Abstraction.replaceAtoms, Abstraction.wordImage,
            refinementAssignment]
  | alt left right ihl ihr =>
      change (partialExpand pool next left).denote (taggedTest test) +
        (partialExpand pool next right).denote (taggedTest test) = _
      rw [Regex.denote_alt, Abstraction.substitute_add, ihl, ihr]
  | concat left right ihl ihr =>
      change (partialExpand pool next left).denote (taggedTest test) *
        (partialExpand pool next right).denote (taggedTest test) = _
      rw [Regex.denote_concat, Abstraction.substitute_mul, ihl, ihr]
  | star body ih =>
      change KStar.kstar ((partialExpand pool next body).denote (taggedTest test)) = _
      rw [Regex.denote_star, Abstraction.substitute_star, ih]

/-- Refinement factors the old abstract language through an explicitly computed
substitution, including when expansion exposes nested selected entries. -/
theorem abstract_refinement_denote [DecidableEq C] (pool : List (Regex C))
    {active next : Finset (Marker pool)} (hnext : next ⊆ active)
    (test : C → α → Bool) (r : Regex C) :
    (abstract pool next r).denote (taggedTest test) =
      Abstraction.substitute (refinementAssignment pool next test)
        ((abstract pool active r).denote (taggedTest test)) := by
  rw [← partialExpand_abstract pool hnext r, partialExpand_denote]

/-- The concrete policy instantiates the general semantic factorization. -/
theorem refineActive_denote [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (hint : Option (List (Sum α (Marker pool))))
    (test : C → α → Bool) (r : Regex C) :
    (abstract pool (refineActive pool active hint) r).denote (taggedTest test) =
      Abstraction.substitute (refinementAssignment pool (refineActive pool active hint) test)
        ((abstract pool active r).denote (taggedTest test)) :=
  abstract_refinement_denote pool (refineActive_subset pool active hint) test r

/-- Inclusion proved before refinement remains valid after refinement. -/
theorem refinement_preserves_inclusion [DecidableEq C] (pool : List (Regex C))
    {active next : Finset (Marker pool)} (hnext : next ⊆ active)
    (test : C → α → Bool) (left right : Regex C)
    (h : (abstract pool active left).denote (taggedTest test) ≤
      (abstract pool active right).denote (taggedTest test)) :
    (abstract pool next left).denote (taggedTest test) ≤
      (abstract pool next right).denote (taggedTest test) := by
  rw [abstract_refinement_denote pool hnext test left,
    abstract_refinement_denote pool hnext test right]
  exact Abstraction.substitute_mono _ h

theorem refinement_preserves_equivalence [DecidableEq C] (pool : List (Regex C))
    {active next : Finset (Marker pool)} (hnext : next ⊆ active)
    (test : C → α → Bool) (left right : Regex C)
    (h : (abstract pool active left).denote (taggedTest test) =
      (abstract pool active right).denote (taggedTest test)) :
    (abstract pool next left).denote (taggedTest test) =
      (abstract pool next right).denote (taggedTest test) := by
  rw [abstract_refinement_denote pool hnext test left,
    abstract_refinement_denote pool hnext test right, h]

end RegexRel.CegarRefinement
