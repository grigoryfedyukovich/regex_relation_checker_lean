module

public import RegexRel.RustOwnedDebugRepresentatives
public import RegexRel.RustQuickSortRecursiveResourceEnvelope
public import RegexRel.RustDebugNormalForm

@[expose] public section

namespace RegexRel.RustOwnedNormalize

open RustAstAdapter (Expr)
open RustOwnedStorage
open RustOwnedPartition (liveSlots)
open RustOwnedWindow (Pair)
open RustSourceCandidates (subexprs root_mem_subexprs)
open RustQuickSortRecursiveResourceEnvelope
open RustStableEntryWorkspace (selected requested stackCapacity)

abbrev Scratch := List (Cell Expr)

def Vacant (scratch : Scratch) : Prop :=
  projectSlots scratch = List.replicate scratch.length none

mutual
  /-- Children are normalized before sorting their alternatives. Every
  alternative call consumes and returns the same vacant scratch reserve. -/
  def visit (elementBytes heapCapacity : Nat) : Expr → Scratch → Option (Expr × Scratch)
    | .concat parts span, scratch => do
      let (children, returned) ← visitList elementBytes heapCapacity parts scratch
      some (Expr.collapseConcat span (children.flatMap Expr.concatChildren), returned)
    | .alt alternatives span, scratch => do
      let (children, ready) ← visitList elementBytes heapCapacity alternatives scratch
      let window : Pair := ⟨⟨0, children.length⟩, ⟨0, ready.length⟩⟩
      let result ← RustOwnedDebugRepresentatives.alternativesWindow window elementBytes heapCapacity
        ⟨liveSlots children, ready⟩
      some (Expr.collapseAlt span result.kept, result.buffer.scratch)
    | .repeat body lower upper span, scratch => do
      let (normalized, ready) ← visit elementBytes heapCapacity body scratch
      some (.repeat normalized lower upper span, ready)
    | expression, scratch => some (expression, scratch)

  def visitList (elementBytes heapCapacity : Nat) : List Expr → Scratch → Option (List Expr × Scratch)
    | [], scratch => some ([], scratch)
    | first :: rest, scratch => do
      let (head, ready) ← visit elementBytes heapCapacity first scratch
      let (tail, returned) ← visitList elementBytes heapCapacity rest ready
      some (head :: tail, returned)
end

def reserve (elementBytes heapCapacity : Nat) : Nat := max (stackCapacity elementBytes) heapCapacity

/-- Check the whole-expression slot envelope before constructing scratch.
Failure of an owned-window operation also propagates as `none`. -/
def normalize (elementBytes heapCapacity : Nat) (root : Expr) : Option Expr :=
  if 0 < elementBytes ∧ maxAltWidth root < RustDriftDriver.scaleBase ∧
      max (maxAltWidth root) RustStableSmallSort.generalScratchLength ≤ heapCapacity then
    (visit elementBytes heapCapacity root (List.replicate (reserve elementBytes heapCapacity) (.vacant none))).map Prod.fst
  else none

theorem selected_fits (length elementBytes heapCapacity : Nat) :
    selected length elementBytes heapCapacity ≤ reserve elementBytes heapCapacity := by
  unfold selected reserve
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

private theorem local_fit (entries : List Expr) (scratch : Scratch) :
    (⟨⟨0, entries.length⟩, ⟨0, scratch.length⟩⟩ : Pair).Fits
      (⟨liveSlots entries, scratch⟩ : Buffer Expr) := by
  simp [Pair.Fits, RustOwnedWindow.Window.Fits, RustOwnedPartition.liveSlots_length]

private theorem subexprs_trans (root : Expr) : ∀ {parent child : Expr},
    parent ∈ subexprs root → child ∈ subexprs parent → child ∈ subexprs root := by
  induction root using Expr.rec
      (motive_2 := fun entries => ∀ {parent child : Expr},
        parent ∈ entries.flatMap subexprs → child ∈ subexprs parent →
          child ∈ entries.flatMap subexprs) with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      intro parent child member inside
      have same := List.mem_singleton.mp (by simpa only [subexprs] using member)
      simpa only [same] using inside
  | concat parts span ih | alt parts span ih =>
      intro parent child member inside
      simp only [subexprs, List.mem_cons] at member ⊢
      rcases member with rfl | member
      · simpa only [subexprs, List.mem_cons] using inside
      · exact Or.inr (ih member inside)
  | «repeat» body lo hi span ih =>
      intro parent child member inside
      simp only [subexprs, List.mem_cons] at member ⊢
      rcases member with rfl | member
      · simpa only [subexprs, List.mem_cons] using inside
      · exact Or.inr (ih member inside)
  | nil =>
      rename_i _ _ member _
      simp at member
  | cons first rest ihFirst ihRest =>
      rename_i _ _ member inside
      simp only [List.flatMap_cons, List.mem_append] at member ⊢
      exact member.elim (fun node => Or.inl (ihFirst node inside))
        (fun later => Or.inr (ihRest later inside))

mutual
  theorem visit_exact (elementBytes heapCapacity : Nat) (root : Expr)
      (positive : 0 < elementBytes) (envelope : ResourceEnvelope elementBytes heapCapacity root)
      (source : Expr) (member : source ∈ subexprs root)
      (scratch : Scratch) (space : reserve elementBytes heapCapacity ≤ scratch.length) (empty : Vacant scratch) :
      ∃ after, visit elementBytes heapCapacity source scratch = some (RustDebugFullNormalize.normalize source, after) ∧
        after.length = scratch.length ∧ Vacant after := by
    cases source with
    | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      exact ⟨scratch, by simp only [visit, RustDebugFullNormalize.normalize, Expr.normalize], rfl, empty⟩
    | «repeat» body lower upper span =>
      have earlier : body ∈ subexprs (.repeat body lower upper span) := by simp [subexprs]
      have inside := subexprs_trans root member earlier
      obtain ⟨after, ran, length, clean⟩ :=
        visit_exact elementBytes heapCapacity root positive envelope body inside scratch space empty
      refine ⟨after, ?_, length, clean⟩
      simp only [visit, ran, bind, Option.bind_some, RustDebugFullNormalize.normalize, Expr.normalize]
    | concat parts span =>
      have earlier (child : Expr) (present : child ∈ parts) : child ∈ subexprs root := by
        apply subexprs_trans root member
        simp only [subexprs]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨child, present, root_mem_subexprs child⟩)
      obtain ⟨after, ran, length, clean⟩ :=
        visitList_exact elementBytes heapCapacity root positive envelope parts earlier scratch space empty
      refine ⟨after, ?_, length, clean⟩
      simp only [visit, ran, bind, Option.bind_some, RustDebugFullNormalize.normalize, Expr.normalize]
      rfl
    | alt alternatives span =>
      have earlier (child : Expr) (present : child ∈ alternatives) : child ∈ subexprs root := by
        apply subexprs_trans root member
        simp only [subexprs]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨child, present, root_mem_subexprs child⟩)
      obtain ⟨ready, ran, length, clean⟩ :=
        visitList_exact elementBytes heapCapacity root positive envelope alternatives earlier scratch space empty
      let entries := alternatives.map RustDebugFullNormalize.normalize
      have sameCount : entries.length = alternatives.length := List.length_map ..
      have bound : entries.length ≤ maxAltWidth root := by
        rw [sameCount]
        exact alt_length_le_maxAltWidth root alternatives span member
      have scale : entries.length < RustDriftDriver.scaleBase := bound.trans_lt envelope.1
      have heap : stackCapacity elementBytes < requested entries.length elementBytes →
          requested entries.length elementBytes ≤ heapCapacity := envelope.2 _ bound
      let window : Pair := ⟨⟨0, entries.length⟩, ⟨0, ready.length⟩⟩
      have reserved : 20 < entries.length → selected entries.length elementBytes heapCapacity ≤ window.scratch.width := by
        intro _
        change selected entries.length elementBytes heapCapacity ≤ ready.length
        rw [length]
        exact (selected_fits entries.length elementBytes heapCapacity).trans space
      have live : window.input.slice (liveSlots entries) = liveSlots entries := by
        change (liveSlots entries).take entries.length = liveSlots entries
        rw [← RustOwnedPartition.liveSlots_length entries, List.take_length]
      have vacant : RustOwnedEagerFallback.VacantScratch window ⟨liveSlots entries, ready⟩ := by
        simpa [RustOwnedEagerFallback.VacantScratch, Vacant, window, RustOwnedWindow.Window.slice] using clean
      obtain ⟨result, sorted, matching, _, _, frame, emptyAfter, _⟩ :=
        RustOwnedDebugRepresentatives.alternatives_contract window elementBytes heapCapacity entries
          ⟨liveSlots entries, ready⟩ (local_fit _ _) live positive scale heap reserved vacant
      have exhaust : result.buffer.scratch.length = ready.length := frame.2.1
      have cleanAfter : Vacant result.buffer.scratch := by
        simpa [RustOwnedEagerFallback.VacantScratch, Vacant, window, RustOwnedWindow.Window.slice, ← exhaust]
          using emptyAfter
      refine ⟨result.buffer.scratch, ?_, exhaust.trans length, cleanAfter⟩
      simp only [visit, bind, ran, Option.bind_some]
      change (RustOwnedDebugRepresentatives.alternativesWindow window elementBytes heapCapacity
        ⟨liveSlots entries, ready⟩).bind (fun result =>
          some (Expr.collapseAlt span result.kept, result.buffer.scratch)) = _
      rw [sorted, Option.bind_some, matching, RustDebugFullNormalize.normalize_alt]

  theorem visitList_exact (elementBytes heapCapacity : Nat) (root : Expr)
      (positive : 0 < elementBytes) (envelope : ResourceEnvelope elementBytes heapCapacity root)
      (sources : List Expr) (members : ∀ source ∈ sources, source ∈ subexprs root)
      (scratch : Scratch) (space : reserve elementBytes heapCapacity ≤ scratch.length) (empty : Vacant scratch) :
      ∃ after, visitList elementBytes heapCapacity sources scratch =
        some (sources.map RustDebugFullNormalize.normalize, after) ∧
        after.length = scratch.length ∧ Vacant after := by
    cases sources with
    | nil => exact ⟨scratch, rfl, rfl, empty⟩
    | cons first rest =>
      obtain ⟨middle, head, middleLength, cleanMiddle⟩ :=
        visit_exact elementBytes heapCapacity root positive envelope first
          (members _ (List.mem_cons_self ..)) scratch space empty
      obtain ⟨after, tail, afterLength, cleanAfter⟩ :=
        visitList_exact elementBytes heapCapacity root positive envelope rest
          (fun source member => members source (List.mem_cons_of_mem _ member))
          middle (middleLength.symm ▸ space) cleanMiddle
      refine ⟨after, ?_, afterLength.trans middleLength, cleanAfter⟩
      simp only [visitList, bind, head, Option.bind_some, tail, List.map_cons]
end

theorem normalize_admitted (elementBytes heapCapacity : Nat) (root : Expr)
    (positive : 0 < elementBytes) (envelope : CapacityEnvelope heapCapacity root) :
    normalize elementBytes heapCapacity root = some (RustDebugFullNormalize.normalize root) := by
  let scratch : Scratch := List.replicate (reserve elementBytes heapCapacity) (.vacant none)
  have budget : reserve elementBytes heapCapacity ≤ scratch.length := by simp [scratch]
  have vacant : Vacant scratch := by simp [Vacant, scratch, projectSlots, Cell.owned]
  obtain ⟨after, exact, _, _⟩ :=
    visit_exact elementBytes heapCapacity root positive
      (capacityEnvelope_resourceEnvelope elementBytes heapCapacity root envelope)
      root (root_mem_subexprs root) scratch budget vacant
  have admitted : 0 < elementBytes ∧ maxAltWidth root < RustDriftDriver.scaleBase ∧
      max (maxAltWidth root) RustStableSmallSort.generalScratchLength ≤ heapCapacity :=
    ⟨positive, envelope.1, envelope.2⟩
  rw [normalize, ite_eq_left admitted, exact, Option.map_some]

theorem normalized_form (elementBytes heapCapacity : Nat) (root result : Expr)
    (positive : 0 < elementBytes) (envelope : CapacityEnvelope heapCapacity root)
    (executed : normalize elementBytes heapCapacity root = some result) :
    RustDebugNormalForm.NormalForm result := by
  rw [normalize_admitted elementBytes heapCapacity root positive envelope] at executed
  obtain rfl := Option.some.inj executed
  exact RustDebugNormalForm.normalize_normalForm root

theorem normalize_denote (elementBytes heapCapacity : Nat) (root result : Expr)
    (positive : 0 < elementBytes) (envelope : CapacityEnvelope heapCapacity root)
    (executed : normalize elementBytes heapCapacity root = some result) : result.denote = root.denote := by
  rw [normalize_admitted elementBytes heapCapacity root positive envelope] at executed
  obtain rfl := Option.some.inj executed
  exact RustDebugFullNormalize.normalize_correct root

theorem normalize_fixed (elementBytes heapCapacity : Nat) (root : Expr)
    (positive : 0 < elementBytes) (envelope : CapacityEnvelope heapCapacity root)
    (normal : RustDebugNormalForm.NormalForm root) : normalize elementBytes heapCapacity root = some root := by
  rw [normalize_admitted _ _ _ positive envelope, RustDebugNormalForm.normalize_eq_self_of_normalForm root normal]

theorem idempotent_with_envelope (elementBytes heapCapacity : Nat) (root : Expr)
    (positive : 0 < elementBytes) (envelope : CapacityEnvelope heapCapacity root)
    (second : CapacityEnvelope heapCapacity (RustDebugFullNormalize.normalize root)) :
    (normalize elementBytes heapCapacity root).bind (normalize elementBytes heapCapacity) =
      normalize elementBytes heapCapacity root := by
  rw [normalize_admitted _ _ _ positive envelope, Option.bind_some,
    normalize_admitted _ _ _ positive second, RustDebugNormalForm.normalize_idempotent]

namespace Controls

def duplicateAlt (width : Nat) : Expr :=
  .alt (List.replicate width (.empty ⟨3, 4⟩)) ⟨1, 5⟩

def nested : Expr :=
  .concat [.repeat (duplicateAlt 20) 1 (some 2) ⟨0, 5⟩,
    .alt [.anchorStart ⟨6, 7⟩, duplicateAlt 21] ⟨6, 12⟩] ⟨0, 12⟩

def visitMatchesAndReturnsScratch (root : Expr) : Bool :=
  let scratch : Scratch := List.replicate (reserve 1024 48) (.vacant none)
  match visit 1024 48 root scratch with
  | none => false
  | some (result, returned) =>
    decide (result = RustDebugFullNormalize.normalize root) &&
    decide (projectSlots returned = projectSlots scratch)

private theorem duplicate_subexprs (width : Nat) :
    subexprs (duplicateAlt width) = duplicateAlt width :: List.replicate width (.empty ⟨3, 4⟩) := by
  have children :
      (List.replicate width (.empty ⟨3, 4⟩)).flatMap subexprs = List.replicate width (.empty ⟨3, 4⟩) := by
    induction width with
    | zero => rfl
    | succ count ih => simp only [List.replicate_succ, List.flatMap_cons, subexprs, List.singleton_append, ih]
  simpa only [duplicateAlt, subexprs] using congrArg (List.cons (duplicateAlt width)) children

private theorem fold_empty_nodes (width base : Nat) :
    (List.replicate width (Expr.empty ⟨3, 4⟩)).foldr (fun node bound => max (altWidth node) bound) base = base := by
  induction width with
  | zero => rfl
  | succ count ih =>
      rw [List.replicate_succ, List.foldr_cons, ih]
      simp only [altWidth, Nat.zero_max]

private theorem duplicate_width (width : Nat) : maxAltWidth (duplicateAlt width) = width := by
  rw [maxAltWidth, duplicate_subexprs, List.foldr_cons, fold_empty_nodes]
  simp [altWidth, duplicateAlt]

private theorem nested_width : maxAltWidth nested = 21 := by
  simp only [maxAltWidth, nested, duplicate_subexprs, subexprs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.foldr_cons, List.foldr_nil, List.foldr_append, fold_empty_nodes]
  simp [altWidth, duplicateAlt]

private theorem fixture_matches (root : Expr) (envelope : CapacityEnvelope 48 root) :
    visitMatchesAndReturnsScratch root = true := by
  let scratch : Scratch := List.replicate (reserve 1024 48) (.vacant none)
  have space : reserve 1024 48 ≤ scratch.length := by simp [scratch]
  have empty : Vacant scratch := by simp [Vacant, scratch, projectSlots, Cell.owned]
  obtain ⟨after, ran, length, emptyAfter⟩ := visit_exact 1024 48 root (by decide)
    (capacityEnvelope_resourceEnvelope 1024 48 root envelope) root (root_mem_subexprs root) scratch space empty
  have unchanged : projectSlots after = projectSlots scratch := by
    unfold Vacant at empty emptyAfter
    rw [emptyAfter, empty, length]
  change (match visit 1024 48 root scratch with
    | none => false
    | some (result, returned) => decide (result = RustDebugFullNormalize.normalize root) &&
        decide (projectSlots returned = projectSlots scratch)) = true
  rw [ran]
  simp [unchanged]

theorem width_twenty : visitMatchesAndReturnsScratch (duplicateAlt 20) = true := by
  apply fixture_matches
  rw [CapacityEnvelope, duplicate_width]
  decide

theorem width_twenty_one : visitMatchesAndReturnsScratch (duplicateAlt 21) = true := by
  apply fixture_matches
  rw [CapacityEnvelope, duplicate_width]
  decide

theorem nested_reuses_scratch : visitMatchesAndReturnsScratch nested = true := by
  apply fixture_matches
  rw [CapacityEnvelope, nested_width]
  decide

theorem nested_admitted : (normalize 1024 48 nested).isSome = true := by
  have envelope : CapacityEnvelope 48 nested := by
    rw [CapacityEnvelope, nested_width]
    decide
  rw [normalize_admitted 1024 48 nested (by decide) envelope]
  rfl

theorem insufficient_capacity : normalize 1024 47 nested = none := by
  simp [normalize, nested_width]

theorem zero_element_size : normalize 0 48 nested = none := by
  decide +kernel

end Controls

end RegexRel.RustOwnedNormalize
