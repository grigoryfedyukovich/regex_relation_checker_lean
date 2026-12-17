module

import all Init.Data.Repr
import all Init.Data.String.Compare
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
public import RegexRel.RustOwnedStableEntry
public import RegexRel.RustOwnedVecDedup
public import RegexRel.RustVecDedupNormalize

@[expose] public section

namespace RegexRel.RustOwnedDebugRepresentatives

open RustAstAdapter (Expr)
open RustOwnedStorage RustOwnedPartition
open RustOwnedWindow (Pair)
open RustOwnedEagerFallback (PhysicalFrame VacantScratch)
open RustDebugFullOrder (exprString)

/-- Owners are read from the compacted live window. Discarded owners are
tracked logically, with their multiplicities retained. -/
structure Result where
  buffer : Buffer Expr
  length : Nat
  kept : List Expr
  discarded : List Expr

def readOwners {T : Type} : List (Option T) → Option (List T)
  | [] => some []
  | some owner :: rest => (readOwners rest).map (owner :: ·)
  | none :: _ => none

@[simp] theorem readOwners_live {T : Type} (entries : List T) :
    readOwners (entries.map some) = some entries := by
  induction entries <;> simp [readOwners, *]

def alternativesWindow (window : Pair) (elementBytes heapCapacity : Nat) (buffer : Buffer Expr) :
    Option Result := do
  let sorted ← RustOwnedStableEntry.run window exprString true elementBytes heapCapacity buffer
  let compacted ← RustOwnedVecDedup.runWindow window.input Expr.sameKind sorted.buffer
  let kept ← readOwners ((projectSlots (window.input.slice compacted.buffer.input)).take compacted.length)
  pure ⟨compacted.buffer, compacted.length, kept, compacted.discarded⟩

private theorem stable_order_eq (items sorted : List Expr)
    (correct : RustStableSmallSort.StableContract exprString items sorted) :
    sorted = RustDebugFullNormalize.sort items := by
  exact (RustDebugFullNormalize.sort_eq_of_sorted_perm items sorted correct.perm
    (correct.sorted.imp fun {a b} order => (RustDebugFullOrder.le_iff a b).2 order)).symm

theorem alternatives_contract (window : Pair) (elementBytes heapCapacity : Nat)
    (entries : List Expr) (buffer : Buffer Expr)
    (fits : window.Fits buffer) (live : window.input.slice buffer.input = liveSlots entries)
    (positive : 0 < elementBytes) (scale : entries.length < RustDriftDriver.scaleBase)
    (heap : RustStableEntryWorkspace.stackCapacity elementBytes <
      RustStableEntryWorkspace.requested entries.length elementBytes →
      RustStableEntryWorkspace.requested entries.length elementBytes ≤ heapCapacity)
    (reserved : 20 < entries.length →
      RustStableEntryWorkspace.selected entries.length elementBytes heapCapacity ≤ window.scratch.width)
    (vacant : VacantScratch window buffer) :
    ∃ result, alternativesWindow window elementBytes heapCapacity buffer = some result ∧
      result.kept = RustDebugFullNormalize.alternatives entries ∧ result.length = result.kept.length ∧
      projectSlots (window.input.slice result.buffer.input) =
        result.kept.map some ++ List.replicate (window.input.width - result.length) none ∧
      PhysicalFrame window buffer result.buffer ∧ VacantScratch window result.buffer ∧
      (result.kept ++ result.discarded).Perm entries := by
  obtain ⟨sorted, sortedBy, inputExact, stable, sortedFrame, sortedEmpty, _⟩ :=
    RustOwnedStableEntry.run_contract window exprString true elementBytes heapCapacity entries buffer
      fits live positive scale heap reserved vacant
  have exactly := stable_order_eq _ _ stable
  rw [exactly] at inputExact
  let model := RustDebugFullNormalize.sort entries
  obtain ⟨result, ran, count, liveExact, length, exterior, sameScratch, accounting⟩ :=
    RustOwnedVecDedup.runWindow_contract window.input Expr.sameKind model sorted.buffer
      (sortedFrame.fits fits).1 (by rw [inputExact, RustOwnedQuickSort.live_projects])
  let retained := RustVecDedup.run Expr.sameKind model
  have read : readOwners ((projectSlots (window.input.slice result.buffer.input)).take result.length) =
      some retained := by
    rw [liveExact, count, ← List.length_map (f := some) (as := retained),
      List.take_append_length, readOwners_live]
  have retainedEq : retained = RustDebugFullNormalize.alternatives entries :=
    RustVecDedupNormalize.alternatives_eq entries
  have compactedFrame : PhysicalFrame window sorted.buffer result.buffer :=
    ⟨length, congrArg List.length sameScratch, exterior, by intro i outside; rw [sameScratch]⟩
  refine ⟨⟨result.buffer, result.length, retained, result.discarded⟩, ?_, retainedEq, count,
    ?_, sortedFrame.trans compactedFrame, ?_, accounting.trans (RustDebugFullNormalize.sort_perm entries)⟩
  · unfold alternativesWindow
    simp only [bind, sortedBy, Option.bind_some, ran, read]
    rfl
  · simpa only [count] using liveExact
  · unfold VacantScratch
    rw [sameScratch]
    exact sortedEmpty

theorem representatives_exact (entries : List Expr) (result : Result)
    (exact : result.kept = RustDebugFullNormalize.alternatives entries) {source : Expr}
    (present : source ∈ entries) :
    ∃! representative, representative ∈ result.kept ∧ representative.sameKind source = true := by
  rw [exact]
  exact RustDebugKindRepresentatives.alternatives_existsUnique entries present

theorem representatives_least (entries : List Expr) (result : Result)
    (exact : result.kept = RustDebugFullNormalize.alternatives entries) {representative source : Expr}
    (kept : representative ∈ result.kept) (present : source ∈ entries)
    (same : representative.sameKind source = true) :
    exprString representative ≤ exprString source := by
  rw [exact] at kept
  exact RustDebugKindRepresentatives.alternatives_least_debug entries kept present same

theorem representatives_from_input (entries : List Expr) (result : Result)
    (exact : result.kept = RustDebugFullNormalize.alternatives entries) : result.kept ⊆ entries := by
  rw [exact]
  exact RustDebugFullNormalize.alternatives_subset entries

theorem representative_occurrence (entries : List Expr) (result : Result)
    (exact : result.kept = RustDebugFullNormalize.alternatives entries) {source : Expr}
    (present : source ∈ entries) :
    (result.kept.filter fun r => r.sameKind source).length = 1 := by
  rw [exact]
  exact RustDebugKindRepresentatives.alternatives_class_count entries present

theorem classes_exact (entries : List Expr) (result : Result)
    (exact : result.kept = RustDebugFullNormalize.alternatives entries) (source : Expr) :
    (∃ r ∈ result.kept, r.sameKind source = true) ↔ ∃ r ∈ entries, r.sameKind source = true := by
  rw [exact]
  exact RustDebugKindRepresentatives.alternatives_classes_exact entries source

namespace Controls

def lowerSpan : Expr := .empty ⟨1, 2⟩
def higherSpan : Expr := .empty ⟨3, 4⟩
def anchor : Expr := .anchorStart ⟨0, 0⟩

def runFixture (entries : List Expr) : Option (List Expr × List Expr × List (Option Expr)) := do
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨0, 0⟩⟩
  let result ← alternativesWindow window 8 0 ⟨liveSlots ([anchor] ++ entries ++ [anchor]), []⟩
  pure (result.kept, result.discarded, projectSlots result.buffer.input)

theorem empty_window : runFixture [] = some ([], [], [some anchor, some anchor]) := by
  decide +kernel

theorem singleton_window : runFixture [lowerSpan] =
    some ([lowerSpan], [], [some anchor, some lowerSpan, some anchor]) := by
  decide +kernel

theorem interleaved_and_identical_occurrences : runFixture [higherSpan, anchor, lowerSpan, lowerSpan] =
    some ([anchor, lowerSpan], [lowerSpan, higherSpan],
      [some anchor, some anchor, some lowerSpan, none, none, some anchor]) := by
  decide +kernel

end Controls

end RegexRel.RustOwnedDebugRepresentatives
