module

public import RegexRel.RustDriftStackSlots

@[expose] public section

/-!
# Workspace supplied by the main Rust stable-sort entry

Model the normal, non-zero-size driftsort entry, not the alternate
size-optimized or 16-bit mergesort entry. The stack branch uses the
4 KiB aligned buffer when it holds enough elements; the heap branch uses
the capacity guaranteed by the buffer implementation.
-/

namespace RegexRel.RustStableEntryWorkspace

open RustDriftDriver RustDriftDiscovery RustInsertionSort RustStableSmallSort

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def requested (length elementBytes : Nat) : Nat :=
  max (max (length - length / 2) (min length (8000000 / elementBytes))) generalScratchLength

def stackCapacity (elementBytes : Nat) : Nat := 4096 / elementBytes

def selected (length elementBytes heapCapacity : Nat) : Nat :=
  if requested length elementBytes ≤ stackCapacity elementBytes then
    stackCapacity elementBytes
  else heapCapacity

theorem request_covers_half (length elementBytes : Nat) :
    length - length / 2 ≤ requested length elementBytes :=
  le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem request_covers_small_sort (length elementBytes : Nat) :
    generalScratchLength ≤ requested length elementBytes := Nat.le_max_right _ _

theorem selected_covers_request (length elementBytes heapCapacity : Nat)
    (heap : stackCapacity elementBytes < requested length elementBytes →
      requested length elementBytes ≤ heapCapacity) :
    requested length elementBytes ≤ selected length elementBytes heapCapacity := by
  unfold selected
  split
  · assumption
  · exact heap (Nat.lt_of_not_ge ‹¬ requested length elementBytes ≤ stackCapacity elementBytes›)

theorem selected_covers_drift (length elementBytes heapCapacity : Nat)
    (heap : stackCapacity elementBytes < requested length elementBytes →
      requested length elementBytes ≤ heapCapacity) :
    max (length - length / 2) generalScratchLength ≤ selected length elementBytes heapCapacity := by
  have selectedFit := selected_covers_request length elementBytes heapCapacity heap
  exact max_le (le_trans (request_covers_half length elementBytes) selectedFit)
    (le_trans (request_covers_small_sort length elementBytes) selectedFit)

def normalEntry (key : T → K) (smallElement : Bool) (elementBytes heapCapacity : Nat)
    (entries : List T) (fits : entries.length < scaleBase) : List T :=
  if entries.length < 2 then entries
  else if entries.length ≤ 20 then RustInsertionSort.run (keyLess key) entries
  else
    sortModel key smallElement (decide (entries.length ≤ generalThreshold * 2)) entries
      (selected entries.length elementBytes heapCapacity) fits

theorem normalEntry_contract (key : T → K) (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (entries : List T)
    (fits : entries.length < scaleBase)
    (heap : stackCapacity elementBytes < requested entries.length elementBytes →
      requested entries.length elementBytes ≤ heapCapacity) :
    StableContract key entries
      (normalEntry key smallElement elementBytes heapCapacity entries fits) := by
  unfold normalEntry
  split
  · rename_i short
    exact ⟨List.Perm.refl _, short_pairwise key entries short, fun _ => rfl⟩
  · split
    · exact insertion_contract key entries
    · exact sortModel_contract key smallElement _ entries _ fits
        (le_trans (Nat.le_max_left _ _)
          (selected_covers_drift entries.length elementBytes heapCapacity heap))

end RegexRel.RustStableEntryWorkspace
