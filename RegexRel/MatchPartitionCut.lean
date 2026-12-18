module

public import RegexRel.RustBinarySearchOrder
public import RegexRel.RustAstAdapter

@[expose] public section
namespace RegexRel.MatchPartitionCut

open RustIntervals RustBinarySearchOrder

/-- Slice partitioning maps a successful predicate to Less, never Equal. -/
def compareStart (xs : List Interval) (value i : Nat) : Ordering :=
  if (xs.map Interval.lo).getD i 0 ≤ value then .lt else .gt

def insertion (xs : List Interval) (value : Nat) : Nat :=
  RustBinarySearch.after (RustBinarySearch.search (compareStart xs value) xs.length)

theorem starts_ordered {xs : List Interval} (wf : WellFormed xs) (sep : Separated xs) :
    (xs.map Interval.lo).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨before, later⟩ := List.pairwise_cons.mp sep
    refine List.pairwise_cons.mpr ⟨?_, ih (fun b hb => wf b (by simp [hb])) later⟩
    intro k hk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
    exact (wf a (by simp)).trans (Nat.le_of_lt (before b hb))

theorem exact_cut (xs : List Interval) (value : Nat)
    (wf : WellFormed xs) (sep : Separated xs) :
    insertion xs value = partitionPoint xs value := by
  apply RustBinarySearch.after_search_eq _ _ _ (partitionPoint_le xs value)
  intro i hi
  have h := getD_le_iff_lt_boundary (xs.map Interval.lo) value i
    (starts_ordered wf sep) (by simpa using hi)
  rw [boundary_map] at h
  simpa [compareStart, partitionPoint, startPrefix] using h

theorem safe_index (xs : List Interval) (value : Nat)
    (wf : WellFormed xs) (sep : Separated xs) :
    insertion xs value ≤ xs.length ∧
    (0 < insertion xs value → insertion xs value - 1 < xs.length) := by
  rw [exact_cut xs value wf sep]
  have h := partitionPoint_le xs value
  omega

end RegexRel.MatchPartitionCut
