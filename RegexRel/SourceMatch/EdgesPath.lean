module

public import RegexRel.SourceMatch.NfaPin
public import RegexRel.SourceMatch.EdgesScan

/-!
# From nested iterator observations to the captured control flow

An ordinary step never takes bb7, even when every transition misses or
all seed targets are duplicates. The last edge returns to the inner
iterator and the last inner poll returns to the outer iterator.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Edges

/-- A path starts at the supplied block. It consumes all successor
labels, and may stop only at a terminator without a local successor. -/
def Path (body : Nat) : Nat → List Nat → Prop
  | start, [] => NfaPin.succ body start = []
  | start, next :: rest => next ∈ NfaPin.succ body start ∧ Path body next rest

theorem row_path (path : List Arm) (tail : List Nat) (done : Path 3 5 tail) :
    Path 3 11 (rowBlocks path ++ 5 :: tail) := by
  have first (path : List Arm) : ∃ rest, rowBlocks path = 12 :: rest := by
    cases path <;> exact ⟨_,rfl⟩
  induction path with
  | nil => exact ⟨by decide, by decide, by decide, done⟩
  | cons arm rest ih =>
    obtain ⟨xs, eq⟩ := first rest
    rw [eq, List.cons_append, Path] at ih
    rw [rowBlocks, eq]
    cases arm
    · exact ⟨by decide, by decide, by decide, by decide, by decide, ih.2⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ih.2⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, ih.2⟩

theorem outer_path (trace : List (List Arm)) : Path 3 4 (outerBlocks trace) := by
  induction trace with
  | nil => exact ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩
  | cons path tail ih =>
    have first : ∃ rest, outerBlocks tail = 5 :: rest := by
      cases tail <;> exact ⟨_,rfl⟩
    obtain ⟨rest,eq⟩ := first
    rw [eq,Path] at ih
    rw [outerBlocks, eq, List.append_assoc]
    exact ⟨by decide, by decide, by decide, by decide, by decide, row_path path rest ih.2⟩

theorem step_path (trace : List (List Arm)) :
    Path 3 0 (blocks trace).tail ∧ 7 ∉ blocks trace := by
  refine ⟨⟨by decide, by decide, by decide, by decide, outer_path trace⟩, ?_⟩
  have row_safe (path : List Arm) : 7 ∉ rowBlocks path := by
    induction path with
    | nil => decide
    | cons arm tail ih => cases arm <;> simp [rowBlocks,Arm.blocks,ih]
  have outer_safe : 7 ∉ outerBlocks trace := by
    induction trace with
    | nil => decide
    | cons path tail ih => simp [outerBlocks, row_safe, ih]
  simp [blocks, outer_safe]

end RegexRel.SourceMatch.Edges
