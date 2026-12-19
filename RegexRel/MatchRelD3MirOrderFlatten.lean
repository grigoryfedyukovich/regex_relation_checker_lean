module

public import RegexRel.MatchRelD3MirOrderRefine

@[expose] public section
namespace RegexRel.MatchRelD3MirOrder

open RustResidualAlgebra (Reg)

/-- The outer flatten call owns three initially empty sets. The raw-form
walk and HashSet iteration remain explicit callees. -/
structure FlattenCalls (Raw EpsilonMemo TailedMemo Seen : Type) where
  emptyEpsilon : EpsilonMemo
  emptyTailed : TailedMemo
  emptySeen : Seen
  walk : Raw → Reg → EpsilonMemo → TailedMemo → Seen → EpsilonMemo × TailedMemo × Seen
  collect : Seen → List Reg

def flatten {Raw EpsilonMemo TailedMemo Seen : Type} (image : Image)
    (calls : FlattenCalls Raw EpsilonMemo TailedMemo Seen) (root : Raw) : List Reg :=
  let (_,_,seen) := calls.walk root .eps calls.emptyEpsilon calls.emptyTailed calls.emptySeen
  sortSurvivors image (calls.collect seen)

/-- Evaluate the validated outer flatten body. Its output is the unique
canonical reading of the survivor set produced by the internal walk. -/
theorem captured_flatten_outer {Raw EpsilonMemo TailedMemo Seen : Type}
    (calls : FlattenCalls Raw EpsilonMemo TailedMemo Seen) (root : Raw) (rawParts : List Reg)
    (unique : (calls.collect (calls.walk root .eps calls.emptyEpsilon calls.emptyTailed calls.emptySeen).2.2).Nodup)
    (mem : ∀ key, key ∈ calls.collect
        (calls.walk root .eps calls.emptyEpsilon calls.emptyTailed calls.emptySeen).2.2 ↔
      key ∈ rawParts ∧ key ≠ .null) :
    flatten capturedOrder calls root = RustLinearForm.canonical rawParts :=
  captured_sort_refines rawParts _ unique mem

theorem rank_operand_changes_comparison :
    execute capturedOrder .null .eps = .lt ∧
    execute {capturedOrder with nullRank := 8} .null .eps = .gt ∧
    execute capturedOrder (.star .eps) (.atom []) = .gt ∧
    execute {capturedOrder with starRank := 1} (.star .eps) (.atom []) = .lt := by
  constructor
  · rw [execute.eq_def]; rfl
  constructor
  · rw [execute.eq_def]; rfl
  constructor <;> rw [execute.eq_def] <;> rfl

end RegexRel.MatchRelD3MirOrder
