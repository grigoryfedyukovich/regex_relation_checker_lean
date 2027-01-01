import RegexRel.OneReader.RelationAlphabetRepresentativeRun
import RegexRel.RustSearchExpand

namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture RustIntervals
open RustAstAdapter (CheckedSet)
open RustNfaRepresentatives (sortedBoundaries)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

private theorem char_list_inj {xs ys : List Char} (h : xs.map Char.toNat = ys.map Char.toNat) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      exact congrArg₂ List.cons (Char.toNat_inj.mp h.1) (ih h.2)

private theorem expand_values (labels : List CheckedSet) :
    ((RustSearchExpand.representatives labels).map RustDebugChar.toChar).map Char.toNat =
      RustNfaRepresentatives.representatives labels := by
  simp [RustSearchExpand.representatives,List.map_map,Function.comp_def,List.attach_map_val]

/-- Convert the checked scalar filter to the preexisting source search
expander, independently of the loop that computes the sorted boundaries. -/
theorem scalar_model (labels : List CheckedSet) :
    modelChars (labels.map Subtype.val) (sortedBoundaries labels) =
      (RustSearchExpand.representatives labels).map RustDebugChar.toChar := by
  apply char_list_inj
  rw [expand_values,modelChars_values]
  simp [RustNfaRepresentatives.representatives,List.any_map,Function.comp_def]

end RegexRel.OneReader.RelationAlphabet
