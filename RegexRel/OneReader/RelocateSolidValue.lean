import RegexRel.OneReader.RelocateFrame
import RegexRel.OneReader.GroupSccRepeatOldModel

/-! The actual parser results have no store references. The AST encoding
stores the children of a repeat in an owned node and the children of an
alternation or concatenation in an owned slice. -/
namespace RegexRel.OneReader.Relocate
open RustAstAdapter (Expr)
open ParserGroup (expr span modelKind modelValue modelValues)
set_option maxRecDepth 16000

private theorem charset_solid (xs : List Interval) : solid (CharSets.charset xs) = true := by
  change solidList (xs.map CharSets.interval) && true = true
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [solidList, CharSets.interval, solid] using ih

mutual
theorem modelValue_solid (e : Expr) : solid (modelValue e) = true := by
  cases e with
  | empty | literal | anchorStart | anchorEnd =>
    simp [modelValue, modelKind, expr, span, solid, solidList]
  | charSet set _ =>
    simp [modelValue, modelKind, expr, span, solid, solidList, charset_solid]
  | concat xs _ | alt xs _ =>
    simp [modelValue, modelKind, expr, span, solid, solidList, modelValues_solid xs]
  | «repeat» x _ hi _ =>
    have head := modelValue_solid x
    cases hi <;>
      simp [modelValue, modelKind, expr, span, ParserGroup.option, solid, solidList] at head ⊢ <;>
      exact head
termination_by sizeOf e
decreasing_by all_goals simp_wf; omega

theorem modelValues_solid (xs : List Expr) : solidList (modelValues xs) = true := by
  cases xs with
  | nil => simp [modelValues, solidList]
  | cons e es =>
    rw [modelValues]
    change solidList (modelValue e :: modelValues es) = true
    simp [solidList, modelValue_solid e, modelValues_solid es]
termination_by sizeOf xs
decreasing_by all_goals (simp_wf; first | done | omega)
end

theorem rawError_solid (e : MatchCLI.Rejection) : solid (Brace.rawError e) = true := by
  cases e <;> simp only [Brace.rawError] <;> split_ifs <;> rfl

theorem cursorResult_solid (v : Option RustParserStream.Entry) : solid (Cursor.result v) = true := by
  cases v <;> rfl

end RegexRel.OneReader.Relocate
