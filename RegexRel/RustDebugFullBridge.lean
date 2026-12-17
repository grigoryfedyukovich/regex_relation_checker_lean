module

public import RegexRel.RustDebugFullAtoms
public import RegexRel.RustDebugDerivedBridge
public import RegexRel.RustDebugExecution

@[expose] public section

/-!
# Ordinary Debug output with every source span

The independent builder traversal agrees with the complete typed atom grammar
before any span is cleared. This is the formatter used by the normalizer's
comparison of complete `Expr` values. The canonical structural-key formatter
proved in Stage 34 has a different, explicitly span-cleared input.
-/

namespace RegexRel.RustDebugFullBridge

open RustAstAdapter (Expr Span)
open RustDebugAtoms (Atom)
open RustDebugTokens (Word)
open RustDebugLayout
open RustDebugDerived
open RustDebugDerivedBridge
open RustDebugText (renderChars)

theorem spanAtoms_eq_record (span : Span) : RustDebugFullAtoms.spanAtoms span =
    recordAtoms .Span [(.start, [.number span.start]), (.endField, [.number span.stop])] := rfl

theorem spanAtoms_closed (span : Span) : Closed (RustDebugFullAtoms.spanAtoms span) := by
  rw [spanAtoms_eq_record]
  exact recordAtoms_closed _ _

theorem exprAtoms_eq_record (r : Expr) : RustDebugFullAtoms.exprAtoms r =
    recordAtoms .Expr [(.kind, RustDebugFullAtoms.atoms r),
      (.span, RustDebugFullAtoms.spanAtoms r.span)] := by
  simp [RustDebugFullAtoms.exprAtoms, RustDebugFullAtoms.exprPrefixAtoms,
    RustDebugAtomize.exprPrefixAtoms, RustDebugFullAtoms.exprTailAtoms,
    recordAtoms, commaAtoms, fieldAtoms, List.append_assoc]

theorem exprAtoms_closed (r : Expr) : Closed (RustDebugFullAtoms.exprAtoms r) := by
  rw [exprAtoms_eq_record]
  exact recordAtoms_closed _ _

theorem atomsMembers_eq_comma (rs : List Expr) : RustDebugFullAtoms.atomsMembers rs =
    commaAtoms (rs.map RustDebugFullAtoms.exprAtoms) ++ [.punct .rBracket] := by
  induction rs with
  | nil => simp [RustDebugFullAtoms.atomsMembers, commaAtoms]
  | cons r rs ih =>
      rw [RustDebugFullAtoms.atomsMembers_cons, List.map_cons]
      cases rs with
      | nil => simp [commaAtoms]
      | cons next rest =>
          rw [commaAtoms.eq_def]
          change RustDebugFullAtoms.exprAtoms r ++
              (.punct .comma :: RustDebugFullAtoms.atomsMembers (next :: rest)) =
            (RustDebugFullAtoms.exprAtoms r ++
              (.punct .comma :: commaAtoms ((next :: rest).map RustDebugFullAtoms.exprAtoms))) ++
              [.punct .rBracket]
          rw [ih]
          simp only [List.cons_append, List.append_assoc]

theorem atomsMembers_eq_list (rs : List Expr) :
    .punct .lBracket :: RustDebugFullAtoms.atomsMembers rs =
      listAtoms (rs.map RustDebugFullAtoms.exprAtoms) := by
  rw [atomsMembers_eq_comma]
  rfl

theorem atoms_concat_eq_tuple (rs : List Expr) (span : Span) :
    RustDebugFullAtoms.atoms (.concat rs span) =
      tupleAtoms .Concat (listAtoms (rs.map RustDebugFullAtoms.exprAtoms)) := by
  rw [← atomsMembers_eq_list]
  simp [RustDebugFullAtoms.atoms, tupleAtoms]

theorem atoms_alt_eq_tuple (rs : List Expr) (span : Span) :
    RustDebugFullAtoms.atoms (.alt rs span) =
      tupleAtoms .Alt (listAtoms (rs.map RustDebugFullAtoms.exprAtoms)) := by
  rw [← atomsMembers_eq_list]
  simp [RustDebugFullAtoms.atoms, tupleAtoms]

theorem atoms_repeat_eq_record (body : Expr) (lo : Nat) (hi : Option Nat) (span : Span) :
    RustDebugFullAtoms.atoms (.repeat body lo hi span) = recordAtoms .Repeat
      [(.expr, RustDebugFullAtoms.exprAtoms body), (.min, [.number lo]),
       (.max, RustDebugAtomize.optionAtoms hi)] := by
  simp [RustDebugFullAtoms.atoms, RustDebugFullAtoms.exprAtoms, recordAtoms,
    commaAtoms, fieldAtoms, List.append_assoc]

theorem atoms_closed (r : Expr) : Closed (RustDebugFullAtoms.atoms r) := by
  cases r with
  | empty span =>
      rw [RustDebugFullAtoms.atoms]
      exact closed_word .Empty
  | literal value span =>
      rw [RustDebugFullAtoms.atoms]
      exact tupleAtoms_closed .Literal [.character value]
  | charSet set span =>
      rw [RustDebugFullAtoms.atoms]
      exact tupleAtoms_closed .CharSet (RustDebugAtomize.setAtoms set.val)
  | concat parts span =>
      rw [atoms_concat_eq_tuple]
      exact tupleAtoms_closed _ _
  | alt parts span =>
      rw [atoms_alt_eq_tuple]
      exact tupleAtoms_closed _ _
  | «repeat» body lo hi span =>
      rw [atoms_repeat_eq_record]
      exact recordAtoms_closed _ _
  | anchorStart span =>
      rw [RustDebugFullAtoms.atoms]
      exact closed_word .AnchorStart
  | anchorEnd span =>
      rw [RustDebugFullAtoms.atoms]
      exact closed_word .AnchorEnd

theorem render_span (policy : Scalar → Bool) (span : Span) :
    renderChars policy (RustDebugFullAtoms.spanAtoms span) =
      spanChars (codecPrimitives policy) span := by
  rw [spanAtoms_eq_record, render_record_builder policy]
  · simp only [List.map_cons, List.map_nil, render_number, Word.spelling, spanChars]
  · intro field hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact closed_number _

theorem render_exprAtoms (policy : Scalar → Bool) (r : Expr) :
    renderChars policy (RustDebugFullAtoms.exprAtoms r) =
      RustDebugBuilder.recordChars "Expr".toList
        [("kind".toList, renderChars policy (RustDebugFullAtoms.atoms r)),
         ("span".toList, spanChars (codecPrimitives policy) r.span)] := by
  rw [exprAtoms_eq_record, render_record_builder policy]
  · simp only [List.map_cons, List.map_nil, Word.spelling, render_span]
  · intro field hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact atoms_closed r
    · exact spanAtoms_closed r.span

/-- Every stored span survives this structural correspondence. -/
theorem kindChars_eq_renderChars (policy : Scalar → Bool) (r : Expr) :
    kindChars (codecPrimitives policy) r =
      renderChars policy (RustDebugFullAtoms.atoms r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => exprsChars (codecPrimitives policy) rs =
        rs.map (fun r => renderChars policy (RustDebugFullAtoms.exprAtoms r))) with
  | empty span | anchorStart span | anchorEnd span =>
      simp [kindChars, RustDebugFullAtoms.atoms, renderChars,
        RustDebugAtoms.encode, Word.spelling]
  | literal value span =>
      have h := render_tuple_builder policy .Literal [.character value] (closed_character value)
      simpa only [kindChars, RustDebugFullAtoms.atoms, tupleAtoms, Word.spelling,
        render_character, List.cons_append, List.nil_append] using h.symm
  | charSet set span =>
      have h := render_tuple_builder policy .CharSet (RustDebugAtomize.setAtoms set.val)
        (setAtoms_closed set.val)
      simpa only [kindChars, RustDebugFullAtoms.atoms, tupleAtoms, Word.spelling,
        render_set] using h.symm
  | concat parts span ih =>
      rw [kindChars]
      rw [atoms_concat_eq_tuple, render_tuple_builder policy _ _ (listAtoms_closed _),
        render_list_builder policy _ (by
          intro atoms hm
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
          exact exprAtoms_closed r), ih]
      simp only [Word.spelling, List.map_map, Function.comp_def]
  | alt parts span ih =>
      rw [kindChars]
      rw [atoms_alt_eq_tuple, render_tuple_builder policy _ _ (listAtoms_closed _),
        render_list_builder policy _ (by
          intro atoms hm
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
          exact exprAtoms_closed r), ih]
      simp only [Word.spelling, List.map_map, Function.comp_def]
  | «repeat» body lo hi span ih =>
      rw [atoms_repeat_eq_record, render_record_builder policy]
      · simp only [kindChars, List.map_cons, List.map_nil, Word.spelling,
          render_number, render_option, render_exprAtoms]
        rw [ih]
      · intro field hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact exprAtoms_closed body
        · exact closed_number lo
        · exact optionAtoms_closed hi
  | nil => simp [exprsChars]
  | cons r rs ihr ihs =>
      rw [exprsChars, List.map_cons, ihr, ihs, render_exprAtoms policy r]

theorem exprChars_eq_renderChars (policy : Scalar → Bool) (r : Expr) :
    exprChars (codecPrimitives policy) r =
      renderChars policy (RustDebugFullAtoms.exprAtoms r) := by
  rw [render_exprAtoms, exprChars, kindChars_eq_renderChars]

theorem source_kindChars_eq_renderChars (r : Expr) :
    kindChars sourcePrimitives r =
      renderChars RustUnicodeSearchClassifier.binaryPolicy (RustDebugFullAtoms.atoms r) := by
  rw [sourcePrimitives_eq_codec]
  exact kindChars_eq_renderChars _ r

theorem source_exprChars_eq_renderChars (r : Expr) :
    exprChars sourcePrimitives r =
      renderChars RustUnicodeSearchClassifier.binaryPolicy (RustDebugFullAtoms.exprAtoms r) := by
  rw [sourcePrimitives_eq_codec]
  exact exprChars_eq_renderChars _ r

/-- Successful callback execution emits exactly the complete grammar text. -/
theorem emitExpr_source_render (r : Expr) (before : List Char) :
    RustDebugExecution.emitExpr RustDebugBuilder.appendWriter
      (RustDebugExecution.appendLeaves sourcePrimitives) r before =
        .ok (before ++ renderChars RustUnicodeSearchClassifier.binaryPolicy
          (RustDebugFullAtoms.exprAtoms r)) := by
  rw [RustDebugExecution.emitExpr_append, source_exprChars_eq_renderChars]

theorem emitKind_source_render (r : Expr) (before : List Char) :
    RustDebugExecution.emitKind RustDebugBuilder.appendWriter
      (RustDebugExecution.appendLeaves sourcePrimitives) r before =
        .ok (before ++ renderChars RustUnicodeSearchClassifier.binaryPolicy
          (RustDebugFullAtoms.atoms r)) := by
  rw [RustDebugExecution.emitKind_append, source_kindChars_eq_renderChars]

end RegexRel.RustDebugFullBridge
