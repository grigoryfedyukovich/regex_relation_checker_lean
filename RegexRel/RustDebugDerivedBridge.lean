module

public import RegexRel.RustDebugLayout
public import RegexRel.RustDebugDerived

@[expose] public section

/-!
# Derived builder output agrees with the canonical atom grammar

The independent source-shaped builder traversal is related structurally to the
previously verified typed grammar, including nested Expr records, interval
vectors and optional repetition bounds. Spans are cleared before formatting,
as in Fix04's structural_key.
-/

namespace RegexRel.RustDebugDerivedBridge

open RustAstAdapter (Expr Span zeroSpan)
open RustDebugAtoms (Atom)
open RustDebugTokens (Word)
open RustDebugLayout
open RustDebugDerived
open RustDebugText (renderChars)

theorem word_chars_ne_nil (name : Word) : name.spelling.toList ≠ [] := by
  cases name <;> decide

theorem commaChars_eq_joined (values : List (List Char)) :
    commaChars values = RustDebugBuilder.joined values := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
      cases rest with
      | nil => simp [commaChars, RustDebugBuilder.joined, RustDebugBuilder.joinedTail]
      | cons second tail =>
          rw [commaChars]
          rw [ih]
          simp [RustDebugBuilder.joined, RustDebugBuilder.joinedTail]

theorem render_tuple_builder (policy : Scalar → Bool) (name : Word) (value : List Atom)
    (h : Closed value) :
    renderChars policy (tupleAtoms name value) =
      RustDebugBuilder.tupleChars name.spelling.toList [renderChars policy value] := by
  rw [render_tupleAtoms policy name value h,
    RustDebugBuilder.tupleChars_singleton _ _ (word_chars_ne_nil name)]

theorem render_list_builder (policy : Scalar → Bool) (values : List (List Atom))
    (h : ∀ atoms ∈ values, Closed atoms) :
    renderChars policy (listAtoms values) =
      RustDebugBuilder.listChars (values.map (renderChars policy)) := by
  rw [render_listAtoms policy values h, commaChars_eq_joined]
  rfl

theorem render_record_builder (policy : Scalar → Bool) (name : Word)
    (fields : List (Word × List Atom)) (h : ∀ field ∈ fields, Closed field.2) :
    renderChars policy (recordAtoms name fields) =
      RustDebugBuilder.recordChars name.spelling.toList
        (fields.map (fun field => (field.1.spelling.toList, renderChars policy field.2))) := by
  cases fields with
  | nil => simp [recordAtoms, renderChars, RustDebugAtoms.encode]
  | cons field fields =>
      rw [render_recordAtoms policy name field fields h, commaChars_eq_joined]
      simp only [List.map_cons, RustDebugBuilder.recordChars, RustDebugBuilder.joined,
        RustDebugBuilder.fieldChars, List.map_map, Function.comp_def, List.append_assoc]

theorem optionAtoms_closed (value : Option Nat) : Closed (RustDebugAtomize.optionAtoms value) := by
  cases value with
  | none => exact closed_word .None
  | some value => exact tupleAtoms_closed .Some [.number value]

theorem intervalAtoms_eq_record (interval : Interval) :
    RustDebugAtomize.intervalAtoms interval = recordAtoms .Interval
      [(.start, [.number interval.lo]), (.endField, [.number interval.hi])] := rfl

theorem intervalAtoms_closed (interval : Interval) :
    Closed (RustDebugAtomize.intervalAtoms interval) := by
  rw [intervalAtoms_eq_record]
  exact recordAtoms_closed _ _

theorem intervals_body_eq (first : Interval) (rest : List Interval) :
    RustDebugAtomize.intervalAtoms first ++ RustDebugAtomize.intervalsTailAtoms rest =
      commaAtoms ((first :: rest).map RustDebugAtomize.intervalAtoms) ++ [.punct .rBracket] := by
  induction rest generalizing first with
  | nil => simp [RustDebugAtomize.intervalsTailAtoms, commaAtoms]
  | cons second tail ih =>
      simpa only [List.map_cons, commaAtoms, RustDebugAtomize.intervalsTailAtoms,
        List.cons_append, List.append_assoc] using
        congrArg (fun atoms => RustDebugAtomize.intervalAtoms first ++ .punct .comma :: atoms)
          (ih second)

theorem intervalsAtoms_eq_list (intervals : List Interval) :
    RustDebugAtomize.intervalsAtoms intervals =
      listAtoms (intervals.map RustDebugAtomize.intervalAtoms) := by
  cases intervals with
  | nil => rfl
  | cons first rest =>
      simpa only [RustDebugAtomize.intervalsAtoms, listAtoms, List.cons_append,
        List.nil_append, List.append_assoc] using
        congrArg (fun atoms => .punct .lBracket :: atoms) (intervals_body_eq first rest)

theorem setAtoms_eq_record (intervals : List Interval) :
    RustDebugAtomize.setAtoms intervals =
      recordAtoms .CharSet [(.intervals, listAtoms (intervals.map RustDebugAtomize.intervalAtoms))] := by
  simp [RustDebugAtomize.setAtoms, intervalsAtoms_eq_list, recordAtoms,
    commaAtoms, fieldAtoms]

theorem setAtoms_closed (intervals : List Interval) :
    Closed (RustDebugAtomize.setAtoms intervals) := by
  rw [setAtoms_eq_record]
  exact recordAtoms_closed _ _

theorem zeroSpanAtoms_eq_record : RustDebugAtomize.zeroSpanAtoms =
    recordAtoms .Span [(.start, [.number 0]), (.endField, [.number 0])] := rfl

theorem zeroSpanAtoms_closed : Closed RustDebugAtomize.zeroSpanAtoms := by
  rw [zeroSpanAtoms_eq_record]
  exact recordAtoms_closed _ _

theorem exprAtoms_eq_record (r : Expr) : RustDebugAtomize.exprAtoms r =
    recordAtoms .Expr [(.kind, RustDebugAtomize.atoms r), (.span, RustDebugAtomize.zeroSpanAtoms)] := by
  simp [RustDebugAtomize.exprAtoms, RustDebugAtomize.exprPrefixAtoms,
    RustDebugAtomize.exprTailAtoms, recordAtoms, commaAtoms, fieldAtoms, List.append_assoc]

theorem exprAtoms_closed (r : Expr) : Closed (RustDebugAtomize.exprAtoms r) := by
  rw [exprAtoms_eq_record]
  exact recordAtoms_closed _ _

theorem atomsMembers_eq_comma (rs : List Expr) : RustDebugAtomize.atomsMembers rs =
    commaAtoms (rs.map RustDebugAtomize.exprAtoms) ++ [.punct .rBracket] := by
  induction rs with
  | nil => simp [RustDebugAtomize.atomsMembers, commaAtoms]
  | cons r rs ih =>
      rw [RustDebugAtomize.atomsMembers_cons, List.map_cons]
      cases rs with
      | nil => simp [commaAtoms]
      | cons next rest =>
          rw [commaAtoms.eq_def]
          change RustDebugAtomize.exprAtoms r ++
              (.punct .comma :: RustDebugAtomize.atomsMembers (next :: rest)) =
            (RustDebugAtomize.exprAtoms r ++
              (.punct .comma :: commaAtoms ((next :: rest).map RustDebugAtomize.exprAtoms))) ++
              [.punct .rBracket]
          rw [ih]
          simp only [List.cons_append, List.append_assoc]

theorem atomsMembers_eq_list (rs : List Expr) :
    .punct .lBracket :: RustDebugAtomize.atomsMembers rs =
      listAtoms (rs.map RustDebugAtomize.exprAtoms) := by
  rw [atomsMembers_eq_comma]
  rfl

theorem atoms_concat_eq_tuple (rs : List Expr) (span : Span) :
    RustDebugAtomize.atoms (.concat rs span) =
      tupleAtoms .Concat (listAtoms (rs.map RustDebugAtomize.exprAtoms)) := by
  rw [← atomsMembers_eq_list]
  simp [RustDebugAtomize.atoms, tupleAtoms]

theorem atoms_alt_eq_tuple (rs : List Expr) (span : Span) :
    RustDebugAtomize.atoms (.alt rs span) =
      tupleAtoms .Alt (listAtoms (rs.map RustDebugAtomize.exprAtoms)) := by
  rw [← atomsMembers_eq_list]
  simp [RustDebugAtomize.atoms, tupleAtoms]

theorem atoms_repeat_eq_record (body : Expr) (lo : Nat) (hi : Option Nat) (span : Span) :
    RustDebugAtomize.atoms (.repeat body lo hi span) = recordAtoms .Repeat
      [(.expr, RustDebugAtomize.exprAtoms body), (.min, [.number lo]),
       (.max, RustDebugAtomize.optionAtoms hi)] := by
  simp [RustDebugAtomize.atoms, RustDebugAtomize.exprAtoms, recordAtoms,
    commaAtoms, fieldAtoms, List.append_assoc]

theorem atoms_closed (r : Expr) : Closed (RustDebugAtomize.atoms r) := by
  cases r with
  | empty span =>
      rw [RustDebugAtomize.atoms]
      exact closed_word .Empty
  | literal value span =>
      rw [RustDebugAtomize.atoms]
      exact tupleAtoms_closed .Literal [.character value]
  | charSet set span =>
      rw [RustDebugAtomize.atoms]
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
      rw [RustDebugAtomize.atoms]
      exact closed_word .AnchorStart
  | anchorEnd span =>
      rw [RustDebugAtomize.atoms]
      exact closed_word .AnchorEnd

theorem render_number (policy : Scalar → Bool) (value : Nat) :
    renderChars policy [.number value] = (codecPrimitives policy).decimal value := by
  simp [renderChars, RustDebugAtoms.encode, codecPrimitives]

theorem render_character (policy : Scalar → Bool) (value : Scalar) :
    renderChars policy [.character value] = (codecPrimitives policy).character value := by
  simp [renderChars, RustDebugAtoms.encode, codecPrimitives]

theorem render_option (policy : Scalar → Bool) (value : Option Nat) :
    renderChars policy (RustDebugAtomize.optionAtoms value) = optionChars (codecPrimitives policy) value := by
  cases value with
  | none => simp [RustDebugAtomize.optionAtoms, optionChars, renderChars,
      RustDebugAtoms.encode, Word.spelling]
  | some value =>
      have h := render_tuple_builder policy .Some [.number value] (closed_number value)
      simpa only [RustDebugAtomize.optionAtoms, tupleAtoms, Word.spelling,
        render_number, optionChars, List.cons_append, List.nil_append] using h

theorem render_interval (policy : Scalar → Bool) (interval : Interval) :
    renderChars policy (RustDebugAtomize.intervalAtoms interval) =
      intervalChars (codecPrimitives policy) interval := by
  rw [intervalAtoms_eq_record, render_record_builder policy]
  · simp only [List.map_cons, List.map_nil, render_number, Word.spelling, intervalChars]
  · intro field hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact closed_number _

theorem render_set (policy : Scalar → Bool) (intervals : List Interval) :
    renderChars policy (RustDebugAtomize.setAtoms intervals) = setChars (codecPrimitives policy) intervals := by
  rw [setAtoms_eq_record, render_record_builder policy]
  · simp only [List.map_cons, List.map_nil, Word.spelling]
    rw [render_list_builder policy _ (by
      intro atoms hm
      obtain ⟨interval, _, rfl⟩ := List.mem_map.mp hm
      exact intervalAtoms_closed interval)]
    simp only [List.map_map, Function.comp_def, render_interval, setChars]
  · intro field hf
    simp only [List.mem_singleton] at hf
    subst field
    exact listAtoms_closed _

theorem render_zeroSpan (policy : Scalar → Bool) :
    renderChars policy RustDebugAtomize.zeroSpanAtoms = spanChars (codecPrimitives policy) zeroSpan := by
  rw [zeroSpanAtoms_eq_record, render_record_builder policy]
  · simp only [List.map_cons, List.map_nil, render_number, Word.spelling, spanChars, zeroSpan]
  · intro field hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact closed_number _

theorem render_exprAtoms (policy : Scalar → Bool) (r : Expr) :
    renderChars policy (RustDebugAtomize.exprAtoms r) =
      RustDebugBuilder.recordChars "Expr".toList
        [("kind".toList, renderChars policy (RustDebugAtomize.atoms r)),
         ("span".toList, spanChars (codecPrimitives policy) zeroSpan)] := by
  rw [exprAtoms_eq_record, render_record_builder policy]
  · simp only [List.map_cons, List.map_nil, Word.spelling, render_zeroSpan]
  · intro field hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact atoms_closed r
    · exact zeroSpanAtoms_closed

/-- Independent builder traversal and token-based rendering agree on every
canonicalized expression. No output-equality hypothesis is supplied. -/
theorem kindChars_key_eq_renderChars (policy : Scalar → Bool) (r : Expr) :
    kindChars (codecPrimitives policy) (RustSourceKey.key r) =
      renderChars policy (RustDebugAtomize.atoms r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => exprsChars (codecPrimitives policy) (rs.map RustSourceKey.key) =
        rs.map (fun r => renderChars policy (RustDebugAtomize.exprAtoms r))) with
  | empty span | anchorStart span | anchorEnd span =>
      simp [RustSourceKey.key, RustSourceKey.zeroSpans, kindChars,
        RustDebugAtomize.atoms, renderChars, RustDebugAtoms.encode, Word.spelling]
  | literal value span =>
      have h := render_tuple_builder policy .Literal [.character value] (closed_character value)
      simpa only [RustSourceKey.key, RustSourceKey.zeroSpans, kindChars,
        RustDebugAtomize.atoms, tupleAtoms, Word.spelling, render_character,
        List.cons_append, List.nil_append] using h.symm
  | charSet set span =>
      have h := render_tuple_builder policy .CharSet (RustDebugAtomize.setAtoms set.val)
        (setAtoms_closed set.val)
      simpa only [RustSourceKey.key, RustSourceKey.zeroSpans, kindChars,
        RustDebugAtomize.atoms, tupleAtoms, Word.spelling, render_set] using h.symm
  | concat parts span ih =>
      rw [RustSourceKey.key, RustSourceKey.zeroSpans, kindChars]
      change RustDebugBuilder.tupleChars "Concat".toList
        [RustDebugBuilder.listChars (exprsChars (codecPrimitives policy) (parts.map RustSourceKey.key))] = _
      rw [atoms_concat_eq_tuple, render_tuple_builder policy _ _ (listAtoms_closed _),
        render_list_builder policy _ (by
          intro atoms hm
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
          exact exprAtoms_closed r), ih]
      simp only [Word.spelling, List.map_map, Function.comp_def]
  | alt parts span ih =>
      rw [RustSourceKey.key, RustSourceKey.zeroSpans, kindChars]
      change RustDebugBuilder.tupleChars "Alt".toList
        [RustDebugBuilder.listChars (exprsChars (codecPrimitives policy) (parts.map RustSourceKey.key))] = _
      rw [atoms_alt_eq_tuple, render_tuple_builder policy _ _ (listAtoms_closed _),
        render_list_builder policy _ (by
          intro atoms hm
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
          exact exprAtoms_closed r), ih]
      simp only [Word.spelling, List.map_map, Function.comp_def]
  | «repeat» body lo hi span ih =>
      rw [atoms_repeat_eq_record, render_record_builder policy]
      · simp only [RustSourceKey.key, RustSourceKey.zeroSpans, kindChars,
          RustSourceKey.span_zeroSpans, List.map_cons, List.map_nil, Word.spelling,
          render_number, render_option, render_exprAtoms]
        rw [show kindChars (codecPrimitives policy) (RustSourceKey.zeroSpans body) =
          renderChars policy (RustDebugAtomize.atoms body) from ih]
      · intro field hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact exprAtoms_closed body
        · exact closed_number lo
        · exact optionAtoms_closed hi
  | nil => simp [exprsChars]
  | cons r rs ihr ihs =>
      rw [List.map_cons, exprsChars, List.map_cons, ihr, ihs, render_exprAtoms policy r]
      simp only [RustSourceKey.key, RustSourceKey.span_zeroSpans]

theorem source_kindChars_key_eq_renderChars (r : Expr) :
    kindChars sourcePrimitives (RustSourceKey.key r) =
      renderChars RustUnicodeSearchClassifier.binaryPolicy (RustDebugAtomize.atoms r) := by
  rw [sourcePrimitives_eq_codec]
  exact kindChars_key_eq_renderChars _ r

end RegexRel.RustDebugDerivedBridge
