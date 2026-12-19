module

public import RegexRel.MatchRelA3CharsetSetOpsRefine

@[expose] public section

namespace RegexRel.MatchRelA3Charset

namespace SetOpsControls

theorem changed_intersection_control :
    (pinnedIntersect.execute [⟨97, 99⟩] [⟨99, 101⟩]).toOption = some [⟨99, 99⟩] ∧
    (strictIntersect.execute [⟨97, 99⟩] [⟨99, 101⟩]).toOption = some [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem changed_subtract_control :
    (pinnedSubtract.execute [⟨97, 107⟩] [⟨100, 104⟩]).toOption = some [⟨97, 99⟩, ⟨105, 107⟩] ∧
    (noSuccessorSubtract.execute [⟨97, 107⟩] [⟨100, 104⟩]).toOption = some [⟨97, 99⟩, ⟨104, 107⟩] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Raw source intervals at the top u32 word require the strict source
headroom premise. Parser complement uses the smaller Unicode domain. -/
theorem saturated_word_control :
    let top := RustCharsetPrimitives.u32Max
    (pinnedSubtract.execute [⟨top, top⟩] [⟨top, top⟩]).toOption = some [⟨top, top⟩] := by
  decide +kernel

def classTest (subtract : SubtractProgram) (intersect : IntersectProgram) (negate : Bool) :
    Option Bool :=
  (prepareCapturedClass pinnedUnion subtract intersect .ascii negate [[⟨97, 97⟩]]).toOption.map
    (fun ranges => RustIntervals.test ranges (RustDebugChar.ofChar 'a'))

private theorem one_class_item :
    ClassProgram.accumulate pinnedUnion [] [[⟨97, 97⟩]] = .ok [⟨97, 97⟩] := by
  have small : ([] : List Interval).length + ([⟨97, 97⟩] : List Interval).length < 2^64 := by decide
  rw [ClassProgram.accumulate, pinned_union_exact _ _ small]
  simp only [RustCharsetUnion.union, RustCharsetUnion.selected]
  rfl

theorem class_call_mutation_controls :
    classTest pinnedSubtract pinnedIntersect false = some true ∧
    classTest pinnedSubtract strictIntersect false = some false ∧
    classTest pinnedSubtract pinnedIntersect true = some false ∧
    classTest noSuccessorSubtract pinnedIntersect true = some true := by
  simp only [classTest, prepareCapturedClass, one_class_item, Bind.bind, Except.bind, Except.mapError,
    pinnedClass, Bool.false_eq_true, ite_false, ite_true, clippedCaptured, complementCaptured,
    pinned_domain_exact, RustCharsetPrimitives.alphabetIntervals]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end SetOpsControls


end RegexRel.MatchRelA3Charset
