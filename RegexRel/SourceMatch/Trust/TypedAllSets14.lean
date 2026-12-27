module
public import RegexRel.SourceMatch.Trust.TypedSetRegions14
public import RegexRel.SourceMatch.Trust.MirIntersectAdmission14
public import RegexRel.SourceMatch.Trust.MirSubtractAdmission14

/-! A single capture-indexed image for the cursor, constructors, normalize,
lookup, enum callers, union, intersection and subtraction regions. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.TypedAllSets14

structure Image (rows : List String) where
  base : TypedSetRegions14.Image rows
  intersection : MirIntersectAdmission14.Image rows
  subtraction : MirSubtractAdmission14.Image rows

def load (rows : List String) : Option (Image rows) := do
  let base ← TypedSetRegions14.load rows
  let intersection ← MirIntersectAdmission14.load rows
  let subtraction ← MirSubtractAdmission14.load rows
  return ⟨base,intersection,subtraction⟩

theorem loaded {im : Image rows} (accepted : load rows = some im) :
    TypedSetRegions14.load rows = some im.base ∧
    MirIntersectAdmission14.load rows = some im.intersection ∧
    MirSubtractAdmission14.load rows = some im.subtraction := by
  unfold load at accepted
  cases a : TypedSetRegions14.load rows <;> simp [a] at accepted
  rename_i base
  cases b : MirIntersectAdmission14.load rows <;> simp [b] at accepted
  rename_i intersection
  cases c : MirSubtractAdmission14.load rows <;> simp [c] at accepted
  rename_i subtraction
  cases accepted
  exact ⟨rfl,rfl,rfl⟩

theorem refuses_intersection (rows : List String) (bad : MirIntersectAdmission14.load rows = none) :
    load rows = none := by
  unfold load
  cases a : TypedSetRegions14.load rows <;> simp [a,bad]

theorem refuses_subtraction (rows : List String) (bad : MirSubtractAdmission14.load rows = none) :
    load rows = none := by
  unfold load
  cases a : TypedSetRegions14.load rows <;> simp [a]
  cases b : MirIntersectAdmission14.load rows <;> simp [b,bad]

theorem refuses_base (rows : List String) (bad : TypedSetRegions14.load rows = none) :
    load rows = none := by simp [load,bad]

end RegexRel.SourceMatch.Trust.TypedAllSets14
