module
public import RegexRel.SourceMatch.Trust.MirShorthandAdmission14

/-! Complete selected character-set region admission: extends the earlier
set wrappers with dot and the shorthand constructor families. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.TypedCharsetRegions14

structure Image (rows : List String) where
  base : TypedReleaseRegions14.Image rows
  dot : MirDotAdmission14.Image rows
  shorthand : MirShorthandAdmission14.Image rows

def load (rows : List String) : Option (Image rows) := do
  return ⟨← TypedReleaseRegions14.load rows,← MirDotAdmission14.load rows,← MirShorthandAdmission14.load rows⟩

theorem loaded {im : Image rows} (accepted : load rows = some im) :
    TypedReleaseRegions14.load rows = some im.base ∧ MirDotAdmission14.load rows = some im.dot ∧
      MirShorthandAdmission14.load rows = some im.shorthand := by
  unfold load at accepted
  obtain ⟨base,hb,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨dot,hd,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨shorthand,hs,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  cases accepted
  exact ⟨hb,hd,hs⟩

def Image.Checked (im : Image rows) : Prop :=
  im.base.Checked ∧
  (∀ t ∈ MirDotAdmission14.templates,MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirShorthandAdmission14.templates,MirCursorAdmission14.BoundTemplate rows t)

theorem Image.checked (im : Image rows) : im.Checked := ⟨im.base.checked,im.dot.bound,im.shorthand.bound⟩

theorem refuses_dot (rows : List String) (bad : MirDotAdmission14.load rows = none) : load rows = none := by
  cases h : load rows with
  | none => rfl
  | some im => have ok := (loaded h).2.1; rw [bad] at ok; contradiction

theorem refuses_shorthand (rows : List String) (bad : MirShorthandAdmission14.load rows = none) : load rows = none := by
  cases h : load rows with
  | none => rfl
  | some im => have ok := (loaded h).2.2; rw [bad] at ok; contradiction

end RegexRel.SourceMatch.Trust.TypedCharsetRegions14
