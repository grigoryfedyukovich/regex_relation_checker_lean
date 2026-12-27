module

public import RegexRel.SourceMatch.Trust.MirAlphabetAdmission14
public import RegexRel.SourceMatch.Trust.MirSetTransfer14

/-! Stronger local admission suitable for carrying by a command release
certificate. Every body is tied to the same capture rows. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.TypedReleaseRegions14

structure Image (rows : List String) where
  base : TypedAllSets14.Image rows
  alphabet : MirAlphabetAdmission14.Image rows

def load (rows : List String) : Option (Image rows) := do
  return ⟨← TypedAllSets14.load rows,← MirAlphabetAdmission14.load rows⟩

theorem loaded {im : Image rows} (accepted : load rows = some im) :
    TypedAllSets14.load rows = some im.base ∧ MirAlphabetAdmission14.load rows = some im.alphabet := by
  unfold load at accepted
  obtain ⟨base,hb,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨alphabet,ha,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  cases accepted
  exact ⟨hb,ha⟩

theorem refuses_base (rows : List String) (bad : TypedAllSets14.load rows = none) : load rows = none := by
  simp [load,bad]

theorem refuses_alphabet (rows : List String) (bad : MirAlphabetAdmission14.load rows = none) : load rows = none := by
  cases h : load rows with
  | none => rfl
  | some im => have ok := (loaded h).2; rw [bad] at ok; contradiction

def Image.Checked (im : Image rows) : Prop :=
  im.base.base.Checked ∧
  (∀ t ∈ MirIntersectAdmission14.templates,MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirSubtractAdmission14.templates,MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirAlphabetAdmission14.templates,MirCursorAdmission14.BoundTemplate rows t)

theorem Image.checked (im : Image rows) : im.Checked :=
  ⟨im.base.base.checked,im.base.intersection.bound,im.base.subtraction.bound,im.alphabet.bound⟩

end RegexRel.SourceMatch.Trust.TypedReleaseRegions14
