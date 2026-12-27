module

public import RegexRel.SourceMatch.Trust.MirUnionAdmission14
public import RegexRel.SourceMatch.Trust.MirSemanticBridge14

/-! Stronger capture-indexed admission adds the actual selected set
operation bodies to the Stage 14 image without changing any inherited
certificate signature. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.TypedSetRegions14

structure Image (rows : List String) where
  base : TypedRegions14.Image rows
  union : MirUnionAdmission14.Image rows

def load (rows : List String) : Option (Image rows) := do
  return ⟨← TypedRegions14.load rows,← MirUnionAdmission14.load rows⟩

theorem loaded {im : Image rows} (accepted : load rows = some im) :
    TypedRegions14.load rows = some im.base ∧ MirUnionAdmission14.load rows = some im.union := by
  unfold load at accepted
  obtain ⟨base,hb,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨union,hu,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  cases accepted
  exact ⟨hb,hu⟩

theorem refuses_union (rows : List String) (bad : MirUnionAdmission14.load rows = none) :
    load rows = none := by
  cases h : load rows with
  | none => rfl
  | some im => have accepted := (loaded h).2; rw [bad] at accepted; contradiction

theorem refuses_base (rows : List String) (bad : TypedRegions14.load rows = none) :
    load rows = none := by simp [load,bad]

def Image.Checked (im : Image rows) : Prop :=
  im.base.Checked ∧ (∀ t ∈ MirUnionAdmission14.templates,MirCursorAdmission14.BoundTemplate rows t)

theorem Image.checked (im : Image rows) : im.Checked := ⟨im.base.checked,im.union.bound⟩

end RegexRel.SourceMatch.Trust.TypedSetRegions14
