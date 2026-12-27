module

public import RegexRel.SourceMatch.Trust.MirCursorModel14
public import RegexRel.SourceMatch.Trust.MirEnumAdmission14

/-! A single capture-indexed admission for all Stage 14 typed regions.
Construction of the image is not a caller-provided simulation witness:
all readers run on exactly the same relocated library rows. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.TypedRegions14

structure Image (rows : List String) where
  cursor : MirCursorAdmission14.Image rows
  constructors : MirCharsetAdmission14.Image rows
  lookup : MirLookupAdmission14.Image rows
  enums : MirEnumAdmission14.Image rows

def load (rows : List String) : Option (Image rows) := do
  return ⟨← MirCursorAdmission14.load rows, ← MirCharsetAdmission14.load rows,
    ← MirLookupAdmission14.load rows, ← MirEnumAdmission14.load rows⟩

theorem loaded {im : Image rows} (accepted : load rows = some im) :
    MirCursorAdmission14.load rows = some im.cursor ∧
    MirCharsetAdmission14.load rows = some im.constructors ∧
    MirLookupAdmission14.load rows = some im.lookup ∧
    MirEnumAdmission14.load rows = some im.enums := by
  unfold load at accepted
  obtain ⟨cursor,hc,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ctor,hctor,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨lookup,hl,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨enums,he,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  cases accepted
  exact ⟨hc,hctor,hl,he⟩

theorem refuses_cursor (rows : List String) (bad : MirCursorAdmission14.load rows = none) :
    load rows = none := by simp [load,bad]

theorem refuses_constructors (rows : List String) (bad : MirCharsetAdmission14.load rows = none) :
    load rows = none := by
  cases e : load rows with
  | none => rfl
  | some im => have h := (loaded e).2.1; rw [bad] at h; contradiction

theorem refuses_lookup (rows : List String) (bad : MirLookupAdmission14.load rows = none) :
    load rows = none := by
  cases e : load rows with
  | none => rfl
  | some im => have h := (loaded e).2.2.1; rw [bad] at h; contradiction

theorem refuses_enums (rows : List String) (bad : MirEnumAdmission14.load rows = none) :
    load rows = none := by
  cases e : load rows with
  | none => rfl
  | some im => have h := (loaded e).2.2.2; rw [bad] at h; contradiction

def Image.Checked (im : Image rows) : Prop :=
  (∀ t ∈ MirCursorAdmission14.templates, MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirCharsetAdmission14.templates, MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirNormalizationAdmission14.templates, MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirLookupAdmission14.templates, MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ t ∈ MirEnumAdmission14.leaves, MirCursorAdmission14.BoundTemplate rows t) ∧
  (∀ s ∈ MirEnumAdmission14.sites, MirEnumAdmission14.Site.Bound rows s)

theorem Image.checked (im : Image rows) : im.Checked :=
  ⟨im.cursor.bound,im.constructors.bound,im.constructors.normalizer.bound,im.lookup.bound,
    im.enums.leaf,im.enums.site⟩

end RegexRel.SourceMatch.Trust.TypedRegions14
