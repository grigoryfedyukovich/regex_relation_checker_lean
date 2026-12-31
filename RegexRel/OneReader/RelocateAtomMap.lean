import RegexRel.OneReader.RelocateFrame
import RegexRel.OneReader.ClassParserAtomWorld

namespace RegexRel.OneReader.Relocate
open ClassParser (ownerSlot configSlot)

/-- The copied parser and configuration move to separate caller cells. The
historical drop log is outside the pairing and cannot affect the return. -/
def atomMap (k c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat) : Map where
  cell r q p := (isLocal r = true ∧ q = r ∧ p = []) ∨
    (r = ownerSlot ∧ q = c+k ∧ p = at_) ∨
    (r = configSlot ∧ q = d+k ∧ p = way)

section Frame
variable {k c d : Nat} {at_ way : List Nat}

theorem atomMap_local (r : Nat) (local_ : isLocal r = true) : atomMap k c at_ d way r r [] :=
  Or.inl ⟨local_,rfl,rfl⟩

theorem atomMap_owner : atomMap k c at_ d way ownerSlot (c+k) at_ :=
  Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

theorem atomMap_config : atomMap k c at_ d way configSlot (d+k) way :=
  Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)

theorem atom_local_lt (room : 200 < k) {r : Nat} (local_ : isLocal r = true) : r < k := by
  simp only [isLocal, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at local_
  omega

theorem atomMap_fit (room : 200 < k) (apart : c ≠ d) : (atomMap k c at_ d way).Fit := by
  constructor
  · rintro r q q' p p' (⟨loc,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
      (⟨loc',rfl,rfl⟩ | ⟨eq,rfl,rfl⟩ | ⟨eq,rfl,rfl⟩) <;>
      first | exact ⟨rfl,rfl⟩ | simp_all [isLocal, ownerSlot, configSlot]
  · rintro r r' q p p' (⟨loc,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
      (⟨loc',eq,rfl⟩ | ⟨rfl,eq,rfl⟩ | ⟨rfl,eq,rfl⟩) <;>
      first
      | rfl
      | exact eq
      | have := atom_local_lt room loc; omega
      | have := atom_local_lt room loc'; omega
      | omega

end Frame
end RegexRel.OneReader.Relocate
