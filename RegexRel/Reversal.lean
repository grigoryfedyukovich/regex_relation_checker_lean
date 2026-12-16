module

public import RegexRel.Core

@[expose] public section

/-! # Executable syntax reversal and language-relation preservation -/

namespace RegexRel

namespace Regex

variable {C α : Type*}

def reverse : Regex C → Regex C
  | .zero => .zero
  | .eps => .eps
  | .atom c => .atom c
  | .alt r s => .alt r.reverse s.reverse
  | .concat r s => .concat s.reverse r.reverse
  | .star r => .star r.reverse

theorem reverse_reverse (r : Regex C) : r.reverse.reverse = r := by
  induction r <;> simp_all [reverse]

theorem denote_reverse (test : C → α → Bool) (r : Regex C) :
    r.reverse.denote test = (r.denote test).reverse := by
  induction r with
  | zero => simp [reverse, denote]
  | eps => simp [reverse, denote]
  | atom c =>
      ext word
      change (∃ a, test c a = true ∧ word = [a]) ↔
        ∃ a, test c a = true ∧ word.reverse = [a]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, hw⟩
        exact ⟨a, ha, by simpa using congrArg List.reverse hw⟩
  | alt r s ih is => simp [reverse, denote, ih, is]
  | concat r s ih is => simp [reverse, denote, ih, is, Language.reverse_mul]
  | star r ih => simp [reverse, denote, ih, Language.reverse_kstar]

theorem reverse_member (test : C → α → Bool) (r : Regex C) (word : List α) :
    word ∈ r.reverse.denote test ↔ word.reverse ∈ r.denote test := by
  rw [denote_reverse]
  rfl

end Regex

namespace Reversal

variable {α : Type*} (A B : Language α)

theorem subset_iff : A.reverse ≤ B.reverse ↔ A ≤ B := by
  constructor
  · intro h word hw
    have h' : word.reverse ∈ B.reverse := h (Language.reverse_mem_reverse.mpr hw)
    exact Language.reverse_mem_reverse.mp h'
  · intro h word hw
    exact h hw

theorem equivalent_iff : A.reverse = B.reverse ↔ A = B :=
  ⟨fun h => Language.reverse_injective h, congrArg Language.reverse⟩

theorem overlap_iff :
    (∃ word, word ∈ A.reverse ∧ word ∈ B.reverse) ↔
      ∃ word, word ∈ A ∧ word ∈ B := by
  constructor
  · rintro ⟨word, ha, hb⟩
    exact ⟨word.reverse, ha, hb⟩
  · rintro ⟨word, ha, hb⟩
    exact ⟨word.reverse, by simpa using ha, by simpa using hb⟩

theorem empty_iff : A.reverse = 0 ↔ A = 0 := by
  simpa using equivalent_iff A 0

theorem witness_length (word : List α) : word.reverse.length = word.length :=
  List.length_reverse

end Reversal
end RegexRel
