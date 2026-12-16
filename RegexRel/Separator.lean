module

public import RegexRel.Core

@[expose] public section

/-! # Unique-separator decomposition, including empty source factors -/

namespace RegexRel.Separator

variable {α : Type*}

def join (separator : α) (left right : List α) : List α := left ++ separator :: right

def language (separator : α) (left right : Language α) : Language α :=
  {word | ∃ x ∈ left, ∃ y ∈ right, word = join separator x y}

def Absent (separator : α) (words : Language α) : Prop :=
  ∀ word ∈ words, separator ∉ word

/-- Conservative syntactic absence test, analogous to the repository's
`can_consume_char` check after lowering repetition to the core syntax. -/
def avoids {C : Type*} (test : C → α → Bool) (separator : α) : Regex C → Bool
  | .zero => true
  | .eps => true
  | .atom c => !(test c separator)
  | .alt r s => avoids test separator r && avoids test separator s
  | .concat r s => avoids test separator r && avoids test separator s
  | .star r => avoids test separator r

theorem avoids_sound {C : Type*} (test : C → α → Bool) (separator : α) (r : Regex C)
    (checked : avoids test separator r = true) : Absent separator (r.denote test) := by
  induction r with
  | zero =>
      intro word hw
      exact False.elim hw
  | eps =>
      intro word hw
      have heq := (Language.mem_one word).mp hw
      subst word
      simp
  | atom c =>
      have hn : test c separator = false := by simpa [avoids] using checked
      intro word hw
      obtain ⟨a, ha, rfl⟩ := hw
      intro hmem
      have heq : separator = a := List.mem_singleton.mp hmem
      have hy : test c separator = true := by simpa [heq] using ha
      rw [hn] at hy
      cases hy
  | alt r s ihr ihs =>
      have hc : avoids test separator r = true ∧ avoids test separator s = true := by
        simpa [avoids] using checked
      intro word hw
      rcases hw with hw | hw
      · exact ihr hc.1 word hw
      · exact ihs hc.2 word hw
  | concat r s ihr ihs =>
      have hc : avoids test separator r = true ∧ avoids test separator s = true := by
        simpa [avoids] using checked
      intro word hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
      intro hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact ihr hc.1 x hx hmem
      · exact ihs hc.2 y hy hmem
  | star r ih =>
      intro word hw
      obtain ⟨pieces, rfl, hp⟩ := Language.mem_kstar.mp hw
      intro hmem
      obtain ⟨piece, hpiece, hmem⟩ := List.mem_flatten.mp hmem
      exact ih checked piece (hp piece hpiece) hmem

/-- Absence in both prefixes is already sufficient: the first separator fixes
the split. The Rust detector's stronger absence-in-all-factors condition implies it. -/
theorem unique_split (separator : α) (left right otherLeft otherRight : List α)
    (absent_left : separator ∉ left) (absent_other : separator ∉ otherLeft)
    (same : join separator left right = join separator otherLeft otherRight) :
    left = otherLeft ∧ right = otherRight := by
  induction left generalizing otherLeft with
  | nil =>
      cases otherLeft with
      | nil => exact ⟨rfl, (List.cons.inj same).2⟩
      | cons b bs =>
          have hb : separator = b := (List.cons.inj same).1
          exact False.elim (absent_other (by simp [hb]))
  | cons a rest ih =>
      cases otherLeft with
      | nil =>
          have ha : a = separator := (List.cons.inj same).1
          exact False.elim (absent_left (by simp [ha]))
      | cons b bs =>
          have hab : a = b := (List.cons.inj same).1
          subst b
          have htail := (List.cons.inj same).2
          obtain ⟨hprefix, hsuffix⟩ := ih bs
            (fun h => absent_left (List.mem_cons_of_mem _ h))
            (fun h => absent_other (List.mem_cons_of_mem _ h)) htail
          exact ⟨congrArg (List.cons a) hprefix, hsuffix⟩

theorem inclusion_iff (separator : α) (A B C D : Language α)
    (absentA : Absent separator A) (absentC : Absent separator C) :
    language separator A B ≤ language separator C D ↔
      A = 0 ∨ B = 0 ∨ (A ≤ C ∧ B ≤ D) := by
  constructor
  · intro included
    by_cases emptyA : A = 0
    · exact Or.inl emptyA
    by_cases emptyB : B = 0
    · exact Or.inr (Or.inl emptyB)
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr emptyA
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr emptyB
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · intro x hx
      obtain ⟨u, hu, v, _, heq⟩ := included ⟨x, hx, b, hb, rfl⟩
      have hs := unique_split separator x b u v (absentA x hx) (absentC u hu) heq
      change x ∈ C
      simpa [hs.1] using hu
    · intro y hy
      obtain ⟨u, hu, v, hv, heq⟩ := included ⟨a, ha, y, hy, rfl⟩
      have hs := unique_split separator a y u v (absentA a ha) (absentC u hu) heq
      change y ∈ D
      simpa [hs.2] using hv
  · intro conditions word hw
    obtain ⟨x, hx, y, hy, heq⟩ := hw
    rcases conditions with emptyA | emptyB | ⟨includedA, includedB⟩
    · simp [emptyA] at hx
    · simp [emptyB] at hy
    · exact ⟨x, includedA hx, y, includedB hy, heq⟩

theorem equivalent_iff (separator : α) (A B C D : Language α)
    (absentA : Absent separator A) (absentC : Absent separator C) :
    language separator A B = language separator C D ↔
      (A = 0 ∨ B = 0 ∨ (A ≤ C ∧ B ≤ D)) ∧
      (C = 0 ∨ D = 0 ∨ (C ≤ A ∧ D ≤ B)) := by
  constructor
  · intro h
    exact ⟨(inclusion_iff separator A B C D absentA absentC).mp h.le,
      (inclusion_iff separator C D A B absentC absentA).mp h.ge⟩
  · intro h
    exact le_antisymm
      ((inclusion_iff separator A B C D absentA absentC).mpr h.1)
      ((inclusion_iff separator C D A B absentC absentA).mpr h.2)

theorem checked_inclusion_iff {C : Type*} (test : C → α → Bool) (separator : α)
    (a b c d : Regex C)
    (ha : avoids test separator a = true) (hc : avoids test separator c = true) :
    language separator (a.denote test) (b.denote test) ≤
        language separator (c.denote test) (d.denote test) ↔
      a.denote test = 0 ∨ b.denote test = 0 ∨
        (a.denote test ≤ c.denote test ∧ b.denote test ≤ d.denote test) :=
  inclusion_iff separator _ _ _ _ (avoids_sound test separator a ha)
    (avoids_sound test separator c hc)

end RegexRel.Separator
