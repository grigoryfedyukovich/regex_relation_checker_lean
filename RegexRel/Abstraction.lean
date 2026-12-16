module

public import RegexRel.Core

@[expose] public section

/-!
# Uniform language substitution and concrete witness expansion

Unlike character renaming, a marker may denote an entire language, including
the empty language. The proofs therefore transport inclusion and equality
forward, and require a concrete expansion for an abstract overlap witness.
-/

namespace RegexRel.Abstraction

universe u v
variable {α : Type u} {β : Type v}

def wordImage (assignment : α → Language β) : List α → Language β
  | [] => 1
  | a :: word => assignment a * wordImage assignment word

def substitute (assignment : α → Language β) (language : Language α) : Language β :=
  {concrete | ∃ abstract ∈ language, concrete ∈ wordImage assignment abstract}

theorem wordImage_append (assignment : α → Language β) (left right : List α) :
    wordImage assignment (left ++ right) =
      wordImage assignment left * wordImage assignment right := by
  induction left with
  | nil => simp [wordImage]
  | cons a left ih => simp [wordImage, ih, mul_assoc]

theorem substitute_mono (assignment : α → Language β) {left right : Language α}
    (included : left ≤ right) : substitute assignment left ≤ substitute assignment right := by
  rintro concrete ⟨abstract, ha, hc⟩
  exact ⟨abstract, included ha, hc⟩

theorem substitute_equivalent (assignment : α → Language β) {left right : Language α}
    (same : left = right) : substitute assignment left = substitute assignment right :=
  congrArg (substitute assignment) same

@[simp] theorem substitute_zero (assignment : α → Language β) :
    substitute assignment 0 = 0 := by
  apply Language.ext
  intro word
  constructor
  · rintro ⟨abstract, ha, _⟩
    exact ha
  · intro ha
    exact False.elim ha

@[simp] theorem substitute_one (assignment : α → Language β) :
    substitute assignment 1 = 1 := by
  apply Language.ext
  intro word
  constructor
  · rintro ⟨abstract, ha, hc⟩
    have ha' : abstract = [] := (Language.mem_one abstract).mp ha
    subst abstract
    exact hc
  · intro hw
    exact ⟨[], Language.nil_mem_one, hw⟩

theorem substitute_add (assignment : α → Language β) (left right : Language α) :
    substitute assignment (left + right) =
      substitute assignment left + substitute assignment right := by
  ext word
  change (∃ abstract, (abstract ∈ left ∨ abstract ∈ right) ∧
    word ∈ wordImage assignment abstract) ↔ _
  constructor
  · rintro ⟨abstract, ha | ha, hw⟩
    · exact Or.inl ⟨abstract, ha, hw⟩
    · exact Or.inr ⟨abstract, ha, hw⟩
  · rintro (⟨abstract, ha, hw⟩ | ⟨abstract, ha, hw⟩)
    · exact ⟨abstract, Or.inl ha, hw⟩
    · exact ⟨abstract, Or.inr ha, hw⟩

theorem substitute_mul (assignment : α → Language β) (left right : Language α) :
    substitute assignment (left * right) =
      substitute assignment left * substitute assignment right := by
  ext word
  constructor
  · rintro ⟨abstract, ha, hw⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp ha
    rw [wordImage_append] at hw
    obtain ⟨cx, hcx, cy, hcy, heq⟩ := Language.mem_mul.mp hw
    exact Language.mem_mul.mpr ⟨cx, ⟨x, hx, hcx⟩, cy, ⟨y, hy, hcy⟩, heq⟩
  · intro hw
    obtain ⟨cx, ⟨x, hx, hcx⟩, cy, ⟨y, hy, hcy⟩, rfl⟩ := Language.mem_mul.mp hw
    refine ⟨x ++ y, Language.mem_mul.mpr ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [wordImage_append]
    exact Language.mem_mul.mpr ⟨cx, hcx, cy, hcy, rfl⟩

theorem substitute_iSup {ι : Sort*} (assignment : α → Language β)
    (languages : ι → Language α) :
    substitute assignment (⨆ i, languages i) = ⨆ i, substitute assignment (languages i) := by
  ext word
  constructor
  · rintro ⟨abstract, ha, hw⟩
    obtain ⟨i, hi⟩ := Language.mem_iSup.mp ha
    exact Language.mem_iSup.mpr ⟨i, abstract, hi, hw⟩
  · intro hw
    obtain ⟨i, abstract, ha, hw⟩ := Language.mem_iSup.mp hw
    exact ⟨abstract, Language.mem_iSup.mpr ⟨i, ha⟩, hw⟩

theorem substitute_pow (assignment : α → Language β) (language : Language α) (n : Nat) :
    substitute assignment (language ^ n) = substitute assignment language ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, substitute_mul, ih, pow_succ]

theorem substitute_star (assignment : α → Language β) (language : Language α) :
    substitute assignment (KStar.kstar language) = KStar.kstar (substitute assignment language) := by
  rw [Language.kstar_eq_iSup_pow, substitute_iSup, Language.kstar_eq_iSup_pow]
  simp only [substitute_pow]

theorem overlap_expansion (assignment : α → Language β) (left right : Language α)
    {abstract : List α} {concrete : List β} (ha : abstract ∈ left) (hb : abstract ∈ right)
    (expanded : concrete ∈ wordImage assignment abstract) :
    concrete ∈ substitute assignment left ∧ concrete ∈ substitute assignment right :=
  ⟨⟨abstract, ha, expanded⟩, ⟨abstract, hb, expanded⟩⟩

/-- A concrete, executable expansion routine. Missing marker members fail. -/
def expand (choose : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: word =>
      match choose a, expand choose word with
      | some first, some rest => some (first ++ rest)
      | _, _ => none

theorem expand_sound (assignment : α → Language β) (choose : α → Option (List β))
    (choices_valid : ∀ a word, choose a = some word → word ∈ assignment a)
    (abstract : List α) {concrete : List β} (expanded : expand choose abstract = some concrete) :
    concrete ∈ wordImage assignment abstract := by
  induction abstract generalizing concrete with
  | nil =>
      have h : concrete = [] := (Option.some.inj expanded).symm
      subst concrete
      exact Language.nil_mem_one
  | cons a abstract ih =>
      cases hc : choose a with
      | none => simp [expand, hc] at expanded
      | some first =>
          cases hr : expand choose abstract with
          | none => simp [expand, hc, hr] at expanded
          | some rest =>
              have h : first ++ rest = concrete :=
                Option.some.inj (by simpa [expand, hc, hr] using expanded)
              subst concrete
              exact Language.mem_mul.mpr
                ⟨first, choices_valid a first hc, rest, ih hr, rfl⟩

/-- A tagged alphabet makes marker freshness structural. -/
def taggedAssignment {Marker : Type*} (markers : Marker → Language α) :
    Sum α Marker → Language α
  | .inl a => {[a]}
  | .inr marker => markers marker

def literalTest [DecidableEq α] (expected actual : α) : Bool := decide (expected = actual)

def replaceAtoms {C : Type*} (replacement : α → Regex C) : Regex α → Regex C
  | .zero => .zero
  | .eps => .eps
  | .atom a => replacement a
  | .alt r s => .alt (replaceAtoms replacement r) (replaceAtoms replacement s)
  | .concat r s => .concat (replaceAtoms replacement r) (replaceAtoms replacement s)
  | .star r => .star (replaceAtoms replacement r)

theorem literal_denote [DecidableEq α] (a : α) :
    (Regex.atom a).denote literalTest = ({[a]} : Language α) := by
  apply Language.ext
  intro word
  change (∃ b, decide (a = b) = true ∧ word = [b]) ↔ word = [a]
  simp

theorem substitute_singleton (assignment : α → Language β) (abstract : List α) :
    substitute assignment ({abstract} : Language α) = wordImage assignment abstract := by
  apply Language.ext
  intro concrete
  change (∃ word, word = abstract ∧ concrete ∈ wordImage assignment word) ↔ _
  simp

/-- Replacing every abstract literal by its assigned concrete regex implements
exactly the uniform language substitution, including beneath Kleene stars. -/
theorem denote_replaceAtoms [DecidableEq α] {C : Type*} (test : C → β → Bool)
    (replacement : α → Regex C) (r : Regex α) :
    (replaceAtoms replacement r).denote test =
      substitute (fun a => (replacement a).denote test) (r.denote literalTest) := by
  induction r with
  | zero => simp [replaceAtoms, Regex.denote]
  | eps => simp [replaceAtoms, Regex.denote]
  | atom a =>
      rw [replaceAtoms, literal_denote, substitute_singleton]
      simp [wordImage]
  | alt r s ih is =>
      simp [replaceAtoms, Regex.denote, substitute_add, ih, is]
  | concat r s ih is =>
      simp [replaceAtoms, Regex.denote, substitute_mul, ih, is]
  | star r ih =>
      simp [replaceAtoms, Regex.denote, substitute_star, ih]

theorem expand_overlap_sound (assignment : α → Language β) (choose : α → Option (List β))
    (choices_valid : ∀ a word, choose a = some word → word ∈ assignment a)
    (left right : Language α) {abstract : List α} {concrete : List β}
    (ha : abstract ∈ left) (hb : abstract ∈ right)
    (expanded : expand choose abstract = some concrete) :
    concrete ∈ substitute assignment left ∧ concrete ∈ substitute assignment right :=
  overlap_expansion assignment left right ha hb
    (expand_sound assignment choose choices_valid abstract expanded)

end RegexRel.Abstraction
