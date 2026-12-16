module

public import RegexRel.Normalization

@[expose] public section

/-!
# Public n-ary AST normalization

The Rust library exposes n-ary alternations and concatenations to clients.
Empty alternation is the empty language; an empty concatenation and `Empty`
denote epsilon. This model supplies independent language semantics and an
executable normalization/lowering function, including counted repetition.
It proves the algebraic repair, not the Rust allocator, debug-string sorting,
deduplication implementation, or parser/serializer refinement.
-/

universe u v

namespace RegexRel

inductive PublicAst (C : Type u) where
  | empty
  | atom (c : C)
  | alt (branches : List (PublicAst C))
  | concat (parts : List (PublicAst C))
  | repeat (body : PublicAst C) (min : Nat) (max : Option Nat)
  deriving Repr

namespace PublicAst

variable {C : Type u} {α : Type v}

mutual
  /-- Executable check of the public API's ordered repetition bounds. This does
  not check parser syntax, character-class representation, or resource caps.
  Empty n-ary alternatives and concatenations are admissible. -/
  def wellFormedRepeats : PublicAst C → Bool
    | .empty => true
    | .atom _ => true
    | .alt branches => wellFormedRepeatsList branches
    | .concat parts => wellFormedRepeatsList parts
    | .repeat body _ none => wellFormedRepeats body
    | .repeat body lo (some hi) => wellFormedRepeats body && decide (lo ≤ hi)
  termination_by r => sizeOf r
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- The list traversal makes every recursive call's decreasing tree or list
  argument explicit. -/
  def wellFormedRepeatsList : List (PublicAst C) → Bool
    | [] => true
    | r :: rs => wellFormedRepeats r && wellFormedRepeatsList rs
  termination_by rs => sizeOf rs
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

@[simp] theorem wellFormedRepeats_bounded (body : PublicAst C) (lo hi : Nat) :
    wellFormedRepeats (.repeat body lo (some hi)) = true ↔
      wellFormedRepeats body = true ∧ lo ≤ hi := by
  simp [wellFormedRepeats]

theorem invalid_repeat_bounds_rejected (body : PublicAst C) (lo hi : Nat)
    (h : hi < lo) : wellFormedRepeats (.repeat body lo (some hi)) = false := by
  simp [wellFormedRepeats, Nat.not_le_of_gt h]

@[simp] theorem wellFormedRepeats_empty_alt :
    wellFormedRepeats (.alt [] : PublicAst C) = true := by
  simp only [wellFormedRepeats, wellFormedRepeatsList]

@[simp] theorem wellFormedRepeats_empty_concat :
    wellFormedRepeats (.concat [] : PublicAst C) = true := by
  simp only [wellFormedRepeats, wellFormedRepeatsList]

/-- Direct union semantics, with the empty language as identity. -/
def unionLanguages : List (Language α) → Language α
  | [] => 0
  | language :: languages => language + unionLanguages languages

/-- Direct concatenation semantics, with epsilon as identity. -/
def concatLanguages : List (Language α) → Language α
  | [] => 1
  | language :: languages => language * concatLanguages languages

/-- Direct denotation. For bounded repetitions the public API requires
`min ≤ max`; the algebraic optional-tail formula is the same one already
specified by `Regex.repeatBounded_correct`. -/
def denote (test : C → α → Bool) : PublicAst C → Language α
  | .empty => 1
  | .atom c => {w | ∃ a, test c a = true ∧ w = [a]}
  | .alt branches => unionLanguages (branches.map (denote test))
  | .concat parts => concatLanguages (parts.map (denote test))
  | .repeat body lo none => (denote test body) ^ lo * KStar.kstar (denote test body)
  | .repeat body lo (some hi) => (denote test body) ^ lo * (1 + denote test body) ^ (hi - lo)

/-- Executable normalization into the existing binary regex core. The
alternative fold starts from `.zero`, not `.eps`. -/
def normalize [DecidableEq C] : PublicAst C → Regex C
  | .empty => .eps
  | .atom c => .atom c
  | .alt branches => Regex.normalizedAltList (branches.map normalize)
  | .concat parts => Regex.normalizedConcatList (parts.map normalize)
  | .repeat body lo none => Regex.repeatAtLeast (normalize body) lo
  | .repeat body lo (some hi) => Regex.repeatBounded (normalize body) lo hi

theorem denote_altList (test : C → α → Bool) (rs : List (Regex C)) :
    Regex.denote test (Regex.altList rs) =
      unionLanguages (rs.map (Regex.denote test)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simpa only [Regex.altList, List.foldr_cons, Regex.denote_alt,
        List.map_cons, unionLanguages] using congrArg (fun L => r.denote test + L) ih

theorem denote_concatList (test : C → α → Bool) (rs : List (Regex C)) :
    Regex.denote test (Regex.concatList rs) =
      concatLanguages (rs.map (Regex.denote test)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simpa only [Regex.concatList, List.foldr_cons, Regex.denote_concat,
        List.map_cons, concatLanguages] using congrArg (fun L => r.denote test * L) ih

/-- Every n-ary expression retains its entire language under normalization.
The list induction is simultaneous with expression induction, so the result
covers empty lists and arbitrary nesting, not only parser-produced trees.
This is equality with the stated algebraic denotation; admissible public
repetition bounds are separately checked by `wellFormedRepeats`. -/
theorem normalize_correct [DecidableEq C] (test : C → α → Bool) (r : PublicAst C) :
    Regex.denote test (normalize r) = denote test r := by
  induction r using PublicAst.rec
      (motive_2 := fun rs =>
        rs.map (fun r => Regex.denote test (normalize r)) = rs.map (denote test)) with
  | empty => simp only [normalize, denote, Regex.denote_eps]
  | atom c =>
      simp only [normalize, denote, Regex.denote_atom]
      rfl
  | alt rs ih =>
      simpa only [normalize, denote, Regex.normalizedAltList_correct,
        denote_altList, List.map_map, Function.comp_def] using congrArg unionLanguages ih
  | concat rs ih =>
      simpa only [normalize, denote, Regex.normalizedConcatList_correct,
        denote_concatList, List.map_map, Function.comp_def] using congrArg concatLanguages ih
  | «repeat» body lo hi ih =>
      cases hi <;> simp only [normalize, denote, Regex.repeatAtLeast_correct,
        Regex.repeatBounded_correct, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

@[simp] theorem denote_empty_alt (test : C → α → Bool) :
    denote test (.alt [] : PublicAst C) = 0 := by
  simp only [denote, List.map_nil, unionLanguages]

@[simp] theorem denote_empty_concat (test : C → α → Bool) :
    denote test (.concat [] : PublicAst C) = 1 := by
  simp only [denote, List.map_nil, concatLanguages]

@[simp] theorem normalize_empty_alt [DecidableEq C] :
    normalize (.alt [] : PublicAst C) = .zero := by
  simp only [normalize, List.map_nil, Regex.normalizedAltList, List.foldr_nil]

@[simp] theorem normalize_empty_concat [DecidableEq C] :
    normalize (.concat [] : PublicAst C) = .eps := by
  simp only [normalize, List.map_nil, Regex.normalizedConcatList, List.foldr_nil]

/-- The repaired Rust representation uses an empty character class. It has
the same meaning as the `.zero` used by the formal core. -/
theorem empty_class_eq_empty_alt (test : C → α → Bool) (emptyClass : C)
    (hempty : ∀ a, test emptyClass a = false) :
    denote test (.atom emptyClass) = denote test (.alt []) := by
  rw [denote_empty_alt]
  ext word
  simp only [denote, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, _⟩
    simp [hempty a] at ha
  · intro hw
    exact False.elim (Language.notMem_zero word hw)

mutual
  /-- The repaired empty-alternative rule, applied recursively without changing
  the other AST structure. Sorting, duplicate removal, and concatenation
  flattening are separate transformations. -/
  def repairEmptyAlternations (emptyClass : C) : PublicAst C → PublicAst C
    | .empty => .empty
    | .atom c => .atom c
    | .alt [] => .atom emptyClass
    | .alt (r :: rs) => .alt (repairEmptyAlternationsList emptyClass (r :: rs))
    | .concat parts => .concat (repairEmptyAlternationsList emptyClass parts)
    | .repeat body lo hi => .repeat (repairEmptyAlternations emptyClass body) lo hi
  termination_by r => sizeOf r
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- Recursive traversal of a public node's ordered children. -/
  def repairEmptyAlternationsList (emptyClass : C) :
      List (PublicAst C) → List (PublicAst C)
    | [] => []
    | r :: rs => repairEmptyAlternations emptyClass r :: repairEmptyAlternationsList emptyClass rs
  termination_by rs => sizeOf rs
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

/-- The exact repaired rule preserves the language under arbitrary n-ary
contexts, provided the chosen class admits no symbol. -/
theorem repairEmptyAlternations_correct (test : C → α → Bool) (emptyClass : C)
    (hempty : ∀ a, test emptyClass a = false) (r : PublicAst C) :
    denote test (repairEmptyAlternations emptyClass r) = denote test r := by
  induction r using PublicAst.rec
      (motive_2 := fun rs =>
        (repairEmptyAlternationsList emptyClass rs).map (denote test) =
          rs.map (denote test)) with
  | empty => simp only [repairEmptyAlternations]
  | atom c => simp only [repairEmptyAlternations]
  | alt rs ih =>
      cases rs with
      | nil =>
          simpa only [repairEmptyAlternations] using
            empty_class_eq_empty_alt test emptyClass hempty
      | cons r rs =>
          simpa only [repairEmptyAlternations, denote] using congrArg unionLanguages ih
  | concat rs ih =>
      simpa only [repairEmptyAlternations, denote] using congrArg concatLanguages ih
  | «repeat» body lo hi ih =>
      cases hi <;> simp only [repairEmptyAlternations, denote, ih]
  | nil => simp only [repairEmptyAlternationsList, List.map_nil]
  | cons r rs ihr ihs => simp only [repairEmptyAlternationsList, List.map_cons, ihr, ihs]

theorem repair_then_normalize_correct [DecidableEq C]
    (test : C → α → Bool) (emptyClass : C)
    (hempty : ∀ a, test emptyClass a = false) (r : PublicAst C) :
    Regex.denote test (normalize (repairEmptyAlternations emptyClass r)) = denote test r := by
  rw [normalize_correct, repairEmptyAlternations_correct test emptyClass hempty]

@[simp] theorem denote_concat_pair (test : C → α → Bool) (r s : PublicAst C) :
    denote test (.concat [r, s]) = denote test r * denote test s := by
  simp [denote, concatLanguages]

@[simp] theorem denote_alt_pair (test : C → α → Bool) (r s : PublicAst C) :
    denote test (.alt [r, s]) = denote test r + denote test s := by
  simp [denote, unionLanguages]

/-- The empty-language factor annihilates concatenation before normalization. -/
theorem empty_alt_concat (test : C → α → Bool) (r : PublicAst C) :
    denote test (.concat [.alt [], r]) = 0 := by
  simp

/-- The same annihilation holds after the executable normalizer. -/
theorem normalize_empty_alt_concat [DecidableEq C]
    (test : C → α → Bool) (r : PublicAst C) :
    Regex.denote test (normalize (.concat [.alt [], r])) = 0 := by
  rw [normalize_correct, empty_alt_concat]

/-- This is exactly the erroneous local rewrite's consequence: replacing an
empty alternative by epsilon changes every such nonempty continuation. -/
theorem old_empty_alt_rewrite_changes_language (test : C → α → Bool)
    (r : PublicAst C) (hne : ∃ w, w ∈ denote test r) :
    denote test (.concat [.alt [], r]) ≠
      denote test (.concat [.empty, r]) := by
  rw [empty_alt_concat, denote_concat_pair]
  simp only [denote, one_mul]
  intro h
  obtain ⟨w, hw⟩ := hne
  rw [← h] at hw
  exact Language.notMem_zero w hw

namespace Regression

/-- Two distinct symbols suffice for the external-client example `a*c`. -/
def test (c a : Bool) : Bool := decide (c = a)

def suffix : PublicAst Bool :=
  .concat [.repeat (.atom false) 0 none, .atom true]

def left : PublicAst Bool := .concat [.alt [], suffix]

theorem suffix_has_valid_repeat_bounds : wellFormedRepeats suffix = true := by
  simp [suffix, wellFormedRepeats, wellFormedRepeatsList]

theorem left_has_valid_repeat_bounds : wellFormedRepeats left = true := by
  simp [left, suffix, wellFormedRepeats, wellFormedRepeatsList]

theorem suffix_language :
    denote test suffix = KStar.kstar (denote test (.atom false)) * denote test (.atom true) := by
  rw [suffix, denote_concat_pair]
  conv_lhs =>
    arg 1
    rw [denote]
  rw [pow_zero, one_mul]

theorem c_mem_suffix : [true] ∈ denote test suffix := by
  rw [suffix_language]
  have hc : [true] ∈ denote test (.atom true) := by
    rw [denote]
    exact ⟨true, by decide, rfl⟩
  exact Language.append_mem_mul (Language.nil_mem_kstar _) hc

theorem left_language : denote test left = 0 := empty_alt_concat test suffix

theorem left_not_equivalent : denote test left ≠ denote test suffix := by
  intro h
  have hc := c_mem_suffix
  rw [← h, left_language] at hc
  exact Language.notMem_zero [true] hc

theorem left_disjoint : ¬ ∃ w, w ∈ denote test left ∧ w ∈ denote test suffix := by
  rw [left_language]
  simp

theorem repaired_normalization_empty : Regex.denote test (normalize left) = 0 := by
  rw [normalize_correct, left_language]

theorem repaired_normalization_not_equivalent :
    Regex.denote test (normalize left) ≠ Regex.denote test (normalize suffix) := by
  simpa only [normalize_correct] using left_not_equivalent

theorem repaired_normalization_disjoint :
    ¬ ∃ w, w ∈ Regex.denote test (normalize left) ∧
      w ∈ Regex.denote test (normalize suffix) := by
  simpa only [normalize_correct] using left_disjoint

theorem old_rewrite_incorrect :
    denote test left ≠ denote test (.concat [.empty, suffix]) :=
  old_empty_alt_rewrite_changes_language test suffix ⟨[true], c_mem_suffix⟩

end Regression

end PublicAst
end RegexRel
