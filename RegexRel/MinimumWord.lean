module

public import RegexRel.WordOrder
public import RegexRel.Normalization
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Executable structural minimum words

`minimum alphabet test r` recursively computes the shortlex least word of
`r`. Character classes are inspected on the supplied finite alphabet; the
correctness theorem explicitly requires that alphabet to cover all symbols.
The finite-type wrapper supplies a complete sorted alphabet automatically.

The proof covers zero, epsilon, classes, union, concatenation, and star. The
existing verified lowering therefore also covers valid counted repetitions. The
bounded interface distinguishes proved emptiness from a deferred computation.
It models a symbol-output guard, not Rust's byte allocator or wall clock.
-/

namespace RegexRel.MinimumWord

open WordOrder
universe u v
variable {C : Type u} {α : Type v} [LinearOrder α]

/-- `none` proves emptiness; `some` carries the canonical word. -/
def ResultSpec (L : Language α) : Option (List α) → Prop
  | none => L = 0
  | some word => IsMinimum L word

def unionMin : Option (List α) → Option (List α) → Option (List α)
  | none, right => right
  | left, none => left
  | some left, some right => some (choose left right)

def concatMin : Option (List α) → Option (List α) → Option (List α)
  | some left, some right => some (left ++ right)
  | _, _ => none

theorem unionMin_spec {L K : Language α} {left right : Option (List α)}
    (hl : ResultSpec L left) (hr : ResultSpec K right) :
    ResultSpec (L + K) (unionMin left right) := by
  cases left with
  | none =>
      change L = 0 at hl
      simpa [unionMin, hl] using hr
  | some left =>
      cases right with
      | none =>
          change K = 0 at hr
          simpa [unionMin, hr] using hl
      | some right => exact minimum_union hl hr

theorem concatMin_spec {L K : Language α} {left right : Option (List α)}
    (hl : ResultSpec L left) (hr : ResultSpec K right) :
    ResultSpec (L * K) (concatMin left right) := by
  cases left with
  | none =>
      change L = 0 at hl
      simp [concatMin, ResultSpec, hl]
  | some left =>
      cases right with
      | none =>
          change K = 0 at hr
          simp [concatMin, ResultSpec, hr]
      | some right => exact minimum_concat hl hr

/-- Inspect an interpreted class on the explicit alphabet and take its least
accepted symbol. The resulting regex word has exactly one codepoint. -/
def atomMinimum (alphabet : List α) (test : C → α → Bool) (c : C) : Option (List α) :=
  ((alphabet.filter (test c)).min?).map (fun a => [a])

theorem atomMinimum_spec (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (c : C) :
    ResultSpec ((Regex.atom c).denote test) (atomMinimum alphabet test c) := by
  -- Lean's list minimum uses the Std order classes. Prove the compatibility
  -- locally from the mathematical linear order rather than assuming it.
  letI : Std.LawfulOrderMin α :=
    { le_min_iff := fun _ _ _ => _root_.le_min_iff
      min_eq_or := fun a b => by
        rcases le_total a b with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h) }
  unfold atomMinimum
  cases hm : (alphabet.filter (test c)).min? with
  | none =>
      change (Regex.atom c).denote test = 0
      have hnil := List.min?_eq_none_iff.mp hm
      ext word
      simp only [Language.notMem_zero, iff_false]
      rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ alphabet.filter (test c) := List.mem_filter.mpr ⟨covers a, ha⟩
      simp only [hnil, List.not_mem_nil] at ha'
  | some a =>
      change IsMinimum ((Regex.atom c).denote test) [a]
      have ha := List.min?_eq_some_iff.mp hm
      refine ⟨⟨a, (List.mem_filter.mp ha.1).2, rfl⟩, ?_⟩
      rintro word ⟨b, hb, rfl⟩
      exact (singleton_iff a b).mpr
        (ha.2 b (List.mem_filter.mpr ⟨covers b, hb⟩))

/-- The syntax-directed algorithm; it does not enumerate candidate words. -/
def minimum (alphabet : List α) (test : C → α → Bool) : Regex C → Option (List α)
  | .zero => none
  | .eps => some []
  | .atom c => atomMinimum alphabet test c
  | .alt r s => unionMin (minimum alphabet test r) (minimum alphabet test s)
  | .concat r s => concatMin (minimum alphabet test r) (minimum alphabet test s)
  | .star _ => some []

/-- Complete specification of the executable algorithm over a complete alphabet. -/
theorem minimum_spec (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (r : Regex C) :
    ResultSpec (r.denote test) (minimum alphabet test r) := by
  induction r with
  | zero => rfl
  | eps => exact minimum_epsilon
  | atom c => exact atomMinimum_spec alphabet covers test c
  | alt r s ihr ihs => exact unionMin_spec ihr ihs
  | concat r s ihr ihs => exact concatMin_spec ihr ihs
  | star r _ => exact minimum_star (r.denote test)

theorem minimum_some (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (r : Regex C) {word : List α}
    (h : minimum alphabet test r = some word) : IsMinimum (r.denote test) word := by
  have hs := minimum_spec alphabet covers test r
  simpa only [h, ResultSpec] using hs

theorem minimum_none_iff (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (r : Regex C) :
    minimum alphabet test r = none ↔ r.denote test = 0 := by
  constructor
  · intro h
    have hs := minimum_spec alphabet covers test r
    simpa only [h, ResultSpec] using hs
  · intro hempty
    cases hm : minimum alphabet test r with
    | none => rfl
    | some word =>
        have hmem := (minimum_some alphabet covers test r hm).1
        simp [hempty] at hmem

theorem minimum_some_iff (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (r : Regex C) (word : List α) :
    minimum alphabet test r = some word ↔ IsMinimum (r.denote test) word := by
  constructor
  · exact minimum_some alphabet covers test r
  · intro hword
    cases hm : minimum alphabet test r with
    | none =>
        have hempty := (minimum_none_iff alphabet covers test r).mp hm
        simpa [hempty] using hword.1
    | some other =>
        have heq := (minimum_some alphabet covers test r hm).unique hword
        simp only [heq]

/-- A fully instantiated finite-alphabet algorithm, with no atom-minimum oracle. -/
def finiteMinimum [Fintype α] (test : C → α → Bool) (r : Regex C) : Option (List α) :=
  minimum (Finset.univ.sort (· ≤ ·)) test r

theorem finiteMinimum_spec [Fintype α] (test : C → α → Bool) (r : Regex C) :
    ResultSpec (r.denote test) (finiteMinimum test r) := by
  exact minimum_spec _ (by intro a; simp) test r

theorem finiteMinimum_some [Fintype α] (test : C → α → Bool) (r : Regex C)
    {word : List α} (h : finiteMinimum test r = some word) :
    IsMinimum (r.denote test) word := by
  have hs := finiteMinimum_spec test r
  simpa only [h, ResultSpec] using hs

/-- Concrete word repetition, used in the executable counted-repetition corollaries. -/
def repeatWord (word : List α) : Nat → List α
  | 0 => []
  | n + 1 => word ++ repeatWord word n

theorem minimum_repeatExactly (alphabet : List α) (test : C → α → Bool)
    (r : Regex C) {word : List α} (h : minimum alphabet test r = some word) (n : Nat) :
    minimum alphabet test (r.repeatExactly n) = some (repeatWord word n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Regex.repeatExactly, minimum, concatMin, h, ih, repeatWord]

theorem minimum_repeatAtLeast (alphabet : List α) (test : C → α → Bool)
    (r : Regex C) {word : List α} (h : minimum alphabet test r = some word) (n : Nat) :
    minimum alphabet test (r.repeatAtLeast n) = some (repeatWord word n) := by
  simp [Regex.repeatAtLeast, minimum, minimum_repeatExactly alphabet test r h n, concatMin]

theorem minimum_optional (alphabet : List α) (test : C → α → Bool) (r : Regex C) :
    minimum alphabet test (.alt .eps r) = some [] := by
  simp only [minimum]
  cases minimum alphabet test r <;> simp [unionMin, choose, nil_le]

omit [LinearOrder α] in
theorem repeatWord_nil (n : Nat) : repeatWord ([] : List α) n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord, ih]

/-- The minimum of the core's bounded-repeat lowering. Interpreting `lo` and
`hi` as source quantifier bounds additionally requires `lo ≤ hi`; invalid
source bounds are outside this algebraic lowering theorem. -/
theorem minimum_repeatBounded (alphabet : List α) (test : C → α → Bool)
    (r : Regex C) {word : List α} (h : minimum alphabet test r = some word)
    (lo hi : Nat) :
    minimum alphabet test (r.repeatBounded lo hi) = some (repeatWord word lo) := by
  have hoptional := minimum_repeatExactly alphabet test (.alt .eps r)
    (minimum_optional alphabet test r) (hi - lo)
  simp only [repeatWord_nil] at hoptional
  simp [Regex.repeatBounded, minimum, minimum_repeatExactly alphabet test r h lo,
    hoptional, concatMin]

/-- Operational deferral is represented separately from the empty language. -/
inductive BoundedResult (α : Type v) where
  | empty
  | word (value : List α)
  | deferred
  deriving DecidableEq, Repr

def BoundedSpec (L : Language α) : BoundedResult α → Prop
  | .empty => L = 0
  | .word value => IsMinimum L value
  | .deferred => True

/-- A failed operational check may erase an answer into deferral, never into
proved emptiness. The Boolean can represent a timeout/allocation check; this
theorem does not assume a mathematical model of that external check. -/
def deferUnless (permit : Bool) (answer : BoundedResult α) : BoundedResult α :=
  if permit then answer else .deferred

theorem deferUnless_spec {L : Language α} {answer : BoundedResult α}
    (h : BoundedSpec L answer) (permit : Bool) :
    BoundedSpec L (deferUnless permit answer) := by
  cases permit
  · trivial
  · exact h

/-- Guard an exact result by a symbol-count output budget. This is deliberately
not a model of Rust allocation, UTF-8 byte lengths, or deadline measurement. -/
def guard (maxSymbols : Nat) : Option (List α) → BoundedResult α
  | none => .empty
  | some value => if value.length ≤ maxSymbols then .word value else .deferred

theorem guard_spec {L : Language α} {answer : Option (List α)}
    (h : ResultSpec L answer) (maxSymbols : Nat) :
    BoundedSpec L (guard maxSymbols answer) := by
  cases answer with
  | none => exact h
  | some value =>
      simp only [guard]
      split
      · exact h
      · trivial

def boundedMinimum (alphabet : List α) (test : C → α → Bool)
    (maxSymbols : Nat) (r : Regex C) : BoundedResult α :=
  guard maxSymbols (minimum alphabet test r)

theorem boundedMinimum_spec (alphabet : List α) (covers : ∀ a, a ∈ alphabet)
    (test : C → α → Bool) (maxSymbols : Nat) (r : Regex C) :
    BoundedSpec (r.denote test) (boundedMinimum alphabet test maxSymbols r) :=
  guard_spec (minimum_spec alphabet covers test r) maxSymbols

omit [LinearOrder α] in
theorem guard_empty_iff (maxSymbols : Nat) (answer : Option (List α)) :
    guard maxSymbols answer = .empty ↔ answer = none := by
  cases answer with
  | none => simp [guard]
  | some value => simp only [guard]; split <;> simp_all

omit [LinearOrder α] in
theorem output_limit_defers {word : List α} {maxSymbols : Nat}
    (h : maxSymbols < word.length) : guard maxSymbols (some word) = .deferred := by
  simp [guard, Nat.not_le.mpr h]

end RegexRel.MinimumWord
