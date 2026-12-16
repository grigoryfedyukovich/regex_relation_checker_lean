module

public import RegexRel.Brzozowski
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Antimirov partial derivatives

The algorithm uses genuine finite sets of residual expressions.  It is defined
independently of Brzozowski derivation; the proofs then relate both algorithms
through their denotations.  The interpretation of character classes is shared,
but no correctness assumption about either derivative implementation is used.
-/

universe u v

namespace RegexRel

variable {C : Type u} {α : Type v}

/-- A finite set of residual expressions denotes their language union. -/
def linearDenote (test : C → α → Bool) (S : Finset (Regex C)) : Language α :=
  {w | ∃ r ∈ S, w ∈ r.denote test}

@[simp] theorem mem_linearDenote (test : C → α → Bool)
    (S : Finset (Regex C)) (w : List α) :
    w ∈ linearDenote test S ↔ ∃ r ∈ S, w ∈ r.denote test := Iff.rfl

@[simp] theorem linearDenote_empty (test : C → α → Bool) :
    linearDenote test ∅ = 0 := by
  ext w
  simp only [mem_linearDenote, Finset.notMem_empty, false_and, exists_false,
    Language.notMem_zero]

@[simp] theorem linearDenote_singleton (test : C → α → Bool) (r : Regex C) :
    linearDenote test {r} = r.denote test := by
  ext w
  simp only [mem_linearDenote, Finset.mem_singleton, exists_eq_left]

variable [DecidableEq C]

@[simp] theorem linearDenote_union (test : C → α → Bool)
    (S T : Finset (Regex C)) :
    linearDenote test (S ∪ T) = linearDenote test S + linearDenote test T := by
  ext w
  simp only [mem_linearDenote, Finset.mem_union, Language.mem_add,
    or_and_right, exists_or]

/-- Mapping right-concatenation across a residual set is language product. -/
theorem linearDenote_image_concat (test : C → α → Bool)
    (S : Finset (Regex C)) (tail : Regex C) :
    linearDenote test (S.image (fun r => Regex.concat r tail)) =
      linearDenote test S * tail.denote test := by
  ext w
  constructor
  · rintro ⟨r, hr, hw⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hw
    exact Language.mem_mul.mpr ⟨u, ⟨s, hs, hu⟩, v, hv, huv⟩
  · intro hw
    obtain ⟨u, ⟨s, hs, hu⟩, v, hv, huv⟩ := Language.mem_mul.mp hw
    exact ⟨Regex.concat s tail, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      Language.mem_mul.mpr ⟨u, hu, v, hv, huv⟩⟩

/-- Eager finite-set Antimirov partial derivatives. -/
def partialDerive (test : C → α → Bool) : Regex C → α → Finset (Regex C)
  | .zero, _ => ∅
  | .eps, _ => ∅
  | .atom c, a => if test c a then {.eps} else ∅
  | .alt r s, a => partialDerive test r a ∪ partialDerive test s a
  | .concat r s, a =>
      (partialDerive test r a).image (fun q => .concat q s) ∪
        (if r.nullable then partialDerive test s a else ∅)
  | .star r, a => (partialDerive test r a).image (fun q => .concat q (.star r))

/-- Partial derivatives and the independently defined Brzozowski derivative
have equal languages, although their internal syntax need not be equal. -/
theorem partialDerive_eq_derive (test : C → α → Bool) (r : Regex C) (a : α) :
    linearDenote test (partialDerive test r a) =
      (Regex.derive test r a).denote test := by
  induction r with
  | zero => simp [partialDerive, Regex.derive]
  | eps => simp [partialDerive, Regex.derive]
  | atom c =>
      by_cases h : test c a = true <;> simp [partialDerive, Regex.derive, h]
  | alt r s ihr ihs =>
      simp [partialDerive, Regex.derive, ihr, ihs]
  | concat r s ihr ihs =>
      by_cases h : r.nullable = true <;>
        simp [partialDerive, Regex.derive, h, linearDenote_image_concat, ihr, ihs]
  | star r ihr =>
      simp [partialDerive, Regex.derive, linearDenote_image_concat, ihr]

/-- Antimirov's finite union computes the same left quotient. -/
theorem partialDerive_correct (test : C → α → Bool) (r : Regex C) (a : α) :
    linearDenote test (partialDerive test r a) = leftQuotient a (r.denote test) := by
  rw [partialDerive_eq_derive, Regex.derive_correct]

theorem mem_partialDerive (test : C → α → Bool) (r : Regex C) (a : α) (w : List α) :
    (∃ q ∈ partialDerive test r a, w ∈ q.denote test) ↔
      a :: w ∈ r.denote test := by
  change w ∈ linearDenote test (partialDerive test r a) ↔ _
  rw [partialDerive_correct]
  rfl

/-- Step an entire finite set by distributing the partial derivative over it. -/
def partialStep (test : C → α → Bool) (S : Finset (Regex C)) (a : α) :
    Finset (Regex C) :=
  S.biUnion (fun r => partialDerive test r a)

theorem mem_partialStep (test : C → α → Bool) (S : Finset (Regex C))
    (a : α) (w : List α) :
    w ∈ linearDenote test (partialStep test S a) ↔
      a :: w ∈ linearDenote test S := by
  constructor
  · rintro ⟨q, hq, hw⟩
    obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
    exact ⟨r, hr, (mem_partialDerive test r a w).mp ⟨q, hqr, hw⟩⟩
  · rintro ⟨r, hr, hw⟩
    obtain ⟨q, hq, hqw⟩ := (mem_partialDerive test r a w).mpr hw
    exact ⟨q, Finset.mem_biUnion.mpr ⟨r, hr, hq⟩, hqw⟩

/-- Consume a word using finite sets of partial derivatives. -/
def partialWord (test : C → α → Bool) : Finset (Regex C) → List α → Finset (Regex C)
  | S, [] => S
  | S, a :: w => partialWord test (partialStep test S a) w

theorem mem_partialWord (test : C → α → Bool) (S : Finset (Regex C))
    (consumed suffix : List α) :
    suffix ∈ linearDenote test (partialWord test S consumed) ↔
      consumed ++ suffix ∈ linearDenote test S := by
  induction consumed generalizing S with
  | nil => simp [partialWord]
  | cons a consumed ih =>
      simpa only [partialWord, List.cons_append, mem_partialStep] using
        (ih (partialStep test S a))

/-- Executable nullability of a finite residual set. -/
def linearNullable (S : Finset (Regex C)) : Bool :=
  decide (∃ r ∈ S, r.nullable = true)

omit [DecidableEq C] in
theorem linearNullable_correct (test : C → α → Bool) (S : Finset (Regex C)) :
    linearNullable S = true ↔ [] ∈ linearDenote test S := by
  simp [linearNullable, mem_linearDenote, Regex.nullable_correct test]

/-- Executable full-string matching through Antimirov partial derivatives. -/
def antimirovMatch (test : C → α → Bool) (r : Regex C) (w : List α) : Bool :=
  linearNullable (partialWord test {r} w)

theorem antimirovMatch_correct (test : C → α → Bool) (r : Regex C) (w : List α) :
    antimirovMatch test r w = true ↔ w ∈ r.denote test := by
  rw [antimirovMatch, linearNullable_correct test, mem_partialWord,
    List.append_nil, linearDenote_singleton]

end RegexRel
