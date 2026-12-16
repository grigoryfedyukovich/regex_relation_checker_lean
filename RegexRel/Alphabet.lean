module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Scalar and symbolic character-class semantics

The universe is Unicode scalar values.  Classes remain symbolic; matching does
not enumerate the Unicode alphabet.  This is the semantic interface for the
regex algorithms, not yet a refinement proof for Rust's normalized intervals.
-/

namespace RegexRel

def IsScalar (n : Nat) : Prop :=
  n ≤ 0x10FFFF ∧ (n < 0xD800 ∨ 0xDFFF < n)

instance scalarDecidable (n : Nat) : Decidable (IsScalar n) :=
  inferInstanceAs (Decidable (n ≤ 0x10FFFF ∧ (n < 0xD800 ∨ 0xDFFF < n)))

abbrev Scalar := {n : Nat // IsScalar n}

inductive Alphabet where
  | ascii
  | unicode
  deriving DecidableEq, Repr

def Alphabet.admits : Alphabet → Scalar → Bool
  | .ascii, c => decide (c.val ≤ 0x7F)
  | .unicode, _ => true

@[simp] theorem unicode_admits (c : Scalar) : Alphabet.unicode.admits c = true := rfl

theorem ascii_admits_iff (c : Scalar) :
    Alphabet.ascii.admits c = true ↔ c.val ≤ 0x7F := by
  simp [Alphabet.admits]

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Interval.contains (i : Interval) (c : Scalar) : Bool :=
  decide (i.lo ≤ c.val ∧ c.val ≤ i.hi)

theorem Interval.contains_iff (i : Interval) (c : Scalar) :
    i.contains c = true ↔ i.lo ≤ c.val ∧ c.val ≤ i.hi := by
  simp [Interval.contains]

inductive CharClass where
  | interval (i : Interval)
  | union (s t : CharClass)
  | inter (s t : CharClass)
  | complement (s : CharClass)
  | universal
  deriving DecidableEq, Repr

/-- Complements are relative to the configured alphabet, including nested
complements.  Every class interpretation clips to the same alphabet. -/
def CharClass.test (alphabet : Alphabet) : CharClass → Scalar → Bool
  | .interval i, c => alphabet.admits c && i.contains c
  | .union s t, c => s.test alphabet c || t.test alphabet c
  | .inter s t, c => s.test alphabet c && t.test alphabet c
  | .complement s, c => alphabet.admits c && !s.test alphabet c
  | .universal, c => alphabet.admits c

theorem CharClass.test_admits (alphabet : Alphabet) (s : CharClass) (c : Scalar) :
    s.test alphabet c = true → alphabet.admits c = true := by
  induction s with
  | interval i => simp [test, Bool.and_eq_true]; exact fun h _ => h
  | union s t ihs iht =>
      simp only [test, Bool.or_eq_true]
      exact fun h => h.elim ihs iht
  | inter s t ihs iht =>
      simp only [test, Bool.and_eq_true]
      exact fun h => ihs h.1
  | complement s ih => simp [test, Bool.and_eq_true]; exact fun h _ => h
  | universal => exact id

theorem CharClass.union_correct (alphabet : Alphabet) (s t : CharClass) (c : Scalar) :
    (CharClass.union s t).test alphabet c = true ↔
      s.test alphabet c = true ∨ t.test alphabet c = true := by
  simp [test]

theorem CharClass.inter_correct (alphabet : Alphabet) (s t : CharClass) (c : Scalar) :
    (CharClass.inter s t).test alphabet c = true ↔
      s.test alphabet c = true ∧ t.test alphabet c = true := by
  simp [test]

theorem CharClass.complement_correct (alphabet : Alphabet) (s : CharClass) (c : Scalar) :
    (CharClass.complement s).test alphabet c = true ↔
      alphabet.admits c = true ∧ s.test alphabet c = false := by
  simp [test]

def literal (n : Nat) : CharClass := .interval ⟨n, n⟩

def digit : CharClass := .interval ⟨0x30, 0x39⟩

def wordClass : CharClass :=
  .union (.union (.interval ⟨0x41, 0x5A⟩) (.interval ⟨0x61, 0x7A⟩))
    (.union digit (literal 0x5F))

def spaceClass : CharClass := .union (.interval ⟨0x09, 0x0D⟩) (literal 0x20)

def dot (matchesNewline : Bool) : CharClass :=
  if matchesNewline then .universal else .complement (literal 0x0A)

theorem literal_correct (alphabet : Alphabet) (n : Nat) (c : Scalar) :
    (literal n).test alphabet c = true ↔ alphabet.admits c = true ∧ c.val = n := by
  simp only [literal, CharClass.test, Bool.and_eq_true, Interval.contains,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h, hlo, hhi⟩
    exact ⟨h, Nat.le_antisymm hhi hlo⟩
  · rintro ⟨h, heq⟩
    exact ⟨h, by omega, by omega⟩

theorem dot_correct (alphabet : Alphabet) (b : Bool) (c : Scalar) :
    (dot b).test alphabet c = true ↔
      alphabet.admits c = true ∧ (b = true ∨ c.val ≠ 0x0A) := by
  cases b with
  | true => simp [dot, CharClass.test]
  | false =>
      rw [dot, if_neg Bool.false_ne_true, CharClass.complement_correct]
      simp only [Bool.false_eq_true, false_or]
      have hnot : (literal 0x0A).test alphabet c = false ↔
          ¬ (alphabet.admits c = true ∧ c.val = 0x0A) := by
        rw [← literal_correct]
        cases (literal 0x0A).test alphabet c <;> simp
      rw [hnot]
      constructor
      · rintro ⟨ha, hn⟩
        exact ⟨ha, fun he => hn ⟨ha, he⟩⟩
      · rintro ⟨ha, hn⟩
        exact ⟨ha, fun he => hn he.2⟩

/-- Marker freshness is structural in the model.  Encoding markers as Rust
scalars requires a separate injection/disjointness proof. -/
abbrev ExtendedAlphabet (Marker : Type) := Sum Scalar Marker

theorem ordinary_ne_marker {Marker : Type} (c : Scalar) (m : Marker) :
    (Sum.inl c : ExtendedAlphabet Marker) ≠ Sum.inr m := by
  intro h
  cases h

end RegexRel
