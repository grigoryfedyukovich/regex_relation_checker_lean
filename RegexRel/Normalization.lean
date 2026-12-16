module

public import RegexRel.Core

@[expose] public section

/-!
# Semantics-preserving expression construction

Executable smart constructors and n-ary/repetition lowering for the binary
formal core.  These prove the algebraic rules used in the Rust residual layer;
they do not assert that the Rust hash/cache representation has been refined.
-/

universe u v
namespace RegexRel
namespace Regex

variable {C : Type u} {α : Type v}

def smartAlt [DecidableEq C] (r s : Regex C) : Regex C :=
  if r = .zero then s else
  if s = .zero then r else
  if r = s then r else .alt r s

def smartConcat (r s : Regex C) : Regex C :=
  match r, s with
  | .zero, _ => .zero
  | _, .zero => .zero
  | .eps, s => s
  | r, .eps => r
  | r, s => .concat r s

def smartStar (r : Regex C) : Regex C :=
  match r with
  | .zero | .eps => .eps
  | .star s => .star s
  | r => .star r

theorem smartAlt_correct [DecidableEq C] (test : C → α → Bool) (r s : Regex C) :
    denote test (smartAlt r s) = denote test r + denote test s := by
  by_cases hr : r = .zero
  · simp [smartAlt, hr]
  · by_cases hs : s = .zero
    · simp [smartAlt, hr, hs]
    · by_cases hrs : r = s
      · subst s
        simp [smartAlt, hr, Language.add_self]
      · simp [smartAlt, hr, hs, hrs]

theorem smartConcat_correct (test : C → α → Bool) (r s : Regex C) :
    denote test (smartConcat r s) = denote test r * denote test s := by
  cases r <;> cases s <;>
    simp only [smartConcat, denote_zero, denote_eps, denote_concat,
      zero_mul, mul_zero, one_mul, mul_one]

theorem smartStar_correct (test : C → α → Bool) (r : Regex C) :
    denote test (smartStar r) = KStar.kstar (denote test r) := by
  cases r <;> simp [smartStar, denote, kstar_idem]

def normalize [DecidableEq C] : Regex C → Regex C
  | .zero => .zero
  | .eps => .eps
  | .atom c => .atom c
  | .alt r s => smartAlt (normalize r) (normalize s)
  | .concat r s => smartConcat (normalize r) (normalize s)
  | .star r => smartStar (normalize r)

theorem normalize_correct [DecidableEq C] (test : C → α → Bool) (r : Regex C) :
    denote test (normalize r) = denote test r := by
  induction r with
  | zero => rfl
  | eps => rfl
  | atom c => rfl
  | alt r s ihr ihs =>
      simpa [normalize, denote, ihr, ihs] using
        smartAlt_correct test (normalize r) (normalize s)
  | concat r s ihr ihs =>
      simpa [normalize, denote, ihr, ihs] using
        smartConcat_correct test (normalize r) (normalize s)
  | star r ihr =>
      simpa [normalize, denote, ihr] using smartStar_correct test (normalize r)

/-- An empty alternation denotes the empty language, never epsilon. -/
def altList (rs : List (Regex C)) : Regex C := rs.foldr .alt .zero

/-- An empty concatenation denotes epsilon. -/
def concatList (rs : List (Regex C)) : Regex C := rs.foldr .concat .eps

def normalizedAltList [DecidableEq C] (rs : List (Regex C)) : Regex C :=
  rs.foldr smartAlt .zero

def normalizedConcatList (rs : List (Regex C)) : Regex C :=
  rs.foldr smartConcat .eps

theorem normalizedAltList_correct [DecidableEq C]
    (test : C → α → Bool) (rs : List (Regex C)) :
    denote test (normalizedAltList rs) = denote test (altList rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [normalizedAltList, altList, List.foldr_cons,
        smartAlt_correct, denote_alt] at *
      rw [ih]

theorem normalizedConcatList_correct (test : C → α → Bool) (rs : List (Regex C)) :
    denote test (normalizedConcatList rs) = denote test (concatList rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [normalizedConcatList, concatList, List.foldr_cons,
        smartConcat_correct, denote_concat] at *
      rw [ih]

def repeatExactly (r : Regex C) : Nat → Regex C
  | 0 => .eps
  | n + 1 => .concat r (repeatExactly r n)

theorem repeatExactly_correct (test : C → α → Bool) (r : Regex C) (n : Nat) :
    denote test (repeatExactly r n) = (denote test r) ^ n := by
  induction n with
  | zero => simp [repeatExactly]
  | succ n ih => simp [repeatExactly, ih, pow_succ']

def repeatAtLeast (r : Regex C) (n : Nat) : Regex C :=
  .concat (repeatExactly r n) (.star r)

def repeatBounded (r : Regex C) (lo hi : Nat) : Regex C :=
  .concat (repeatExactly r lo) (repeatExactly (.alt .eps r) (hi - lo))

theorem repeatAtLeast_correct (test : C → α → Bool) (r : Regex C) (n : Nat) :
    denote test (repeatAtLeast r n) =
      (denote test r) ^ n * KStar.kstar (denote test r) := by
  simp [repeatAtLeast, repeatExactly_correct]

/-- Algebraic lowering used for valid counted repetitions (`lo ≤ hi`).
The parser-side bound check is a separate frontend obligation. -/
theorem repeatBounded_correct (test : C → α → Bool) (r : Regex C) (lo hi : Nat) :
    denote test (repeatBounded r lo hi) =
      (denote test r) ^ lo * (1 + denote test r) ^ (hi - lo) := by
  simp [repeatBounded, repeatExactly_correct]

end Regex
end RegexRel
