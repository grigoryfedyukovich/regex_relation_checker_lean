module

public import RegexRel.Search

@[expose] public section

/-! # Definitive results and composition of checked attempts -/

namespace RegexRel.Policies

inductive Verdict where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def Sound (property : Prop) : Verdict → Prop
  | .yes => property
  | .no => ¬ property
  | .unknown => True

/-- Select the first definitive result. This models scheduling only: it does
not assert that an arbitrary supplied component is correct. -/
def firstDefinitive (first second : Verdict) : Verdict :=
  match first with
  | .unknown => second
  | result => result

theorem firstDefinitive_sound {property : Prop} {first second : Verdict}
    (hfirst : Sound property first) (hsecond : Sound property second) :
    Sound property (firstDefinitive first second) := by
  cases first <;> assumption

theorem definitive_agreement {property : Prop} {left right : Verdict}
    (hleft : Sound property left) (hright : Sound property right)
    (left_definitive : left ≠ .unknown) (right_definitive : right ≠ .unknown) :
    left = right := by
  cases left <;> cases right <;> simp_all [Sound]

/-- Unlike an arbitrary soundness hypothesis, this constructor consumes an
actual successful executable certificate check. -/
def invariantAttempt {α σ : Type} [Fintype α] [DecidableEq σ]
    (M : Machine α σ) (good : σ → Bool) (fuel : Nat) : Verdict :=
  if Search.verifyWithFuel M good fuel then .yes else .unknown

theorem invariantAttempt_sound {α σ : Type} [Fintype α] [DecidableEq σ]
    (M : Machine α σ) (good : σ → Bool) (fuel : Nat) :
    Sound (∀ word, good (M.run word) = true) (invariantAttempt M good fuel) := by
  unfold invariantAttempt
  split
  · rename_i h
    exact fun word => Search.verifyWithFuel_sound M good fuel h word
  · trivial

end RegexRel.Policies
