module

public import RegexRel.Antimirov

@[expose] public section

/-!
# Deferred partial-derivative construction

`RawForm` models deferred unions and right-concatenations from `antimirov.rs`.
Theorems establish exact finite-set agreement with eager partial derivatives,
and language agreement for an evaluator that accumulates pending tails.

This is an acyclic tree model.  Rust `Rc` sharing, pointer-keyed memoization,
cached hashes, and normalized n-ary concatenation are not silently included in
the proof: they require a further representation refinement.
-/

universe u v

namespace RegexRel

inductive RawForm (C : Type u) where
  | empty
  | leaf (r : Regex C)
  | union (left right : RawForm C)
  | thenAll (body : RawForm C) (tail : Regex C)
  deriving Repr

namespace RawForm

variable {C : Type u} {α : Type v} [DecidableEq C]

/-- A batched union, represented by a finite tree of deferred unions. -/
def unionMany : List (RawForm C) → RawForm C
  | [] => .empty
  | f :: fs => .union f (unionMany fs)

/-- Eagerly interpret the deferred tree as a finite set of residuals. -/
def flatten : RawForm C → Finset (Regex C)
  | .empty => ∅
  | .leaf r => {r}
  | .union left right => flatten left ∪ flatten right
  | .thenAll body tail => (flatten body).image (fun r => .concat r tail)

/-- Direct language interpretation of the deferred operations. -/
def denote (test : C → α → Bool) : RawForm C → Language α
  | .empty => 0
  | .leaf r => r.denote test
  | .union left right => denote test left + denote test right
  | .thenAll body tail => denote test body * tail.denote test

theorem flatten_correct (test : C → α → Bool) (f : RawForm C) :
    linearDenote test f.flatten = f.denote test := by
  induction f with
  | empty => simp [flatten, denote]
  | leaf r => simp [flatten, denote]
  | union left right ihl ihr => simp [flatten, denote, ihl, ihr]
  | thenAll body tail ih =>
      simp [flatten, denote, linearDenote_image_concat, ih]

/-- Flatten with an accumulated right context.  The order `tail ++ pending`
in the nested `thenAll` case is essential for noncommutative concatenation. -/
def flattenWithTail : RawForm C → Regex C → Finset (Regex C)
  | .empty, _ => ∅
  | .leaf r, pending => {.concat r pending}
  | .union left right, pending =>
      flattenWithTail left pending ∪ flattenWithTail right pending
  | .thenAll body tail, pending => flattenWithTail body (.concat tail pending)

/-- Pending-tail accumulation preserves the complete language, including the
order of all nested concatenations. -/
theorem flattenWithTail_correct (test : C → α → Bool) (f : RawForm C)
    (pending : Regex C) :
    linearDenote test (flattenWithTail f pending) =
      f.denote test * pending.denote test := by
  induction f generalizing pending with
  | empty => simp [flattenWithTail, denote]
  | leaf r => simp [flattenWithTail, denote]
  | union left right ihl ihr =>
      simp [flattenWithTail, denote, ihl, ihr, add_mul]
  | thenAll body tail ih =>
      simp [flattenWithTail, denote, ih, mul_assoc]

/-- Flatten once with the empty pending context. -/
def flattenAccum (f : RawForm C) : Finset (Regex C) :=
  flattenWithTail f .eps

theorem flattenAccum_eq_flatten_language (test : C → α → Bool) (f : RawForm C) :
    linearDenote test (flattenAccum f) = linearDenote test f.flatten := by
  rw [flattenAccum, flattenWithTail_correct, Regex.denote_eps, mul_one, flatten_correct]

/-- Lazy construction of one partial derivative. -/
def partialDerive (test : C → α → Bool) : Regex C → α → RawForm C
  | .zero, _ => .empty
  | .eps, _ => .empty
  | .atom c, a => if test c a then .leaf .eps else .empty
  | .alt r s, a => .union (partialDerive test r a) (partialDerive test s a)
  | .concat r s, a =>
      if r.nullable then
        .union (.thenAll (partialDerive test r a) s) (partialDerive test s a)
      else .thenAll (partialDerive test r a) s
  | .star r, a => .thenAll (partialDerive test r a) (.star r)

/-- Deferral followed by flattening agrees exactly with the eager finite set.
This is stronger than equality of the languages they denote. -/
theorem flatten_partialDerive (test : C → α → Bool) (r : Regex C) (a : α) :
    (partialDerive test r a).flatten = RegexRel.partialDerive test r a := by
  induction r with
  | zero => rfl
  | eps => rfl
  | atom c =>
      by_cases h : test c a = true <;>
        simp [partialDerive, RegexRel.partialDerive, flatten, h]
  | alt r s ihr ihs =>
      simp [partialDerive, RegexRel.partialDerive, flatten, ihr, ihs]
  | concat r s ihr ihs =>
      by_cases h : r.nullable = true <;>
        simp [partialDerive, RegexRel.partialDerive, flatten, h, ihr, ihs]
  | star r ihr =>
      simp [partialDerive, RegexRel.partialDerive, flatten, ihr]

theorem partialDerive_correct (test : C → α → Bool) (r : Regex C) (a : α) :
    (partialDerive test r a).denote test = leftQuotient a (r.denote test) := by
  rw [← flatten_correct, flatten_partialDerive, RegexRel.partialDerive_correct]

/-- The accumulator evaluation has the same partial-derivative semantics. -/
theorem flattenAccum_partialDerive_correct (test : C → α → Bool)
    (r : Regex C) (a : α) :
    linearDenote test (flattenAccum (partialDerive test r a)) =
      leftQuotient a (r.denote test) := by
  rw [flattenAccum_eq_flatten_language, flatten_partialDerive,
    RegexRel.partialDerive_correct]

theorem mem_flatten_unionMany (forms : List (RawForm C)) (r : Regex C) :
    r ∈ (unionMany forms).flatten ↔ ∃ f ∈ forms, r ∈ f.flatten := by
  induction forms with
  | nil => simp [unionMany, flatten]
  | cons f fs ih =>
      simp [unionMany, flatten, ih]

/-- Batch every member of a list before the single final flatten operation,
as the production linear-form step does. -/
def partialList (test : C → α → Bool) (rs : List (Regex C)) (a : α) : RawForm C :=
  unionMany (rs.map (fun r => partialDerive test r a))

/-- Batched lazy construction agrees with the eager finite-set transition;
input list ordering and duplicate members have no semantic effect. -/
theorem flatten_partialList (test : C → α → Bool) (rs : List (Regex C)) (a : α) :
    (partialList test rs a).flatten = partialStep test rs.toFinset a := by
  ext q
  simp [partialList, mem_flatten_unionMany, partialStep,
    Finset.mem_biUnion, flatten_partialDerive]

end RawForm
end RegexRel
