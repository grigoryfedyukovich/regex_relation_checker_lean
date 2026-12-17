module

public import RegexRel.RustQuickSortControl
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Rust stable-quicksort pivot selection

This module models the concrete index/control semantics of Rust 1.99.1
`slice::sort::shared::pivot::choose_pivot` for the successful pure-callback
fragment.  It records the exact two-or-three comparison `median3` decision,
the recursive pseudomedian sample geometry at offsets `0`, `4 * (n / 8)` and
`7 * (n / 8)`, source-order observation concatenation, the `len < 8` abort
boundary, the `len < 64` direct median boundary, and the returned index bound.

The comparator is represented as a pure Boolean function on logical element
indices.  The trace therefore records which two logical positions were
observed and the Boolean answer.  Raw pointers, `offset_from_unsigned`, usize
machine arithmetic, mutable/stateful comparison callbacks, panic behavior,
and the `assert_unchecked` compiler contract remain separate obligations.
-/

namespace RegexRel.RustPivotSelection

universe u

/-- One source comparator call between two logical positions. -/
structure Observation where
  left : Nat
  right : Nat
  answer : Bool
  deriving DecidableEq, Repr

/-- The pure logical observation produced by calling the comparator. -/
def observe (less : Nat → Nat → Bool) (left right : Nat) : Observation :=
  ⟨left, right, less left right⟩

/-- A pivot candidate together with the comparator calls used to select it. -/
structure Selection where
  index : Nat
  observations : List Observation
  deriving DecidableEq, Repr

/-- Every observation agrees with the pure comparator and both of its indices,
as well as the selected index, are inside the represented slice. -/
def Selection.Valid (less : Nat → Nat → Bool) (limit : Nat) (selection : Selection) : Prop :=
  selection.index < limit ∧
    ∀ observation ∈ selection.observations,
      observation.left < limit ∧ observation.right < limit ∧
        observation.answer = less observation.left observation.right

/-- Rust `median3`: compare `a` with `b`, then `a` with `c`; exactly when those
answers agree, compare `b` with `c`.  Boolean xor is represented by inequality. -/
def median3 (less : Nat → Nat → Bool) (a b c : Nat) : Selection :=
  let x := less a b
  let y := less a c
  if x = y then
    let z := less b c
    { index := if z ≠ x then c else b
      observations := [observe less a b, observe less a c, observe less b c] }
  else
    { index := a
      observations := [observe less a b, observe less a c] }

/-- The returned median-of-three candidate is one of the three sampled positions. -/
theorem median3_index_cases (less : Nat → Nat → Bool) (a b c : Nat) :
    (median3 less a b c).index = a ∨
      (median3 less a b c).index = b ∨
      (median3 less a b c).index = c := by
  cases hab : less a b <;>
    cases hac : less a c <;>
      cases hbc : less b c <;>
        simp [median3, hab, hac, hbc]

/-- Exact source observation order when the first two Boolean results disagree. -/
theorem median3_observations_disagree (less : Nat → Nat → Bool) (a b c : Nat)
    (h : less a b ≠ less a c) :
    (median3 less a b c).observations =
      [observe less a b, observe less a c] := by
  simp [median3, h]

/-- Exact source observation order when the first two Boolean results agree. -/
theorem median3_observations_agree (less : Nat → Nat → Bool) (a b c : Nat)
    (h : less a b = less a c) :
    (median3 less a b c).observations =
      [observe less a b, observe less a c, observe less b c] := by
  simp [median3, h]

/-- Rust `median3` performs exactly two or three comparator calls. -/
theorem median3_observation_count (less : Nat → Nat → Bool) (a b c : Nat) :
    (median3 less a b c).observations.length =
      if less a b = less a c then 3 else 2 := by
  by_cases h : less a b = less a c <;> simp [median3, h]

/-- All `median3` observations and its result stay within any common bound on
its three sampled positions. -/
theorem median3_valid (less : Nat → Nat → Bool) (limit a b c : Nat)
    (ha : a < limit) (hb : b < limit) (hc : c < limit) :
    (median3 less a b c).Valid less limit := by
  cases hab : less a b <;>
    cases hac : less a c <;>
      cases hbc : less b c <;>
        simp [Selection.Valid, median3, observe, hab, hac, hbc, ha, hb, hc]

/-- Concatenate the source-ordered traces from the three recursive samples and
then the final `median3`, retaining the final candidate. -/
def Selection.combine (first second third final : Selection) : Selection :=
  { index := final.index
    observations := first.observations ++ second.observations ++
      third.observations ++ final.observations }

/-- Validity is closed under the source-order trace concatenation. -/
theorem Selection.combine_valid (less : Nat → Nat → Bool) (limit : Nat)
    (first second third final : Selection)
    (hfirst : first.Valid less limit)
    (hsecond : second.Valid less limit)
    (hthird : third.Valid less limit)
    (hfinal : final.Valid less limit) :
    (Selection.combine first second third final).Valid less limit := by
  refine ⟨hfinal.1, ?_⟩
  intro observation hmem
  change observation ∈ first.observations ++ second.observations ++
      third.observations ++ final.observations at hmem
  rcases List.mem_append.mp hmem with hprefix | hfinalMem
  · rcases List.mem_append.mp hprefix with hprefix | hthirdMem
    · rcases List.mem_append.mp hprefix with hfirstMem | hsecondMem
      · exact hfirst.2 observation hfirstMem
      · exact hsecond.2 observation hsecondMem
    · exact hthird.2 observation hthirdMem
  · exact hfinal.2 observation hfinalMem

/-- The recursive source branch can only run with a positive child region. -/
theorem pseudomedian_child_pos {n : Nat} (h : 64 ≤ n * 8) : 0 < n / 8 := by
  omega

/-- Every recursive pseudomedian call strictly decreases its region length. -/
theorem pseudomedian_child_lt {n : Nat} (h : 64 ≤ n * 8) : n / 8 < n := by
  omega

/-- The three source subregions stay inside their parent region. -/
theorem pseudomedian_subregions_fit (base n limit : Nat)
    (hrec : 64 ≤ n * 8) (hfit : base + n ≤ limit) :
    base + n / 8 ≤ limit ∧
      base + (n / 8) * 4 + n / 8 ≤ limit ∧
      base + (n / 8) * 7 + n / 8 ≤ limit := by
  omega

/-- Source-shaped recursive pseudomedian selection.  Each recursive assignment
is evaluated in source order, so its trace is concatenated first/second/third
before the final median-of-three observations. -/
def median3Rec (less : Nat → Nat → Bool) (a b c n : Nat) : Selection :=
  if h : 64 ≤ n * 8 then
    let n8 := n / 8
    let first := median3Rec less a (a + n8 * 4) (a + n8 * 7) n8
    let second := median3Rec less b (b + n8 * 4) (b + n8 * 7) n8
    let third := median3Rec less c (c + n8 * 4) (c + n8 * 7) n8
    let final := median3 less first.index second.index third.index
    Selection.combine first second third final
  else
    median3 less a b c
termination_by n
decreasing_by all_goals omega

/-- Exact nonrecursive pseudomedian boundary. -/
theorem median3Rec_stop (less : Nat → Nat → Bool) (a b c n : Nat)
    (h : n * 8 < 64) :
    median3Rec less a b c n = median3 less a b c := by
  rw [median3Rec]
  simp [show ¬ 64 ≤ n * 8 by omega]

/-- Exact recursive pseudomedian expansion, including source evaluation order. -/
theorem median3Rec_step (less : Nat → Nat → Bool) (a b c n : Nat)
    (h : 64 ≤ n * 8) :
    median3Rec less a b c n =
      let n8 := n / 8
      let first := median3Rec less a (a + n8 * 4) (a + n8 * 7) n8
      let second := median3Rec less b (b + n8 * 4) (b + n8 * 7) n8
      let third := median3Rec less c (c + n8 * 4) (c + n8 * 7) n8
      let final := median3 less first.index second.index third.index
      Selection.combine first second third final := by
  rw [median3Rec]
  simp [h]

/-- Recursive pseudomedian selection never reads or returns outside the three
represented input regions. -/
theorem median3Rec_valid (less : Nat → Nat → Bool) (limit a b c n : Nat)
    (hn : 0 < n)
    (ha : a + n ≤ limit) (hb : b + n ≤ limit) (hc : c + n ≤ limit) :
    (median3Rec less a b c n).Valid less limit := by
  induction n using Nat.strongRecOn generalizing a b c with
  | ind n ih =>
      by_cases hrec : 64 ≤ n * 8
      · rw [median3Rec_step less a b c n hrec]
        dsimp only
        have hn8 : 0 < n / 8 := pseudomedian_child_pos hrec
        have hlt : n / 8 < n := pseudomedian_child_lt hrec
        have hfa := pseudomedian_subregions_fit a n limit hrec ha
        have hfb := pseudomedian_subregions_fit b n limit hrec hb
        have hfc := pseudomedian_subregions_fit c n limit hrec hc
        have firstValid := ih (n / 8) hlt a (a + (n / 8) * 4)
          (a + (n / 8) * 7) hn8 hfa.1 hfa.2.1 hfa.2.2
        have secondValid := ih (n / 8) hlt b (b + (n / 8) * 4)
          (b + (n / 8) * 7) hn8 hfb.1 hfb.2.1 hfb.2.2
        have thirdValid := ih (n / 8) hlt c (c + (n / 8) * 4)
          (c + (n / 8) * 7) hn8 hfc.1 hfc.2.1 hfc.2.2
        exact Selection.combine_valid less limit _ _ _ _
          firstValid secondValid thirdValid
          (median3_valid less limit _ _ _ firstValid.1 secondValid.1 thirdValid.1)
      · rw [median3Rec_stop less a b c n (by omega)]
        exact median3_valid less limit a b c (by omega) (by omega) (by omega)

/-- Top-level source sampling geometry for every non-aborting input. -/
theorem choosePivot_sample_regions (length : Nat) (h : 8 ≤ length) :
    let n := length / 8
    0 < n ∧ n ≤ length ∧ n * 4 + n ≤ length ∧ n * 7 + n ≤ length := by
  dsimp only
  omega

/-- Logical projection of Rust `choose_pivot`.  `none` is the `len < 8` abort;
all successful results retain the complete pure comparator trace. -/
def choosePivot (less : Nat → Nat → Bool) (length : Nat) : Option Selection :=
  if length < 8 then
    none
  else
    let n := length / 8
    if length < 64 then
      some (median3 less 0 (n * 4) (n * 7))
    else
      some (median3Rec less 0 (n * 4) (n * 7) n)

@[simp] theorem choosePivot_abort (less : Nat → Nat → Bool) (length : Nat)
    (h : length < 8) : choosePivot less length = none := by
  simp [choosePivot, h]

/-- Exact direct-median path for lengths 8 through 63. -/
theorem choosePivot_direct (less : Nat → Nat → Bool) (length : Nat)
    (h8 : 8 ≤ length) (h64 : length < 64) :
    choosePivot less length =
      some (median3 less 0 ((length / 8) * 4) ((length / 8) * 7)) := by
  simp [choosePivot, show ¬ length < 8 by omega, h64]

/-- Exact recursive-pseudomedian path for lengths at least 64. -/
theorem choosePivot_recursive (less : Nat → Nat → Bool) (length : Nat)
    (h64 : 64 ≤ length) :
    choosePivot less length =
      some (median3Rec less 0 ((length / 8) * 4) ((length / 8) * 7)
        (length / 8)) := by
  simp [choosePivot, show ¬ length < 8 by omega, show ¬ length < 64 by omega]

/-- The abort projection is exact. -/
theorem choosePivot_none_iff (less : Nat → Nat → Bool) (length : Nat) :
    choosePivot less length = none ↔ length < 8 := by
  by_cases h8 : length < 8
  · simp [choosePivot, h8]
  · by_cases h64 : length < 64 <;> simp [choosePivot, h8, h64]

/-- Every non-aborting source call returns a candidate whose index and complete
comparison trace are in bounds and whose recorded answers equal the pure
comparator observations. -/
theorem choosePivot_valid (less : Nat → Nat → Bool) (length : Nat)
    (h8 : 8 ≤ length) :
    ∃ selection,
      choosePivot less length = some selection ∧ selection.Valid less length := by
  have hsamples := choosePivot_sample_regions length h8
  have hn : 0 < length / 8 := hsamples.1
  have hfour : (length / 8) * 4 + length / 8 ≤ length := hsamples.2.2.1
  have hseven : (length / 8) * 7 + length / 8 ≤ length := hsamples.2.2.2
  by_cases h64 : length < 64
  · refine ⟨median3 less 0 ((length / 8) * 4) ((length / 8) * 7),
      choosePivot_direct less length h8 h64, ?_⟩
    exact median3_valid less length 0 ((length / 8) * 4) ((length / 8) * 7)
      (by omega) (by omega) (by omega)
  · have h64' : 64 ≤ length := by omega
    refine ⟨median3Rec less 0 ((length / 8) * 4) ((length / 8) * 7)
        (length / 8), choosePivot_recursive less length h64', ?_⟩
    exact median3Rec_valid less length 0 ((length / 8) * 4) ((length / 8) * 7)
      (length / 8) hn (by omega) hfour hseven

/-- Any successful return, not merely the canonical witness from
`choosePivot_valid`, satisfies the complete in-bounds observation contract. -/
theorem choosePivot_some_valid (less : Nat → Nat → Bool) (length : Nat)
    (selection : Selection) (h8 : 8 ≤ length)
    (hchoose : choosePivot less length = some selection) :
    selection.Valid less length := by
  obtain ⟨expected, hexpected, hvalid⟩ := choosePivot_valid less length h8
  have heq : expected = selection := Option.some.inj (hexpected.symm.trans hchoose)
  simpa [heq] using hvalid

/-- This discharges the `assert_unchecked(index < v.len())` arithmetic fact in
the natural-number/pure-callback model. -/
theorem choosePivot_index_lt (less : Nat → Nat → Bool) (length : Nat)
    (selection : Selection) (h8 : 8 ≤ length)
    (hchoose : choosePivot less length = some selection) :
    selection.index < length :=
  (choosePivot_some_valid less length selection h8 hchoose).1

/-- An in-bounds selected index yields exactly the pivot decomposition consumed
by Stage46's post-pivot quicksort control model. -/
theorem choosePivot_represented {T : Type u} (less : Nat → Nat → Bool)
    (entries : List T) (selection : Selection) (h8 : 8 ≤ entries.length)
    (hchoose : choosePivot less entries.length = some selection) :
    ∃ pivot,
      entries[selection.index]? = some pivot ∧
        RustQuickSortControl.represented (entries.take selection.index) pivot
          (entries.drop (selection.index + 1)) = entries := by
  have hbound : selection.index < entries.length :=
    choosePivot_index_lt less entries.length selection h8 hchoose
  let pivot := entries[selection.index]
  have hget : entries[selection.index]? = some pivot := by
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨hbound, rfl⟩
  refine ⟨pivot, hget, ?_⟩
  unfold RustQuickSortControl.represented
  dsimp only [pivot]
  rw [← List.drop_eq_getElem_cons hbound, List.take_append_drop]

end RegexRel.RustPivotSelection
