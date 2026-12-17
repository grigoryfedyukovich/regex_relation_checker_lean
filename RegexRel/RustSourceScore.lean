module

public import RegexRel.RustSourceKey

@[expose] public section

/-!
# The corrected source candidate score

`exprSize` follows Rust Fix04's `expr_size`, including the saturation introduced
by Fix03. The cap is the machine's maximum score, represented by a natural
number: every addition and multiplication is clamped separately. N-ary nodes
fold from one in source child order. Repetition first clamps the upper bound
(or lower bound for an unbounded repeat) plus one, raises that to at least two,
and limits the weight to eight.

All source spans are ignored, including descendant spans. Consequently equal
canonical structural keys have equal scores. In a score-consistent candidate
dictionary the `collect_subexprs` replacement-on-larger-score branch cannot
replace an existing entry after an equal-key collision.
-/

namespace RegexRel.RustSourceScore

open RustAstAdapter RustSourceKey

def satAdd (cap a b : Nat) : Nat := min cap (a + b)

def satMul (cap a b : Nat) : Nat := min cap (a * b)

theorem satAdd_le (cap a b : Nat) : satAdd cap a b ≤ cap := min_le_left _ _

theorem satMul_le (cap a b : Nat) : satMul cap a b ≤ cap := min_le_left _ _

theorem satAdd_exact (cap a b : Nat) (h : a + b ≤ cap) : satAdd cap a b = a + b :=
  min_eq_right h

theorem satMul_exact (cap a b : Nat) (h : a * b ≤ cap) : satMul cap a b = a * b :=
  min_eq_right h

def repeatWeight (cap lo : Nat) (hi : Option Nat) : Nat :=
  min 8 (max 2 (satAdd cap (hi.getD lo) 1))

/-- The map followed by fold is the same ordered fold as the Rust iterator. -/
def exprSize (cap : Nat) : Expr → Nat
  | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => 1
  | .concat parts _ | .alt parts _ => (parts.map (exprSize cap)).foldl (satAdd cap) 1
  | .repeat body lo hi _ => satAdd cap (satMul cap (exprSize cap body) (repeatWeight cap lo hi)) 1

theorem exprSize_concat_fold (cap : Nat) (parts : List Expr) (span : Span) :
    exprSize cap (.concat parts span) =
      parts.foldl (fun total part => satAdd cap total (exprSize cap part)) 1 := by
  simp only [exprSize, List.foldl_map]

theorem exprSize_alt_fold (cap : Nat) (parts : List Expr) (span : Span) :
    exprSize cap (.alt parts span) =
      parts.foldl (fun total part => satAdd cap total (exprSize cap part)) 1 := by
  simp only [exprSize, List.foldl_map]

theorem foldl_satAdd_le (cap : Nat) (values : List Nat) (initial : Nat)
    (hi : initial ≤ cap) : values.foldl (satAdd cap) initial ≤ cap := by
  induction values generalizing initial with
  | nil => exact hi
  | cons value values ih => exact ih _ (satAdd_le cap initial value)

/-- Leaves use score one, so a nonzero machine cap is the only bound premise. -/
theorem exprSize_le (cap : Nat) (r : Expr) (hcap : 1 ≤ cap) : exprSize cap r ≤ cap := by
  cases r with
  | empty s | literal value s | charSet set s | anchorStart s | anchorEnd s =>
      simpa only [exprSize] using hcap
  | concat parts s | alt parts s =>
      simpa only [exprSize] using foldl_satAdd_le cap (parts.map (exprSize cap)) 1 hcap
  | «repeat» body lo hi s =>
      simpa only [exprSize] using satAdd_le cap
        (satMul cap (exprSize cap body) (repeatWeight cap lo hi)) 1

@[simp] theorem exprSize_withSpan (cap : Nat) (r : Expr) (span : Span) :
    exprSize cap (r.withSpan span) = exprSize cap r := by
  cases r <;> simp only [Expr.withSpan, exprSize]

/-- Clearing all spans, not just the root span, leaves the score unchanged. -/
@[simp] theorem exprSize_key (cap : Nat) (r : Expr) :
    exprSize cap (key r) = exprSize cap r := by
  unfold key
  induction r using Expr.rec
      (motive_2 := fun rs =>
        rs.map (fun r => exprSize cap (zeroSpans r)) = rs.map (exprSize cap)) with
  | empty s | literal value s | charSet set s | anchorStart s | anchorEnd s =>
      simp only [zeroSpans, exprSize]
  | concat rs s ih | alt rs s ih =>
      simp only [zeroSpans, exprSize, List.map_map, Function.comp_def, ih]
  | «repeat» body lo hi s ih => simp only [zeroSpans, exprSize, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem exprSize_key_eq (cap : Nat) {left right : Expr} (h : key left = key right) :
    exprSize cap left = exprSize cap right := by
  simpa only [exprSize_key] using congrArg (exprSize cap) h

theorem exprSize_sameKey (cap : Nat) {left right : Expr} (h : sameKey left right = true) :
    exprSize cap left = exprSize cap right :=
  exprSize_key_eq cap ((sameKey_iff left right).mp h)

/-- A genuine key collision cannot take the source's strict-score update branch. -/
theorem collision_not_larger (cap : Nat) {existing incoming : Expr}
    (h : key existing = key incoming) : ¬ exprSize cap existing < exprSize cap incoming := by
  rw [exprSize_key_eq cap h]
  exact Nat.lt_irrefl _

theorem collision_keeps_existing (cap : Nat) (existing incoming : Expr)
    (h : key existing = key incoming) :
    (if exprSize cap existing < exprSize cap incoming then
      (incoming, exprSize cap incoming) else (existing, exprSize cap existing)) =
      (existing, exprSize cap existing) := by
  split
  next larger => exact False.elim (collision_not_larger cap h larger)
  next notLarger => rfl

/-- The conditional formatter contract is the same one used by source lookup. -/
theorem exprSize_renderedKey_eq {κ : Type*} (render : Expr → κ)
    (faithful : FaithfulOnKeys render) (cap : Nat) {left right : Expr}
    (h : render (key left) = render (key right)) : exprSize cap left = exprSize cap right :=
  exprSize_key_eq cap ((renderedKey_eq_iff render faithful left right).mp h)

/-! ## Exact mathematical score before the machine cap -/

def idealWeight (lo : Nat) (hi : Option Nat) : Nat := min 8 (max 2 (hi.getD lo + 1))

def idealSize : Expr → Nat
  | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => 1
  | .concat parts _ | .alt parts _ => 1 + (parts.map idealSize).sum
  | .repeat body lo hi _ => idealSize body * idealWeight lo hi + 1

theorem satAdd_clamped (cap a b : Nat) :
    satAdd cap (min cap a) (min cap b) = min cap (a + b) := by
  unfold satAdd
  omega

theorem satMul_clamped_left (cap a weight : Nat) :
    satMul cap (min cap a) weight = min cap (a * weight) := by
  by_cases ha : a ≤ cap
  · simp only [satMul, min_eq_right ha]
  · have hca : cap ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge ha)
    by_cases hw : weight = 0
    · simp [satMul, hw]
    · have hw1 : 1 ≤ weight := Nat.one_le_iff_ne_zero.mpr hw
      have hcw : cap ≤ cap * weight := calc
        cap = cap * 1 := by simp
        _ ≤ cap * weight := Nat.mul_le_mul_left cap hw1
      have haw : cap ≤ a * weight := calc
        cap ≤ a := hca
        _ = a * 1 := by simp
        _ ≤ a * weight := Nat.mul_le_mul_left a hw1
      simp only [satMul, min_eq_left hca, min_eq_left hcw, min_eq_left haw]

theorem foldl_satAdd_clamped (cap : Nat) (values : List Nat) (initial : Nat) :
    (values.map (fun value => min cap value)).foldl (satAdd cap) (min cap initial) =
      min cap (initial + values.sum) := by
  induction values generalizing initial with
  | nil => simp
  | cons value values ih =>
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [satAdd_clamped, ih]
      congr 1
      omega

/-- Once the machine cap admits weight eight, bound saturation cannot change the weight. -/
theorem repeatWeight_eq_ideal (cap lo : Nat) (hi : Option Nat) (hcap : 8 ≤ cap) :
    repeatWeight cap lo hi = idealWeight lo hi := by
  unfold repeatWeight idealWeight satAdd
  omega

/-- All intermediate clamps agree with one final clamp of the exact weighted score. -/
theorem exprSize_eq_min (cap : Nat) (r : Expr) (hcap : 8 ≤ cap) :
    exprSize cap r = min cap (idealSize r) := by
  have hone : 1 ≤ cap := by omega
  induction r using Expr.rec
      (motive_2 := fun rs =>
        rs.map (exprSize cap) = rs.map (fun r => min cap (idealSize r))) with
  | empty s | literal value s | charSet set s | anchorStart s | anchorEnd s =>
      simp only [exprSize, idealSize, min_eq_right hone]
  | concat rs s ih | alt rs s ih =>
      simp only [exprSize, idealSize]
      rw [ih]
      simpa only [List.map_map, Function.comp_def, min_eq_right hone] using
        foldl_satAdd_clamped cap (rs.map idealSize) 1
  | «repeat» body lo hi s ih =>
      simp only [exprSize, idealSize, ih, repeatWeight_eq_ideal cap lo hi hcap]
      rw [satMul_clamped_left]
      simpa only [min_eq_right hone] using satAdd_clamped cap (idealSize body * idealWeight lo hi) 1
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem exprSize_exact (cap : Nat) (r : Expr) (hcap : 8 ≤ cap)
    (hscore : idealSize r ≤ cap) : exprSize cap r = idealSize r := by
  rw [exprSize_eq_min cap r hcap, min_eq_right hscore]

theorem exprSize_saturated (cap : Nat) (r : Expr) (hcap : 8 ≤ cap)
    (hscore : cap ≤ idealSize r) : exprSize cap r = cap := by
  rw [exprSize_eq_min cap r hcap, min_eq_left hscore]

theorem exprSize_u32 (r : Expr) :
    exprSize (2 ^ 32 - 1) r = min (2 ^ 32 - 1) (idealSize r) :=
  exprSize_eq_min _ r (by decide)

theorem exprSize_u64 (r : Expr) :
    exprSize (2 ^ 64 - 1) r = min (2 ^ 64 - 1) (idealSize r) :=
  exprSize_eq_min _ r (by decide)

/-! ## Small executable score regressions -/

namespace Examples

def a : Scalar := ⟨0x61, by decide⟩

def leaf : Expr := .literal a zeroSpan

def nestedStar : Nat → Expr
  | 0 => leaf
  | depth + 1 => .repeat (nestedStar depth) 0 none zeroSpan

theorem leaf_score : exprSize 15 leaf = 1 := by simp [leaf, exprSize]

theorem empty_nary_score :
    exprSize 15 (.concat [] zeroSpan) = 1 ∧ exprSize 15 (.alt [] zeroSpan) = 1 := by
  simp [exprSize]

theorem nary_score :
    exprSize 15 (.concat [leaf, leaf, leaf] zeroSpan) = 4 ∧
    exprSize 15 (.alt [leaf, leaf, leaf] zeroSpan) = 4 := by
  simp [exprSize, leaf, satAdd]

theorem nested_score_before_cap : exprSize 31 (nestedStar 3) = 15 := by
  simp [exprSize, nestedStar, leaf, repeatWeight, satAdd, satMul]

theorem nested_score_saturates : exprSize 15 (nestedStar 4) = 15 := by
  simp [exprSize, nestedStar, leaf, repeatWeight, satAdd, satMul]

theorem nary_score_saturates :
    exprSize 15 (.concat [nestedStar 3, leaf] zeroSpan) = 15 ∧
    exprSize 15 (.alt [nestedStar 3, leaf] zeroSpan) = 15 := by
  simp [exprSize, nestedStar, leaf, repeatWeight, satAdd, satMul]

theorem counted_weight_caps_at_eight :
    exprSize 255 (.repeat leaf 0 (some 255) zeroSpan) = 9 := by
  simp [exprSize, leaf, repeatWeight, satAdd, satMul]

def oldSpans : Expr :=
  .concat [.repeat (.literal a ⟨2, 3⟩) 0 none ⟨1, 4⟩, .anchorStart ⟨5, 5⟩] ⟨0, 6⟩

def newSpans : Expr :=
  .concat [.repeat (.literal a ⟨20, 30⟩) 0 none ⟨10, 40⟩, .anchorStart ⟨50, 50⟩] ⟨0, 60⟩

theorem changed_root_and_descendant_spans_have_same_key : key oldSpans = key newSpans := by
  simp [key, zeroSpans, oldSpans, newSpans]

theorem changed_root_and_descendant_spans_have_same_score :
    exprSize 31 oldSpans = exprSize 31 newSpans :=
  exprSize_key_eq 31 changed_root_and_descendant_spans_have_same_key

theorem span_example_score : exprSize 31 oldSpans = 5 ∧ exprSize 31 newSpans = 5 := by
  simp [exprSize, oldSpans, newSpans, repeatWeight, satAdd, satMul]

end Examples

end RegexRel.RustSourceScore
