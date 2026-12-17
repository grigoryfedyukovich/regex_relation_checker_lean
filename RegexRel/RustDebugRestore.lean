module

public import RegexRel.RustDebugKey
public import RegexRel.RustSourceSelection

@[expose] public section

/-! Checked recovery of canonical source keys from the raw structural Debug
token grammar. Recovery checks scalar validity and the existing interval
invariant, then restores all spans to zero. Character/decimal lexing, actual
Rust text formatting and byte ordering remain separate obligations. -/

namespace RegexRel.RustDebugRestore

open RustAstAdapter RustSourceKey RustDebugKey RustDebugTokens

def scalar? (value : Nat) : Option Scalar :=
  if h : IsScalar value then some ⟨value, h⟩ else none

@[simp] theorem scalar?_value (value : Scalar) : scalar? value.val = some value := by
  simp [scalar?, value.property]

theorem scalar?_none_iff (value : Nat) : scalar? value = none ↔ ¬ IsScalar value := by
  simp [scalar?]

/-- Preserve the adapter invariant; intervals may cross the surrogate gap. -/
def set? (intervals : List Interval) : Option CheckedSet := by
  letI : Decidable (RustIntervals.WellFormed intervals) :=
    inferInstanceAs (Decidable (∀ i ∈ intervals, i.lo ≤ i.hi))
  letI : Decidable (RustIntervals.Separated intervals) :=
    inferInstanceAs (Decidable (intervals.Pairwise (fun i j => i.hi < j.lo)))
  exact if h : RustIntervals.WellFormed intervals ∧ RustIntervals.Separated intervals
    then some ⟨intervals, h⟩ else none

@[simp] theorem set?_value (value : CheckedSet) : set? value.val = some value := by
  simp [set?, value.property]

theorem set?_none_iff (intervals : List Interval) :
    set? intervals = none ↔
      ¬ (RustIntervals.WellFormed intervals ∧ RustIntervals.Separated intervals) := by
  simp [set?]

mutual
  /-- Restore the typed source tree, without extra repeat-order or word-size restrictions. -/
  def restore : RawKey → Option Expr
    | .empty => some (.empty zeroSpan)
    | .literal value => (scalar? value).map (fun value => .literal value zeroSpan)
    | .charSet intervals => (set? intervals).map (fun set => .charSet set zeroSpan)
    | .concat parts => (restoreList parts).map (fun parts => .concat parts zeroSpan)
    | .alt branches => (restoreList branches).map (fun branches => .alt branches zeroSpan)
    | .repeat body lo hi => (restore body).map (fun body => .repeat body lo hi zeroSpan)
    | .anchorStart => some (.anchorStart zeroSpan)
    | .anchorEnd => some (.anchorEnd zeroSpan)

  def restoreList : List RawKey → Option (List Expr)
    | [] => some []
    | head :: tail => do
      let head ← restore head
      let tail ← restoreList tail
      pure (head :: tail)
end

/-- Recovery reconstructs exactly the all-span-cleared source key. -/
theorem restore_ofExpr (r : Expr) : restore (ofExpr r) = some (key r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => restoreList (rs.map ofExpr) = some (rs.map key)) with
  | empty s | anchorStart s | anchorEnd s => simp [ofExpr, restore, key, zeroSpans]
  | literal value s => simp [ofExpr, restore, key, zeroSpans]
  | charSet value s => simp [ofExpr, restore, key, zeroSpans]
  | concat rs s ih | alt rs s ih => simp [ofExpr, restore, ih, key, zeroSpans]
  | «repeat» body lo hi s ih => simp [ofExpr, restore, ih, key, zeroSpans]
  | nil => rfl
  | cons head tail ihHead ihTail => simp [List.map_cons, restoreList, ihHead, ihTail]

theorem ofExpr_eq_iff_key_eq (left right : Expr) :
    ofExpr left = ofExpr right ↔ key left = key right := by
  constructor
  · intro h
    have hr := congrArg restore h
    simpa only [restore_ofExpr, Option.some.injEq] using hr
  · intro h
    simpa only [ofExpr_key] using congrArg ofExpr h

/-- Reject malformed token sequences and raw values outside the source adapter's domains. -/
def decode (tokens : List Token) : Option Expr := (decodeRaw tokens).bind restore

@[simp] theorem decode_render (r : Expr) : decode (render r) = some (key r) := by
  simp [decode, render, decodeRaw_encode, restore_ofExpr]

theorem render_eq_iff_key_eq (left right : Expr) :
    render left = render right ↔ key left = key right := by
  change encode (ofExpr left) = encode (ofExpr right) ↔ _
  rw [encode_injective.eq_iff, ofExpr_eq_iff_key_eq]

/-- Closed faithfulness for the concrete structural token renderer. -/
theorem render_faithful : FaithfulOnKeys render := by
  intro left right h
  simpa only [key_idempotent] using
    (render_eq_iff_key_eq (key left) (key right)).mp h

theorem rendered_equal_erase {left right : Expr} (h : render left = render right) :
    left.erase = right.erase := key_eq_erase ((render_eq_iff_key_eq left right).mp h)

theorem rendered_equal_denote {left right : Expr} (h : render left = render right) :
    left.denote = right.denote := key_eq_denote ((render_eq_iff_key_eq left right).mp h)

theorem rendered_equal_score (scoreCap : Nat) {left right : Expr}
    (h : render left = render right) :
    RustSourceScore.exprSize scoreCap left = RustSourceScore.exprSize scoreCap right :=
  RustSourceScore.exprSize_key_eq scoreCap ((render_eq_iff_key_eq left right).mp h)

def sameRenderedKey (left right : Expr) : Bool := decide (render left = render right)

theorem sameRenderedKey_eq_sameKey (left right : Expr) :
    sameRenderedKey left right = sameKey left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameRenderedKey, decide_eq_true_eq, render_eq_iff_key_eq, sameKey_iff]

/-- Discharge renderer faithfulness for every chosen token-sequence linear
order. Identifying any such order with actual Rust strings remains separate. -/
theorem token_rank_permutation [LinearOrder (List Token)] (scoreCap : Nat)
    (xs ys : List Expr) (hkeys : (xs.map key).Nodup) (hp : xs.Perm ys) :
    RustSourceSelection.rank scoreCap render xs =
      RustSourceSelection.rank scoreCap render ys :=
  RustSourceSelection.rank_permutation scoreCap render render_faithful xs ys hkeys hp

theorem token_select_eq_source_order [LinearOrder (List Token)] (scoreCap : Nat)
    (left right : Expr) (requested : Nat) :
    RustSourceSelection.select scoreCap render left right requested =
      ((RustSourceSelection.rank scoreCap render
        (RustSourceCandidates.sharedCandidates scoreCap left right)).filter
          (RustSourceCandidates.rootAllowed left right)).take
            (min requested CegarAgreement.markerCapacity) :=
  RustSourceSelection.select_eq_source_order scoreCap render render_faithful left right requested

end RegexRel.RustDebugRestore
