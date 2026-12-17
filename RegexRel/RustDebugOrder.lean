module

public import RegexRel.RustUtf8Order
public import RegexRel.RustDebugText

@[expose] public section

/-!
# UTF-8 key ordering and source candidate selection

The source comparator orders saturated scores in descending order and breaks
ties by ascending unsigned UTF-8 key bytes. The key renderer carries an
explicit character-escape policy. Rust formatter execution, its Unicode tables
and the concrete sorting implementation remain separate obligations.
-/

namespace RegexRel.RustDebugOrder

open RustAstAdapter (Expr)
open RustSourceKey (key FaithfulOnKeys)
open RustSourceScore (exprSize)

def byteKey (policy : Scalar → Bool) (r : Expr) : List Nat :=
  RustUtf8Order.bytes (RustDebugText.render policy r)

@[simp] theorem byteKey_key (policy : Scalar → Bool) (r : Expr) :
    byteKey policy (key r) = byteKey policy r := by
  simp [byteKey]

theorem byteKey_eq_iff_key_eq (policy : Scalar → Bool) (left right : Expr) :
    byteKey policy left = byteKey policy right ↔ key left = key right := by
  rw [byteKey, byteKey, RustUtf8Order.bytes_eq_iff,
    RustDebugText.render_eq_iff_key_eq]

theorem byteKey_eq_imp (leftPolicy rightPolicy : Scalar → Bool)
    {left right : Expr} (h : byteKey leftPolicy left = byteKey rightPolicy right) :
    key left = key right :=
  RustDebugText.render_eq_imp leftPolicy rightPolicy
    ((RustUtf8Order.bytes_eq_iff _ _).mp h)

theorem byteKey_faithful (policy : Scalar → Bool) : FaithfulOnKeys (byteKey policy) := by
  intro left right h
  simpa only [RustSourceKey.key_idempotent] using
    (byteKey_eq_iff_key_eq policy (key left) (key right)).mp h

theorem byteKey_lt_iff (policy : Scalar → Bool) (left right : Expr) :
    byteKey policy left < byteKey policy right ↔
      RustDebugText.render policy left < RustDebugText.render policy right :=
  RustUtf8Order.bytes_lt_iff _ _

theorem byteKey_le_iff (policy : Scalar → Bool) (left right : Expr) :
    byteKey policy left ≤ byteKey policy right ↔
      RustDebugText.render policy left ≤ RustDebugText.render policy right :=
  RustUtf8Order.bytes_le_iff _ _

/-- The source `score.cmp(...).then_with(key.cmp(...))` ordering. -/
def candidateCompare (scoreCap : Nat) (policy : Scalar → Bool) (left right : Expr) :
    Ordering :=
  (compare (exprSize scoreCap right) (exprSize scoreCap left)).then
    (RustUtf8Order.compareUtf8 (RustDebugText.render policy left)
      (RustDebugText.render policy right))

theorem candidateCompare_eq_text (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) :
    candidateCompare scoreCap policy left right =
      (compare (exprSize scoreCap right) (exprSize scoreCap left)).then
        (compare (RustDebugText.render policy left) (RustDebugText.render policy right)) := by
  simp only [candidateCompare, RustUtf8Order.compareUtf8_eq_compare]

private theorem stringCompare_isLE (left right : String) :
    (compare left right).isLE ↔ left ≤ right := by
  simpa only [LinearOrder.compare_eq_compareOfLessAndEq] using
    (isLE_compareOfLessAndEq (α := String) le_antisymm not_le le_total
      (x := left) (y := right))

theorem candidateCompare_isLE (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) :
    (candidateCompare scoreCap policy left right).isLE =
      RustSourceSelection.rankLe scoreCap (RustDebugText.render policy) left right := by
  apply Bool.eq_iff_iff.mpr
  rw [candidateCompare_eq_text, Ordering.isLE_then_iff_or,
    Nat.compare_eq_lt, Nat.compare_eq_eq, stringCompare_isLE]
  simp only [RustSourceSelection.rankLe, decide_eq_true_eq,
    RustSourceSelection.Ranked, RustDebugText.render_key]
  constructor
  · rintro (h | ⟨h, hkey⟩)
    · exact ⟨Nat.le_of_lt h, fun heq => False.elim (by omega)⟩
    · exact ⟨Nat.le_of_eq h, fun _ => hkey⟩
  · rintro ⟨hscore, hkey⟩
    by_cases heq : exprSize scoreCap left = exprSize scoreCap right
    · exact Or.inr ⟨heq.symm, hkey heq⟩
    · exact Or.inl (by omega)

theorem candidateCompare_eq_iff_keys (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) :
    candidateCompare scoreCap policy left right = .eq ↔ key left = key right := by
  rw [candidateCompare_eq_text, Ordering.then_eq_eq, Nat.compare_eq_eq,
    Std.compare_eq_eq_iff_eq, RustDebugText.render_eq_iff_key_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(RustSourceScore.exprSize_key_eq scoreCap h).symm, h⟩

theorem ranked_bytes_iff (scoreCap : Nat) (policy : Scalar → Bool) (left right : Expr) :
    RustSourceSelection.Ranked scoreCap (byteKey policy) left right ↔
      RustSourceSelection.Ranked scoreCap (RustDebugText.render policy) left right := by
  simp only [RustSourceSelection.Ranked, byteKey_le_iff]

theorem rankLe_bytes_eq (scoreCap : Nat) (policy : Scalar → Bool) (left right : Expr) :
    RustSourceSelection.rankLe scoreCap (byteKey policy) left right =
      RustSourceSelection.rankLe scoreCap (RustDebugText.render policy) left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [RustSourceSelection.rankLe, decide_eq_true_eq, ranked_bytes_iff]

theorem rank_bytes_eq_text (scoreCap : Nat) (policy : Scalar → Bool) (entries : List Expr) :
    RustSourceSelection.rank scoreCap (byteKey policy) entries =
      RustSourceSelection.rank scoreCap (RustDebugText.render policy) entries := by
  have h : RustSourceSelection.rankLe scoreCap (byteKey policy) =
      RustSourceSelection.rankLe scoreCap (RustDebugText.render policy) := by
    funext left right
    exact rankLe_bytes_eq scoreCap policy left right
  simp only [RustSourceSelection.rank, h]

/-- Sorting by the three-way source comparator yields the same complete list. -/
def rank (scoreCap : Nat) (policy : Scalar → Bool) (entries : List Expr) : List Expr :=
  entries.mergeSort (fun left right => (candidateCompare scoreCap policy left right).isLE)

theorem rank_eq_text (scoreCap : Nat) (policy : Scalar → Bool) (entries : List Expr) :
    rank scoreCap policy entries =
      RustSourceSelection.rank scoreCap (RustDebugText.render policy) entries := by
  simp only [rank, candidateCompare_isLE, RustSourceSelection.rank]

theorem rank_eq_bytes (scoreCap : Nat) (policy : Scalar → Bool) (entries : List Expr) :
    rank scoreCap policy entries =
      RustSourceSelection.rank scoreCap (byteKey policy) entries := by
  rw [rank_eq_text, rank_bytes_eq_text]

theorem rank_permutation (scoreCap : Nat) (policy : Scalar → Bool) (xs ys : List Expr)
    (hkeys : (xs.map key).Nodup) (hp : xs.Perm ys) :
    rank scoreCap policy xs = rank scoreCap policy ys := by
  simp only [rank_eq_text]
  exact RustDebugText.text_rank_permutation policy scoreCap xs ys hkeys hp

/-- Source operation order: rank the shared map, exclude roots, then bound count. -/
def select (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) : List Expr :=
  ((rank scoreCap policy (RustSourceCandidates.sharedCandidates scoreCap left right)).filter
    (RustSourceCandidates.rootAllowed left right)).take
      (min requested CegarAgreement.markerCapacity)

theorem select_eq_text (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) :
    select scoreCap policy left right requested =
      RustSourceSelection.select scoreCap (RustDebugText.render policy) left right requested := by
  rw [RustDebugText.text_select_eq_source_order]
  simp only [select, rank_eq_text]

theorem select_eq_bytes (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) :
    select scoreCap policy left right requested =
      RustSourceSelection.select scoreCap (byteKey policy) left right requested := by
  rw [select_eq_text]
  simp only [RustSourceSelection.select, rank_bytes_eq_text]

theorem select_length_le_requested (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) :
    (select scoreCap policy left right requested).length ≤ requested := by
  rw [select_eq_text]
  exact RustSourceSelection.select_length_le_requested _ _ _ _ _

theorem select_length_le_capacity (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) :
    (select scoreCap policy left right requested).length ≤ CegarAgreement.markerCapacity := by
  rw [select_eq_text]
  exact RustSourceSelection.select_length_le_capacity _ _ _ _ _

theorem select_key_nodup (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) :
    ((select scoreCap policy left right requested).map key).Nodup := by
  rw [select_eq_text]
  exact RustSourceSelection.select_key_nodup _ _ _ _ _

theorem select_eligible (scoreCap : Nat) (policy : Scalar → Bool)
    (left right : Expr) (requested : Nat) {r : Expr}
    (h : r ∈ select scoreCap policy left right requested) :
    RustSourceCandidates.Eligible scoreCap left right r := by
  rw [select_eq_text] at h
  exact RustSourceSelection.select_eligible _ _ _ _ _ h

end RegexRel.RustDebugOrder
