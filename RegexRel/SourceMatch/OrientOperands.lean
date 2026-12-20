module

public import RegexRel.SourceMatch.OrientBuiltin

/-!
# Reversal of owned operands

Expressions are collected as typed children. The byte-string bound is
separate because a Unicode scalar append can add up to four bytes. Its
extra guard only concerns geometric reallocation, not language correctness.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RustAstAdapter (Expr)
open RustOrientation.SourceReversal (reverseExpr reverseChildren)
open MatchRelC2TreePatternSlots (treeSize forestSize)
open MatchRelG3Orientation (captured captured_expression)
open MatchRelC1NfaResource (FitsLayout FitsWord requestCeiling layout_capacity_word
  layout_word word_product)
open MatchOrient (Mode send)

theorem forest_append (xs ys : List Expr) :
    (forestSize (xs ++ ys)).nodes = (forestSize xs).nodes + (forestSize ys).nodes := by
  induction xs with
  | nil => simp [forestSize]
  | cons x xs ih => simp only [List.cons_append,forestSize,ih,Nat.add_assoc]

theorem forest_reverse (xs : List Expr) :
    (forestSize xs.reverse).nodes = (forestSize xs).nodes := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,forest_append,ih]
    simp [forestSize,Nat.add_comm]

theorem reversal_nodes (e : Expr) :
    (treeSize (reverseExpr e)).nodes = (treeSize e).nodes := by
  induction e using Expr.rec
    (motive_2 := fun xs => (forestSize (reverseChildren xs)).nodes = (forestSize xs).nodes) with
  | empty | literal | charSet | anchorStart | anchorEnd => simp [treeSize,reverseExpr]
  | concat _ _ ih => simp only [treeSize,reverseExpr,forest_reverse,ih]
  | alt _ _ ih => simp only [treeSize,reverseExpr,ih]
  | «repeat» _ _ _ _ ih => simp only [treeSize,reverseExpr,ih]
  | nil => rfl
  | cons _ _ head tail => simp only [reverseChildren,forestSize,head,tail]

theorem expression_layout {tree : RustParserRecursive.Parsed} {pattern : String}
    {policy : RegexSourceLanguage.Policy} (ready : Parse.Ready pattern)
    (parsed : ParserSites.parse policy pattern = .ok tree) :
    let reversed := captured.expression.reverse tree.expr
    (treeSize reversed).nodes ≤ pattern.toList.length + 2 ∧
    ∀ n, n ≤ (treeSize reversed).nodes →
      FitsLayout 48 (requestCeiling 4 n) ∧ FitsLayout 48 n ∧ FitsWord n := by
  dsimp only
  rw [captured_expression, reversal_nodes]
  have count := (MatchRelC2InputPatternSlots.parsed_tree_measures parsed).1
  exact ⟨count, fun _ h => ready.vector (h.trans count)⟩

/-- If the requested final byte length stays below the address span,
appending a scalar to the reversed buffer is exact in unsigned arithmetic.
For a reallocation a stronger sufficient bound also covers doubling. -/
theorem text_append {s : String} (bytes : s.utf8ByteSize < 2^63) (m : Mode)
    {used extra : Nat} (part : used + extra ≤ (send m s).utf8ByteSize) :
    (BitVec.ofNat 64 used + BitVec.ofNat 64 extra).toNat = used + extra ∧
    FitsLayout 1 (used + extra) ∧
    (s.utf8ByteSize ≤ 2^62 →
      ∀ old proposed, old < used + extra →
        proposed ≤ max 8 (max (used + extra) (2 * old)) →
        FitsLayout 1 proposed ∧ (BitVec.ofNat 64 old * 2).toNat = old * 2) := by
  rw [send_bytes] at part
  refine ⟨?_,?_,?_⟩
  · rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · unfold FitsLayout
    omega
  · intro short old proposed full growth
    refine ⟨?_,?_⟩
    · unfold FitsLayout
      omega
    · exact word_product (stride := old) (capacity := 2) (by unfold FitsWord; omega)

end RegexRel.SourceMatch.Orient
