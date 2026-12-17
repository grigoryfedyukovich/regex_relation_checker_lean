module

public import RegexRel.RustDebugFullOrder

@[expose] public section

/-!
# Equal kinds form intervals in full Debug order

The outer `Expr` formatter writes the entire kind before the current span.
The common prefix through the following comma is therefore shared by every
member of a kind class. Lexicographic intervals preserve that prefix; the
checked lexer and suffix-parametric kind parser recover its unique kind.
-/

namespace RegexRel.RustDebugKindContiguity

open RustAstAdapter (Expr)
open RustDebugAtoms (Atom)
open RustDebugText (renderChars gap)

theorem cons_le_iff (a b : Char) (xs ys : List Char) :
    (a :: xs) ≤ (b :: ys) ↔ a < b ∨ a = b ∧ xs ≤ ys := by
  rw [le_iff_lt_or_eq (a := a :: xs), List.cons_lt_cons_iff,
    List.cons.injEq, le_iff_lt_or_eq (a := xs)]
  tauto

/-- All character strings between two extensions of a prefix extend it too. -/
theorem prefix_of_between (pre left right middle : List Char)
    (hleft : pre ++ left ≤ middle) (hright : middle ≤ pre ++ right) :
    pre.IsPrefix middle := by
  induction pre generalizing middle with
  | nil => exact List.nil_prefix
  | cons c pre ih =>
      cases middle with
      | nil => exact False.elim ((not_lt_of_ge hleft) List.Lex.nil)
      | cons d middle =>
          simp only [List.cons_append, cons_le_iff] at hleft hright
          have hcd : c = d := by
            rcases hleft with h | ⟨h, _⟩
            · rcases hright with h' | ⟨h', _⟩
              · exact False.elim (lt_asymm h h')
              · exact h'.symm
            · exact h
          subst d
          have hl : pre ++ left ≤ middle := by simpa using hleft
          have hr : middle ≤ pre ++ right := by simpa using hright
          exact List.cons_prefix_cons.mpr ⟨rfl, ih middle hl hr⟩

theorem boundary_append (atom : Atom) (pre suffix : List Char)
    (hne : pre ≠ []) (h : RustDebugLexer.Boundary atom pre) :
    RustDebugLexer.Boundary atom (pre ++ suffix) := by
  cases pre with
  | nil => contradiction
  | cons c rest => cases atom <;> exact h

theorem gap_render_ne_nil (policy : Scalar → Bool) (left right : Atom)
    (rest : List Atom) : gap left right ++ renderChars policy (right :: rest) ≠ [] := by
  intro h
  have hr := (List.append_eq_nil_iff.mp h).2
  have hp := RustDebugText.length_renderChars_ge policy (right :: rest)
  rw [hr] at hp
  simp at hp

/-- Lex a complete atom fragment followed by a separating space and any suffix.
The suffix may fail to lex; either way the already read atoms are exact. -/
theorem lexFuel_renderChars_space (policy : Scalar → Bool) (atoms : List Atom)
    (fuel : Nat) (suffix : List Char) :
    RustDebugLexer.lexFuel (atoms.length + fuel)
      (renderChars policy atoms ++ ' ' :: suffix) =
      (RustDebugLexer.lexFuel fuel suffix).map (atoms ++ ·) := by
  induction atoms with
  | nil => simp [renderChars]
  | cons atom rest ih =>
      rw [List.length_cons, Nat.add_right_comm]
      cases rest with
      | nil =>
          simp only [renderChars, List.append_nil, List.length_nil, Nat.zero_add]
          rw [RustDebugLexer.lexFuel_encode_append _ _ _ _
            (RustDebugLexer.boundary_space atom suffix), RustDebugLexer.lexFuel_space]
          rfl
      | cons next tail =>
          rw [show renderChars policy (atom :: next :: tail) =
            RustDebugAtoms.encode policy atom ++
              (gap atom next ++ renderChars policy (next :: tail)) from rfl,
            List.append_assoc]
          rw [RustDebugLexer.lexFuel_encode_append _ _ _ _
            (boundary_append atom _ _ (gap_render_ne_nil policy atom next tail)
              (RustDebugText.boundary_gap_renderChars policy atom next tail))]
          rw [List.append_assoc, RustDebugText.lexFuel_gap, ih]
          simp only [Option.map_map, Function.comp_def, List.cons_append]

/-- Root wrapper, complete kind, and the comma that terminates the kind field. -/
def frameAtoms (r : Expr) : List Atom :=
  RustDebugFullAtoms.exprPrefixAtoms ++ RustDebugFullAtoms.atoms r ++ [.punct .comma]

def frameChars (r : Expr) : List Char :=
  renderChars RustUnicodeSearchClassifier.binaryPolicy (frameAtoms r) ++ [' ']

def spanSuffixAtoms (r : Expr) : List Atom :=
  [.word .span, .punct .colon] ++ RustDebugFullAtoms.spanAtoms r.span ++ [.punct .rBrace]

theorem frameChars_append (r : Expr) :
    RustDebugDerived.exprChars RustDebugDerived.sourcePrimitives r =
      frameChars r ++ renderChars RustUnicodeSearchClassifier.binaryPolicy (spanSuffixAtoms r) := by
  rw [RustDebugFullBridge.source_exprChars_eq_renderChars]
  have hclosed := RustDebugFullBridge.atoms_closed r
  have htail := RustDebugLayout.tailClear_append RustDebugFullAtoms.exprPrefixAtoms
    (RustDebugFullAtoms.atoms r) hclosed.1 hclosed.2.2
  have hsplit : RustDebugFullAtoms.exprAtoms r =
      (RustDebugFullAtoms.exprPrefixAtoms ++ RustDebugFullAtoms.atoms r) ++
        (.punct .comma :: spanSuffixAtoms r) := by
    simp only [RustDebugFullAtoms.exprAtoms, RustDebugFullAtoms.exprTailAtoms,
      spanSuffixAtoms, List.append_assoc, List.cons_append, List.nil_append]
  rw [hsplit, RustDebugLayout.render_comma_append _ _ _ htail (by
    simp [spanSuffixAtoms])]
  rw [frameChars, frameAtoms,
    RustDebugLayout.render_close_punct _ _ .comma htail rfl]
  simp only [RustDebugTokens.Punct.spelling, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

theorem frameChars_eq_of_sameKind {left right : Expr}
    (h : left.sameKind right = true) : frameChars left = frameChars right := by
  have hs : left.withSpan RustAstAdapter.zeroSpan = right.withSpan RustAstAdapter.zeroSpan := by
    simpa only [Expr.sameKind, decide_eq_true_eq] using h
  have ha := (RustDebugFullDecode.atoms_eq_iff_withSpan_eq left right).mpr hs
  simp only [frameChars, frameAtoms, ha]

/-- A rendered framed-kind prefix of a valid full expression recovers that kind.
This uses the lexical and structural decoders, not an assumed prefix-code law. -/
theorem sameKind_of_framePrefix {left right : Expr}
    (h : (frameChars left).IsPrefix
      (RustDebugDerived.exprChars RustDebugDerived.sourcePrimitives right)) :
    left.sameKind right = true := by
  obtain ⟨suffix, hsuffix⟩ := h
  have htext : renderChars RustUnicodeSearchClassifier.binaryPolicy
      (RustDebugFullAtoms.exprAtoms right) =
      renderChars RustUnicodeSearchClassifier.binaryPolicy (frameAtoms left) ++ ' ' :: suffix := by
    rw [← RustDebugFullBridge.source_exprChars_eq_renderChars]
    simpa only [frameChars, List.append_assoc, List.cons_append, List.nil_append] using hsuffix.symm
  have hlex := RustDebugText.lexFuel_renderChars RustUnicodeSearchClassifier.binaryPolicy
    (RustDebugFullAtoms.exprAtoms right)
    ((frameAtoms left).length + (RustDebugFullAtoms.exprAtoms right).length) (by omega)
  rw [htext, lexFuel_renderChars_space] at hlex
  obtain ⟨tail, _, heq⟩ := Option.map_eq_some_iff.mp hlex
  have htoks := congrArg (List.map RustDebugAtoms.toToken) heq
  simp only [frameAtoms, List.map_append, List.map_cons, List.map_nil,
    RustDebugFullDecode.exprPrefixAtoms_toTokens, RustDebugFullDecode.atoms_toTokens,
    RustDebugFullDecode.exprAtoms_toTokens, RustDebugAtoms.toToken,
    RustDebugFullDecode.encodeExpr, List.append_assoc] at htoks
  have hkinds := List.append_cancel_left htoks
  have hparse := congrArg
    (RustDebugFullDecode.parseKind
      ((RustDebugFullDecode.encode left).length + (RustDebugFullDecode.encode right).length))
    hkinds
  rw [RustDebugFullDecode.parseKind_encode left _ (by omega),
    RustDebugFullDecode.parseKind_encode right _ (by omega)] at hparse
  have heqKind := congrArg (fun value : Option (Expr × List RustDebugTokens.Token) =>
    value.map Prod.fst) hparse
  simp only [Option.map_some, Option.some.injEq] at heqKind
  simpa only [Expr.sameKind, decide_eq_true_eq] using heqKind

/-- Equal kinds are contiguous in the complete, span-preserving Debug order. -/
theorem sameKind_of_between {x y z : Expr}
    (hxy : RustDebugFullOrder.le x y = true)
    (hyz : RustDebugFullOrder.le y z = true)
    (hxz : x.sameKind z = true) : x.sameKind y = true := by
  have hxy' := (RustDebugFullOrder.le_iff x y).mp hxy
  have hyz' := (RustDebugFullOrder.le_iff y z).mp hyz
  change RustDebugFullOrder.exprString x ≤ RustDebugFullOrder.exprString y at hxy'
  change RustDebugFullOrder.exprString y ≤ RustDebugFullOrder.exprString z at hyz'
  rw [String.le_iff_toList_le] at hxy' hyz'
  simp only [RustDebugFullOrder.exprString, String.toList_ofList] at hxy' hyz'
  rw [frameChars_append x] at hxy'
  rw [frameChars_append z, ← frameChars_eq_of_sameKind hxz] at hyz'
  exact sameKind_of_framePrefix (prefix_of_between _ _ _ _ hxy' hyz')

end RegexRel.RustDebugKindContiguity
