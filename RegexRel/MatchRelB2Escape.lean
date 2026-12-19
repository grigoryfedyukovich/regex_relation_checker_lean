module

public import RegexRel.RustParserRecursive

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy)
open RustParserStream (sourceSpan)
open RustParserLeaves (ReadLeaf parseEscape)
open RustParserRecursive (escapeNode)

theorem escape_leaf_cursor (policy : Policy) (pattern : String) (slash : Nat) (leaf : ReadLeaf)
    (parsed : parseEscape policy false pattern (slash + 1) = .ok leaf) :
    leaf.next = slash + 2 ∧ leaf.span = sourceSpan pattern slash (slash + 2) := by
  unfold parseEscape at parsed
  split at parsed
  · contradiction
  next entry =>
    split at parsed
    · contradiction
    · unfold RustParserLeaves.literal at parsed
      split at parsed
      · cases parsed
        simp
      · contradiction
    · cases parsed
      simp

/-- The emitted AST uses the decoded scalar for a literal escape and exactly
    the selected-alphabet shorthand membership for a class escape. -/
theorem escape_node_denote (policy : Policy) (pattern : String) (slash : Nat) (leaf : ReadLeaf)
    (parsed : parseEscape policy false pattern (slash + 1) = .ok leaf) :
    ∃ result, escapeNode policy pattern slash = .ok result ∧
      result.next = slash + 2 ∧ result.expr.span = sourceSpan pattern slash (slash + 2) ∧
      result.expr.denote = leaf.language policy := by
  have cursor := escape_leaf_cursor policy pattern slash leaf parsed
  unfold escapeNode
  split
  next error definitely => cases definitely.symm.trans parsed
  next value span next lexical =>
    obtain rfl := Except.ok.inj (parsed.symm.trans lexical)
    refine ⟨_, rfl, cursor.1, cursor.2, ?_⟩
    simp [RustAstAdapter.Expr.denote, ReadLeaf.language]
    rfl
  next set span next lexical =>
    obtain rfl := Except.ok.inj (parsed.symm.trans lexical)
    refine ⟨_, rfl, cursor.1, cursor.2, ?_⟩
    have encodable :=
      RustParserLeaves.parsed_escape_set_fits policy false pattern (slash + 1) set span next parsed
    obtain ⟨_, normal, meaning⟩ := RustCharsetAlphabet.encode_class_correct policy.alphabet set encodable
    let label : RustAstAdapter.CheckedSet :=
      ⟨RustCharsetAlphabet.encodeClass policy.alphabet set, normal.wellFormed, normal.separated⟩
    have agrees (scalar : Scalar) :
        label.val.any (fun interval => interval.contains scalar) = set.test policy.alphabet scalar :=
      (RustAstAdapter.Atom.test_eq_spec (.charSet label) scalar).symm.trans (meaning scalar)
    change (RustAstAdapter.Expr.charSet label span).denote =
      ReadLeaf.language policy ⟨.charSet set, span, next⟩
    simp only [RustAstAdapter.Expr.denote, ReadLeaf.language, agrees]
    rfl

end RegexRel.MatchRelB2
