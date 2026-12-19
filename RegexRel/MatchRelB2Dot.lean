module

public import RegexRel.MatchRelB2Class

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (dotNode leafNode)

theorem dot_node_exact (policy : Policy) (span : Span) (scalar : Scalar) :
    [scalar] ∈ (dotNode policy span).denote ↔
      policy.alphabet.admits scalar = true ∧ (policy.dotMatchesNewline = true ∨ scalar.val ≠ 0x0A) := by
  unfold dotNode
  refine (class_singleton_mem _ span scalar).trans ?_
  rw [(RustCharsetAlphabet.dot_contract policy.alphabet policy.dotMatchesNewline).2.2 scalar]
  exact dot_correct _ _ _

theorem parsed_dot_newline (policy : Policy) (text : String) (cursor : Nat)
    (observed : RustParserRecursive.nextChar text cursor = some '.') :
    ∃ parsed, leafNode policy text cursor '.' = .ok parsed ∧
      parsed.next = cursor + 1 ∧ parsed.next ≤ text.length ∧
      ([RustDebugChar.ofChar '\n'] ∈ parsed.expr.denote ↔ policy.dotMatchesNewline = true) := by
  let span := RustParserStream.sourceSpan text cursor (cursor + 1)
  let node : RustParserRecursive.Parsed := ⟨dotNode policy span, cursor + 1⟩
  have ran : leafNode policy text cursor '.' = .ok node := rfl
  have fits := (RustParserRecursive.leaf_consumes policy text cursor '.' node observed ran).2
  have admitted : policy.alphabet.admits (RustDebugChar.ofChar '\n') = true := by
    cases policy.alphabet <;> decide +kernel
  refine ⟨node, ran, rfl, by simpa only [String.length_toList] using fits, ?_⟩
  change [RustDebugChar.ofChar '\n'] ∈ (dotNode policy span).denote ↔ _
  rw [dot_node_exact]
  have newline : (RustDebugChar.ofChar '\n').val = 0x0A := rfl
  simp [admitted, newline]

end RegexRel.MatchRelB2
