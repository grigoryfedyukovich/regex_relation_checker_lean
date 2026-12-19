module

public import RegexRel.ParserSites

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
open RustParserAnchors (checkedWhole)
open RustParserRecursive (Parsed alternating alternatives concatenating concatNode altNode wholeRun)

theorem alternative_shape (policy : Policy) (pattern : String) (fuel cursor : Nat) (parsed : Parsed)
    (accepted : alternating policy pattern (fuel + 1) cursor = .ok parsed) :
    ∃ first later, concatenating policy pattern fuel cursor = .ok first ∧
      alternatives policy pattern fuel first.next = .ok later ∧ parsed.next = later.next ∧
      parsed.expr = altNode pattern cursor later.next
        (concatNode pattern cursor first.next first.expressions) later.expressions := by
  rw [alternating] at accepted
  cases first : concatenating policy pattern fuel cursor with
  | error error => simp [first, bind, Except.bind] at accepted
  | ok initial =>
    simp only [first, bind, Except.bind] at accepted
    cases more : alternatives policy pattern fuel initial.next with
    | error error => simp [more] at accepted
    | ok rest =>
      simp only [more, pure, Except.pure] at accepted
      obtain rfl := (Except.ok.inj accepted).symm
      exact ⟨initial, rest, rfl, more, rfl, rfl⟩

/-- The complete parser retains the AST where alternation joins already parsed
    concatenations. The checked anchor pass leaves that AST in place. -/
theorem configured_precedence (policy : Policy) (pattern : String) (parsed : Parsed)
    (accepted : ParserSites.parse policy pattern = .ok parsed) :
    let fuel := 6 * (pattern.length + 1) - 1
    ∃ first later, concatenating policy pattern fuel 0 = .ok first ∧
      alternatives policy pattern fuel first.next = .ok later ∧
      parsed.next = later.next ∧ parsed.next = pattern.length ∧
      parsed.expr = altNode pattern 0 later.next
        (concatNode pattern 0 first.next first.expressions) later.expressions ∧
      parsed.expr.denote = PublicAst.concatLanguages (first.expressions.map Expr.denote) +
        PublicAst.unionLanguages (later.expressions.map Expr.denote) := by
  have checked := (ParserSites.parse_ok ..).mp accepted
  have full := (RustParserAnchors.checked_whole_contract policy pattern parsed checked).1
  unfold checkedWhole at checked
  cases raw : wholeRun policy pattern with
  | error error => simp [raw, bind, Except.bind] at checked
  | ok node =>
    simp only [raw, bind, Except.bind] at checked
    split at checked
    · simp only [pure, Except.pure, Except.ok.injEq] at checked
      subst node
      unfold wholeRun at raw
      have fuelEq : 6 * (pattern.toList.length + 1) = (6 * (pattern.length + 1) - 1) + 1 := by
        rw [String.length_toList]
        omega
      rw [fuelEq] at raw
      cases read : alternating policy pattern ((6 * (pattern.length + 1) - 1) + 1) 0 with
      | error error => simp [read, bind, Except.bind] at raw
      | ok root =>
        simp only [read, bind, Except.bind] at raw
        split at raw
        · simp only [pure, Except.pure, Except.ok.injEq] at raw
          subst root
          obtain ⟨first, later, a, b, stop, shape⟩ := alternative_shape policy pattern _ 0 parsed read
          refine ⟨first, later, a, b, stop, String.length_toList ▸ full, shape, ?_⟩
          rw [shape, RustParserRecursive.alt_node_denotes]
          simp only [List.map_cons, PublicAst.unionLanguages, RustParserRecursive.concat_node_denotes]
        · contradiction
    · contradiction

end RegexRel.MatchRelB2
