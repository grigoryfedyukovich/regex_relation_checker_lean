module

public import RegexRel.RustParserRecursive

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy ClassItem)
open RustAstAdapter (CheckedSet Expr Span)
open RustParserRecursive (Parsed classNode)
open RustParserClass (Trace startsNegated parseClass spelledSet)

theorem class_singleton_mem (label : CheckedSet) (span : Span) (scalar : Scalar) :
    [scalar] ∈ (Expr.charSet label span).denote ↔ RustIntervals.test label.val scalar = true := by
  have exactTest := RustAstAdapter.Atom.test_eq_spec (.charSet label) scalar
  change RustIntervals.test label.val scalar = label.val.any (fun i => i.contains scalar) at exactTest
  rw [exactTest]
  simp only [Expr.denote]
  change (∃ c, label.val.any (fun i => i.contains c) = true ∧ [scalar] = [c]) ↔ _
  constructor
  · rintro ⟨c, member, equal⟩
    obtain rfl := List.singleton_inj.mp equal
    exact member
  · intro member
    exact ⟨scalar, member, rfl⟩

theorem class_node_exact (policy : Policy) (pattern : String) (start : Nat) (result : Parsed)
    (parsed : classNode policy pattern start = .ok result) :
    let negated := startsNegated pattern start
    let body := start + (if negated then 2 else 1)
    ∃ entries : List (ClassItem × CharClass), ∃ label : CheckedSet,
      Trace policy pattern false body entries result.next ∧
      body < result.next ∧ result.next ≤ pattern.length ∧
      result.expr = .charSet label (RustParserStream.sourceSpan pattern start result.next) ∧
      ∀ scalar, [scalar] ∈ result.expr.denote ↔
        (if negated then (spelledSet entries).complement else spelledSet entries).test policy.alphabet scalar = true := by
  unfold classNode at parsed
  split at parsed
  · contradiction
  next ranges next read =>
    obtain rfl := (Except.ok.inj parsed).symm
    obtain ⟨entries, trace, progress, within, _, meaning⟩ :=
      RustParserClass.parsed_class_uses_the_initial_caret policy pattern start ranges next read
    refine ⟨entries, _, trace, progress, by simpa only [String.length_toList] using within, rfl, ?_⟩
    intro scalar
    exact (class_singleton_mem _ _ scalar).trans (by rw [meaning scalar])

end RegexRel.MatchRelB2
