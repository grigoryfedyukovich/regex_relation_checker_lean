module

public import RegexRel.RustParserRecursive

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
open RustParserRecursive (Sequence concatenating alternatives concatNode nextChar stopsConcat)
open RustParserStream (sourceSpan)

theorem empty_concatenation (policy : Policy) (pattern : String) (fuel cursor : Nat)
    (stopped : stopsConcat pattern cursor = true) :
    concatenating policy pattern (fuel + 1) cursor = .ok ⟨[], cursor⟩ ∧
      (concatNode pattern cursor cursor []).denote = 1 := by
  exact ⟨by simp [concatenating, stopped], by simp [concatNode, Expr.denote]⟩

/-- An immediate branch boundary after a bar contributes one empty branch
    without dropping the bar or consuming the following boundary. -/
theorem empty_alternative (policy : Policy) (pattern : String) (fuel bar : Nat) (tail : Sequence)
    (delimiter : nextChar pattern bar = some '|')
    (stopped : stopsConcat pattern (bar + 1) = true)
    (later : alternatives policy pattern (fuel + 1) (bar + 1) = .ok tail) :
    let empty := Expr.empty (sourceSpan pattern (bar + 1) (bar + 1))
    alternatives policy pattern (fuel + 2) bar =
      .ok ⟨empty :: tail.expressions, tail.next⟩ ∧
      PublicAst.unionLanguages ((empty :: tail.expressions).map Expr.denote) =
        1 + PublicAst.unionLanguages (tail.expressions.map Expr.denote) := by
  refine ⟨?_, ?_⟩
  · have branch := (empty_concatenation policy pattern fuel (bar + 1) stopped).1
    simp [alternatives, delimiter, branch, later, concatNode, bind, Except.bind, pure, Except.pure]
  · simp only [List.map_cons, PublicAst.unionLanguages, Expr.denote]

end RegexRel.MatchRelB2
