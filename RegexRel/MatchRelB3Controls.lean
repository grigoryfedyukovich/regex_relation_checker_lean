module

public import RegexRel.MatchRelB3Plan

@[expose] public section
namespace RegexRel.MatchRelB3

open MatchArena (Ready)
open RustAstAdapter (Expr)
open RustNfaArena (Resources Nfa edgeCount)
open RustNfaCompile (SourceAdmissible stateCost edgeCost fromExpr)
open RustParserAnchors (eraseAnchors)

theorem exact_reserve_boundary (wordMax : Nat) (expr : Expr) (admitted : SourceAdmissible wordMax expr)
    (wordFits : stateCost wordMax expr ≤ wordMax) :
    let states := stateCost wordMax expr
    let edges := edgeCost wordMax expr
    (∃! g, Ready ⟨states, edges, wordMax⟩ expr g) ∧
      (0 < states → fromExpr ⟨states - 1, edges, wordMax⟩ (eraseAnchors expr) = none) ∧
      (0 < edges → fromExpr ⟨states, edges - 1, wordMax⟩ (eraseAnchors expr) = none) := by
  dsimp only
  refine ⟨?_, fun positive => ?_, fun positive => ?_⟩
  · let rs : Resources := ⟨stateCost wordMax expr, edgeCost wordMax expr, wordMax⟩
    obtain ⟨g, built⟩ := (MatchArena.erased_compiles rs expr).mpr
      ⟨admitted, Nat.le_refl _, wordFits, Nat.le_refl _⟩
    have wf := (MatchArena.built built).1
    exact ⟨g, ⟨built, wf, MatchArena.mirror_wf wf, (MatchArena.reversed_ok wf).1,
      MatchArena.exact_pair built⟩, fun other ready => Option.some.inj (ready.1.symm.trans built)⟩
  · have refusal := (plan_shortage ⟨stateCost wordMax expr - 1, edgeCost wordMax expr, wordMax⟩
      expr admitted).mpr
    exact refusal (.inl (by simp only; omega))
  · have refusal := (plan_shortage ⟨stateCost wordMax expr, edgeCost wordMax expr - 1, wordMax⟩
      expr admitted).mpr
    exact refusal (.inr (.inr (by simp only; omega)))

namespace Controls

def observedDimensions (stateSlots edgeSlots : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match ParserSites.parse ⟨.ascii, false, 2, 255⟩ "^a{2}$" with
  | .error _ => none
  | .ok tree =>
    (fromExpr ⟨stateSlots, edgeSlots, 255⟩ (eraseAnchors tree.expr)).map fun graph =>
      let reverse := MatchArena.mirror graph
      (graph.states.length, edgeCount graph.states, reverse.states.length, edgeCount reverse.states)

set_option maxRecDepth 4096 in
theorem t05_graph_reserves :
    observedDimensions 10 9 = some (10, 9, 10, 9) ∧
      observedDimensions 9 9 = none ∧ observedDimensions 10 8 = none := by
  cbv

end Controls

end RegexRel.MatchRelB3
