module

public import RegexRel.MatchRelC2AnchorErasure
public import RegexRel.MatchRelG3Execution

@[expose] public section

namespace RegexRel.MatchRelG3OrientedAnchorErasure

open RustAstAdapter (Expr)
open RustParserAnchors (eraseAnchors)
open RustOrientation.SourceReversal (reverseExpr reverseChildren)
open RustResidualAlgebra (Reg)

theorem residual_anchor_erasure (expr : Expr) :
    Reg.fromExpr (eraseAnchors expr) = Reg.fromExpr expr := by
  induction expr using Expr.rec
    (motive_2 := fun parts => (parts.map eraseAnchors).map Reg.fromExpr = parts.map Reg.fromExpr) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simp only [eraseAnchors, Reg.fromExpr]
  | concat parts span next =>
    simp only [eraseAnchors, Reg.fromExpr, next]
  | alt branches span next =>
    simp only [eraseAnchors, Reg.fromExpr, next]
  | «repeat» body lower upper span next =>
    simp only [eraseAnchors, Reg.fromExpr, next]
  | nil => rfl
  | cons first tail headNext restNext =>
    simp only [List.map_cons, headNext, restNext]

theorem frontier_anchor_erasure (expr : Expr) :
    RustAntimirovSearch.sourceForm (eraseAnchors expr) = RustAntimirovSearch.sourceForm expr := by
  apply Subtype.ext
  change RustLinearForm.canonical [Reg.fromExpr (eraseAnchors expr)] =
    RustLinearForm.canonical [Reg.fromExpr expr]
  rw [residual_anchor_erasure]

mutual
  theorem reverse_anchor_erasure : (expr : Expr) →
      reverseExpr (eraseAnchors expr) = eraseAnchors (reverseExpr expr)
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => by
      simp only [eraseAnchors, reverseExpr]
    | .concat parts span => by
      simpa only [reverseExpr, eraseAnchors, List.map_reverse] using
        congrArg (fun children : List Expr => Expr.concat children.reverse span)
          (reverse_children_anchor_erasure parts)
    | .alt branches span => by
      simpa only [reverseExpr, eraseAnchors] using
        congrArg (fun children => Expr.alt children span)
          (reverse_children_anchor_erasure branches)
    | .repeat body lower upper span => by
      simpa only [reverseExpr, eraseAnchors] using
        congrArg (fun child => Expr.repeat child lower upper span) (reverse_anchor_erasure body)
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  theorem reverse_children_anchor_erasure : (parts : List Expr) →
      reverseChildren (parts.map eraseAnchors) = (reverseChildren parts).map eraseAnchors
    | [] => rfl
    | head :: tail => by
      simp only [List.map_cons, reverseChildren, reverse_anchor_erasure head,
        reverse_children_anchor_erasure tail]
  termination_by parts => sizeOf parts
  decreasing_by
    all_goals simp_wf
    omega
end

theorem orient_anchor_erasure (mode : MatchOrient.Mode) (expr : Expr) :
    MatchOrient.orient mode (eraseAnchors expr) = eraseAnchors (MatchOrient.orient mode expr) := by
  cases mode with
  | forward | auto => rfl
  | reversed => exact reverse_anchor_erasure expr

/-- The linked residual workers see identical initial keys with either AST
operand, even after structural source reversal. -/
theorem oriented_initial_anchor_erasure (mode : MatchOrient.Mode) (expr : Expr) :
    Reg.fromExpr (MatchOrient.orient mode (eraseAnchors expr)) =
      Reg.fromExpr (MatchOrient.orient mode expr) ∧
    RustAntimirovSearch.sourceForm (MatchOrient.orient mode (eraseAnchors expr)) =
      RustAntimirovSearch.sourceForm (MatchOrient.orient mode expr) := by
  rw [orient_anchor_erasure]
  exact ⟨residual_anchor_erasure _, frontier_anchor_erasure _⟩

theorem original_graph_operand (resources : RustNfaArena.Resources) (tree : RustParserRecursive.Parsed) :
    MatchRelG3Execution.compile resources tree =
      MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom resources tree.expr :=
  MatchRelC2AnchorErasure.captured_anchor_erasure resources tree.expr

end RegexRel.MatchRelG3OrientedAnchorErasure
