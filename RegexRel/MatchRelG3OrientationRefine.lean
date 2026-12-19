module

public import RegexRel.MatchRelG3OrientationCaptured
public import RegexRel.MatchRelC1MirReverseRefinement
public import RegexRel.MatchOrient
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelG3Orientation

open RustAstAdapter (Expr CheckedSet)
open MatchOrient (Mode orient send receive nextSelection)
open MatchReport (RawResult)
open RustNfaArena (Nfa NfaWF Resources)
open RustOrientation.SourceReversal (reverseExpr reverseChildren)

mutual
  theorem captured_expression (expr : Expr) : captured.expression.reverse expr = reverseExpr expr := by
    cases expr with
    | empty | literal | charSet | anchorStart | anchorEnd => rfl
    | concat expressions span =>
      simp only [ExprPlan.reverse, reverseExpr, captured, ite_true]
      exact congrArg (fun (children : List Expr) => Expr.concat children.reverse span) (captured_children expressions)
    | alt expressions span =>
      simp only [ExprPlan.reverse, reverseExpr, captured, Bool.false_eq_true, ite_false]
      exact congrArg (fun children => Expr.alt children span) (captured_children expressions)
    | «repeat» child lo hi span =>
      simp only [ExprPlan.reverse, reverseExpr]
      exact congrArg (fun reversed => Expr.repeat reversed lo hi span) (captured_expression child)

  theorem captured_children (exprs : List Expr) : captured.expression.children exprs = reverseChildren exprs := by
    cases exprs with
    | nil => rfl
    | cons expr rest =>
      simp only [ExprPlan.children, reverseChildren]
      rw [captured_expression expr, captured_children rest]
end

theorem captured_reset (mode : Mode) (prior : Option Selection) :
    captured.clear true mode prior = some (nextSelection mode true prior) := by
  cases mode <;> rfl

theorem captured_reset_failure (prior : Option Selection) :
    captured.clear false .auto prior = none := rfl

theorem captured_subject (subject : String) :
    captured.reverseText subject = send .reversed subject := rfl

theorem captured_witness (borrow : String → Option String) (borrowExact : ∀ input, borrow input = some input)
    (raw : RawResult) :
    captured.restore borrow raw = some (receive .reversed raw) := by
  rcases raw with ⟨code, witness, relation, visited, generated, analysis, extraction⟩
  cases witness
  · rfl
  · simp only [Image.restore, borrowExact, Option.bind_eq_bind, Option.bind_some]
    rfl

/-- The original dynamic backend and configuration are preserved by all three
branches. The transformed graph is only requested in the reversed branch. -/
theorem captured_wrapper
    (calls : Calls Config Backend Nfa)
    (invocation : Invocation Config Backend Selection Nfa)
    (borrowSelection : calls.canBorrowSelection = true)
    (borrowExact : ∀ text, calls.borrowString text = some text)
    (reverseExact : calls.reverseGraph invocation.graph =
      some (MatchArena.routedGraph invocation.graph .reversed)) :
    captured.run calls invocation = (do
      let raw ← calls.dispatch invocation.backend (orient invocation.mode invocation.expr)
        (MatchArena.routedGraph invocation.graph invocation.mode) (send invocation.mode invocation.subject)
        invocation.config
      return (nextSelection invocation.mode true invocation.prior, receive invocation.mode raw,
        if invocation.mode = .reversed then [.subject, .graph, .expression] else [])) := by
  obtain ⟨mode, backend, prior, expr, graph, subject, config⟩ := invocation
  cases mode
  · simp only [Image.run, borrowSelection, captured_reset, Option.bind_eq_bind, Option.bind_some]
    rfl
  · simp only [Image.run, borrowSelection, captured_reset, Option.bind_eq_bind, Option.bind_some,
      borrowExact, reverseExact, captured_subject, captured_expression, captured_witness calls.borrowString borrowExact]
    rfl
  · simp only [Image.run, borrowSelection, captured_reset, Option.bind_eq_bind, Option.bind_some]
    rfl

def forwardCalls (cloneLabel : CheckedSet → CheckedSet)
    (dispatch : Backend → Expr → Nfa → String → Config → Option RawResult) : Calls Config Backend Nfa where
  canBorrowSelection := true
  reverseGraph := MatchRelC1MirReverseCaptured.reversed.run cloneLabel
  borrowString := some
  dispatch := dispatch

/-- Compose the orientation wrapper with the captured graph transpose while
leaving dispatch to a forward-only backend. Its result is restored and the
wrapper's original selection controls the state update and cleanup. -/
theorem captured_forward_dispatch {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph)
    (cloneLabel : CheckedSet → CheckedSet) (cloneExact : ∀ label, cloneLabel label = label)
    (dispatch : Backend → Expr → Nfa → String → Config → Option RawResult)
    (mode : Mode) (backend : Backend) (prior : Option Selection) (expr : Expr)
    (subject : String) (config : Config) :
    captured.run (forwardCalls cloneLabel dispatch) ⟨mode, backend, prior, expr, graph, subject, config⟩ =
    (dispatch backend (orient mode expr) (MatchArena.routedGraph graph mode) (send mode subject) config).map
      (fun raw => (nextSelection mode true prior, receive mode raw,
        if mode = .reversed then [.subject, .graph, .expression] else [])) := by
  rw [captured_wrapper _ _ rfl (fun _ => rfl)
    (MatchRelC1MirReverse.captured_reverse_mirror wf cloneLabel cloneExact)]
  dsimp only [forwardCalls]
  cases dispatch backend (orient mode expr) (MatchArena.routedGraph graph mode) (send mode subject) config <;> rfl

def arenaCalls (resources : Resources) (cloneLabel : CheckedSet → CheckedSet) (elapsed : Nat) :
    Calls MatchOrient.Limits RustPublicMembership.Implementation Nfa :=
  forwardCalls cloneLabel fun implementation expr graph subject limits =>
    MatchArena.invoke resources graph expr implementation .forward limits subject elapsed

private theorem invoke_from_oriented_operands (resources : Resources) (graph : Nfa) (expr : Expr)
    (implementation : RustPublicMembership.Implementation) (mode : Mode) (limits : MatchOrient.Limits)
    (subject : String) (elapsed : Nat) :
    (MatchArena.invoke resources (MatchArena.routedGraph graph mode) (orient mode expr)
      implementation .forward limits (send mode subject) elapsed).map (receive mode) =
      MatchArena.invoke resources graph expr implementation mode limits subject elapsed := by
  cases implementation
  · simp only [MatchArena.invoke, MatchArena.nfaScan, Option.map_map]
    rfl
  · rfl
  · rfl

/-- Compose the wrapper with the captured graph transpose and the established
worker dispatch projection. Dynamic calls remain instantiated by the model
workers; this theorem concerns their arguments and returned witness. -/
theorem captured_wrapper_arena {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph)
    (cloneLabel : CheckedSet → CheckedSet) (cloneExact : ∀ label, cloneLabel label = label)
    (mode : Mode) (implementation : RustPublicMembership.Implementation) (prior : Option Selection)
    (expr : Expr) (subject : String) (limits : MatchOrient.Limits) (elapsed : Nat) :
    captured.run (arenaCalls resources cloneLabel elapsed)
      ⟨mode, implementation, prior, expr, graph, subject, limits⟩ =
    (MatchArena.invoke resources graph expr implementation mode limits subject elapsed).map
      (fun raw => (nextSelection mode true prior, raw,
        if mode = .reversed then [.subject, .graph, .expression] else [])) := by
  rw [arenaCalls, captured_forward_dispatch wf cloneLabel cloneExact]
  rw [← invoke_from_oriented_operands resources graph expr implementation mode limits subject elapsed,
    Option.map_map]
  rfl

end RegexRel.MatchRelG3Orientation
