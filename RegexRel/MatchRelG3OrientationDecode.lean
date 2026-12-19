module

public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelG3Orientation

open RustAstAdapter (Expr)
open MatchReport (RawResult)
open MatchOrient (Mode)

inductive Route where
  | original | reversed
  deriving DecidableEq, Repr

inductive Cleanup where
  | subject | graph | expression
  deriving DecidableEq, Repr

inductive Anchor where
  | start | finish
  deriving DecidableEq, Repr

def Anchor.expr (anchor : Anchor) (span : RustAstAdapter.Span) : Expr :=
  match anchor with
  | .start => .anchorStart span
  | .finish => .anchorEnd span

/-- The branch outputs and vector traversal order read from the expression
artifact. Typed iterator, clone and box operations project to immutable values. -/
structure ExprPlan where
  concatBackwards : Bool
  altBackwards : Bool
  startOutput : Anchor
  endOutput : Anchor

mutual
  def ExprPlan.reverse (plan : ExprPlan) : Expr → Expr
    | .empty span => .empty span
    | .literal ch span => .literal ch span
    | .charSet set span => .charSet set span
    | .concat parts span =>
      .concat (let mapped := plan.children parts; if plan.concatBackwards then mapped.reverse else mapped) span
    | .alt branches span =>
      .alt (let mapped := plan.children branches; if plan.altBackwards then mapped.reverse else mapped) span
    | .repeat child lo hi span => .repeat (plan.reverse child) lo hi span
    | .anchorStart span => plan.startOutput.expr span
    | .anchorEnd span => plan.endOutput.expr span

  def ExprPlan.children (plan : ExprPlan) : List Expr → List Expr
    | [] => []
    | expr :: rest => plan.reverse expr :: plan.children rest
end

/-- Typed data lowered from the wrapper and its checked local callees. The
route fields encode the three destinations of the MIR discriminant switch. -/
structure Image where
  resetMode : Mode
  resetWhenEqual : Bool
  onForward : Route
  onReversed : Route
  onAuto : Route
  reversedExpr : Route
  reversedGraph : Route
  reversedSubject : Route
  reverseScalars : Bool
  reverseWitness : Bool
  expression : ExprPlan

structure Invocation (Config Backend Selection Graph : Type) where
  mode : Mode
  backend : Backend
  prior : Option Selection
  expr : Expr
  graph : Graph
  subject : String
  config : Config

/-- An unavailable borrow or call is an outside-contract execution. String
borrowing projects to identity on the scalar string. -/
structure Calls (Config Backend Graph : Type) where
  canBorrowSelection : Bool
  reverseGraph : Graph → Option Graph
  borrowString : String → Option String
  dispatch : Backend → Expr → Graph → String → Config → Option RawResult

def Route.operand (route : Route) (original reversed : α) : α :=
  match route with
  | .original => original
  | .reversed => reversed

def Image.route (image : Image) : Mode → Route
  | .forward => image.onForward
  | .reversed => image.onReversed
  | .auto => image.onAuto

def Image.clear (image : Image) (canBorrow : Bool) (mode : Mode) (prior : Option α) : Option (Option α) :=
  let equal := decide (mode = image.resetMode)
  if equal == image.resetWhenEqual then
    if canBorrow then some none else none
  else some prior

def Image.reverseText (image : Image) (text : String) : String :=
  if image.reverseScalars then String.ofList text.toList.reverse else text

def Image.restore (image : Image) (borrow : String → Option String) (result : RawResult) :
    Option RawResult := do
  match result.witness with
  | none => return result
  | some string =>
    let witness ← borrow string
    return {result with witness := some (if image.reverseWitness then image.reverseText witness else witness)}

def Image.run (image : Image) (calls : Calls Config Backend Graph)
    (invocation : Invocation Config Backend Selection Graph) :
    Option (Option Selection × RawResult × List Cleanup) := do
  let selection ← image.clear calls.canBorrowSelection invocation.mode invocation.prior
  match image.route invocation.mode with
  | .original =>
    let result ← calls.dispatch invocation.backend invocation.expr invocation.graph
      invocation.subject invocation.config
    return (selection, result, [])
  | .reversed =>
    let expr := image.expression.reverse invocation.expr
    let graph ← calls.reverseGraph invocation.graph
    let subject ← calls.borrowString (image.reverseText invocation.subject)
    let result ← calls.dispatch invocation.backend
      (image.reversedExpr.operand invocation.expr expr)
      (image.reversedGraph.operand invocation.graph graph)
      (image.reversedSubject.operand invocation.subject subject) invocation.config
    let restored ← image.restore calls.borrowString result
    return (selection, restored, [.subject, .graph, .expression])

theorem no_selection_borrow_result {image : Image} {mode : Mode}
    (compares : decide (mode = image.resetMode) = image.resetWhenEqual) (prior : Option α) :
    image.clear false mode prior = none := by
  simp [Image.clear, compares]

end RegexRel.MatchRelG3Orientation
