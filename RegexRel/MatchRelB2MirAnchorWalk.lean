module

public import RegexRel.MatchRelB2MirFullParser

@[expose] public section
namespace RegexRel.MatchRelB2MirAnchorWalk

open RustAstAdapter (Expr Span)
open RustParserAnchors (AnchorError AnchorErrorKind)
open MatchRelB2MirParse (Alt Error Plan Parser)
open RustParserRecursive (Parsed)
open RegexSourceLanguage (Policy)

/- The recursive MIR reads the anchor node's span, walks alternative and
    concatenation children in iterator order, and visits only the body of a
    repeat. The compiler's repeat Box checks are modeled under well-formed
    valid, aligned, nonnull Box references. -/
mutual
  def visit : Expr → Option AnchorError
    | .anchorStart span | .anchorEnd span => some ⟨.nested, span⟩
    | .concat children _ | .alt children _ => visitChildren children
    | .repeat body _ _ _ => visit body
    | _ => none

  def visitChildren : List Expr → Option AnchorError
    | [] => none
    | child :: rest => match visit child with
      | some err => some err
      | none => visitChildren rest
end

def checkPart (p : Plan) (length : Nat) (item : Expr × Nat) : Option AnchorError :=
  match item.1 with
  | .anchorStart span => if item.2 = p.firstAnchorIndex then none else some ⟨.start, span⟩
  | .anchorEnd span => if item.2 + p.trailingAnchorOffset = length then none else some ⟨.finish, span⟩
  | expr => visit expr

def validate (p : Plan) : Expr → Option AnchorError
  | .anchorStart _ | .anchorEnd _ => none
  | .concat pieces _ => pieces.zipIdx.findSome? (checkPart p pieces.length)
  | expr => visit expr

def finish (p : Plan) (tree : Parsed) : ParserSites.Result Parsed :=
  match validate p tree.expr with
  | none => .ok tree
  | some err => .error (ParserSites.decline .anchorPosition err.span (p.anchorMessage err.kind))

def inner (p : Plan) (alt : Alt) (policy : Policy) (input : String) : ParserSites.Result Parsed := do
  let parser := p.new input policy
  let parsed ← alt parser
  let complete ← p.complete parser parsed
  finish p complete

def parse (p : Policy) (input : String) : Except Error Expr :=
  let entry := MatchRelB2MirCaptured.captured
  match inner entry MatchRelB2MirFullParser.fullAlt p input with
  | .ok x => .ok x.expr
  | .error f => .error (entry.withDefaultHint (MatchRelB2MirWire.nativeError f))

open RustSourceCandidates (subexprs)
open RustParserAnchors (isAnchor nested)

private def first (nodes : List Expr) : Option AnchorError :=
  (nodes.find? isAnchor).map (fun x => ⟨.nested, x.span⟩)

private theorem first_append (xs ys : List Expr) :
    first (xs ++ ys) = match first xs with | some x => some x | none => first ys := by
  unfold first
  rw [List.find?_append]
  cases xs.find? isAnchor <;> rfl

theorem recursive_exact (expr : Expr) : visit expr = nested expr := by
  induction expr using Expr.rec (motive_2 := fun xs => visitChildren xs = first (xs.flatMap subexprs)) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simp [visit, nested, subexprs, isAnchor, Expr.span]
  | concat xs s ih | alt xs s ih =>
    simpa only [visit, nested, subexprs, List.find?_cons, isAnchor, Bool.false_eq_true,
      ↓reduceIte, first] using ih
  | «repeat» body lo hi s ih =>
    simpa only [visit, nested, subexprs, List.find?_cons, isAnchor, Bool.false_eq_true,
      ↓reduceIte] using ih
  | nil => rfl
  | cons x xs ih rest =>
    rw [visitChildren, List.flatMap_cons, first_append, ih, rest]
    rfl

theorem checkPart_exact (p : Plan) (length : Nat) (item : Expr × Nat) :
    checkPart p length item = p.checkPart length item := by
  obtain ⟨expr, index⟩ := item
  cases expr <;> simp only [checkPart, Plan.checkPart, recursive_exact]

theorem validate_exact (p : Plan) (expr : Expr) : validate p expr = p.findAnchorError expr := by
  cases expr with
  | concat xs s =>
    simp only [validate, Plan.findAnchorError, show checkPart p xs.length = p.checkPart xs.length
      from funext (checkPart_exact p xs.length)]
  | _ => simp only [validate, Plan.findAnchorError, recursive_exact]

theorem native_validation_exact (tree : Parsed) :
    finish MatchRelB2MirCaptured.captured tree =
      match RustParserAnchors.validateAnchors tree.expr with
      | none => .ok tree
      | some err => .error (ParserSites.decline .anchorPosition err.span
          (MatchRelB2MirParse.standard.anchorMessage err.kind)) := by
  rw [finish, validate_exact, MatchRelB2MirCaptured.captured_operands]
  have h : MatchRelB2MirParse.standard.findAnchorError tree.expr =
      RustParserAnchors.validateAnchors tree.expr := by
    cases tree.expr <;> rfl
  rw [h]

theorem checked_parser_exact (p : Policy) (input : String) :
    parse p input = MatchRelB2MirFullParser.parse p input := by
  unfold parse MatchRelB2MirFullParser.parse inner Plan.inner
  simp only [finish, Plan.anchor, validate_exact]
  rfl

theorem checked_admitted (alt : Alt) (policy : Policy) (input : String) (tree : Parsed)
    (h : inner MatchRelB2MirCaptured.captured alt policy input = .ok tree) :
    RustParserAnchors.Admitted tree.expr := by
  unfold inner at h
  cases hal : alt (MatchRelB2MirCaptured.captured.new input policy) with
  | error fault => simp [hal, bind, Except.bind] at h
  | ok result =>
    cases hc : MatchRelB2MirCaptured.captured.complete
        (MatchRelB2MirCaptured.captured.new input policy) result with
    | error fault => simp [hal, hc, bind, Except.bind] at h
    | ok full =>
      have tested : finish MatchRelB2MirCaptured.captured full = .ok tree := by
        simpa [hal, hc, bind, Except.bind] using h
      rw [native_validation_exact] at tested
      cases hv : RustParserAnchors.validateAnchors full.expr with
      | some err => simp [hv] at tested
      | none =>
        simp [hv] at tested
        subst tree
        exact (RustParserAnchors.validate_exact full.expr).mp hv


end RegexRel.MatchRelB2MirAnchorWalk
