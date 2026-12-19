module

public import RegexRel.MatchRelC2BuilderRefine
public import RegexRel.MatchArena

@[expose] public section

namespace RegexRel.MatchRelC2AnchorErasure

open RustAstAdapter (Expr)
open RustParserAnchors (eraseAnchors)
open RustNfaArena (Resources Arena Nfa)
open RustNfaBuilderLists (Builder concatTail concatChildren altTail altChildren)
open RustNfaBuilderBoundedRepeat (RepeatOutput requiredTracked optionalStep optionalLoop boundedRepeat)
open RustNfaBuilderUnboundedRepeat (finish unboundedRepeat)
open RustNfaCompile (build buildFrom fromExpr BuildEnvelope stateCost edgeCost)

private abbrev PreservesErasure (builder : Builder) : Prop :=
  ∀ resources arena expr, builder resources arena (eraseAnchors expr) = builder resources arena expr

private theorem concat_tail_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (prior : Nfa) (parts : List Expr) :
    concatTail builder resources prior (parts.map eraseAnchors) =
      concatTail builder resources prior parts := by
  induction parts generalizing prior with
  | nil => rfl
  | cons child rest next =>
    simp only [List.map_cons, concatTail, same, next]

private theorem concat_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (arena : Arena) (parts : List Expr) :
    concatChildren builder resources arena (parts.map eraseAnchors) =
      concatChildren builder resources arena parts := by
  cases parts with
  | nil => rfl
  | cons child rest =>
    simp only [List.map_cons, concatChildren, same, concat_tail_erasure same]

private theorem alt_tail_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (prior : Nfa) (parts : List Expr) :
    altTail builder resources prior (parts.map eraseAnchors) =
      altTail builder resources prior parts := by
  induction parts generalizing prior with
  | nil => rfl
  | cons child rest next =>
    simp only [List.map_cons, altTail, same, next]

private theorem alt_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (arena : Arena) (parts : List Expr) :
    altChildren builder resources arena (parts.map eraseAnchors) =
      altChildren builder resources arena parts := by
  simp only [altChildren, alt_tail_erasure same]

private theorem required_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (body : Expr) (count : Nat) (prior : Nfa)
    (last : Option RustNfaBuilderBoundedRepeat.Fragment) :
    requiredTracked builder resources (eraseAnchors body) count prior last =
      requiredTracked builder resources body count prior last := by
  induction count generalizing prior last with
  | zero => rfl
  | succ count next =>
    simp only [requiredTracked, same, next]

private theorem optional_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (body : Expr) (count : Nat) (prior : Nfa) :
    optionalLoop builder resources (eraseAnchors body) count prior =
      optionalLoop builder resources body count prior := by
  induction count generalizing prior with
  | zero => rfl
  | succ count next =>
    simp only [optionalLoop, optionalStep, same, next]

private theorem bounded_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (arena : Arena) (body : Expr) (lower upper : Nat) :
    boundedRepeat builder resources arena (eraseAnchors body) lower upper =
      boundedRepeat builder resources arena body lower upper := by
  simp only [boundedRepeat, required_erasure same, optional_erasure same]

private theorem finish_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (body : Expr) (receipt : RepeatOutput) :
    finish builder resources (eraseAnchors body) receipt =
      finish builder resources body receipt := by
  rcases receipt with ⟨output, last⟩
  cases last with
  | none => simp only [finish, same]
  | some last => rfl

private theorem unbounded_erasure {builder : Builder} (same : PreservesErasure builder)
    (resources : Resources) (arena : Arena) (body : Expr) (lower : Nat) :
    unboundedRepeat builder resources arena (eraseAnchors body) lower =
      unboundedRepeat builder resources arena body lower := by
  simp only [unboundedRepeat, required_erasure same, finish_erasure same]

private theorem envelope_erasure (resources : Resources) (arena : Arena) (expr : Expr) :
    BuildEnvelope resources arena (eraseAnchors expr) = BuildEnvelope resources arena expr := by
  simp only [BuildEnvelope, stateCost, edgeCost, MatchArena.plan_erased]

/-- Replacing anchors by empty leaves preserves the successful graph,
including every row, edge, and endpoint, and preserves logical refusal. -/
theorem build_anchor_erasure (fuel : Nat) (resources : Resources) (arena : Arena) (expr : Expr) :
    build fuel resources arena (eraseAnchors expr) = build fuel resources arena expr := by
  induction fuel generalizing resources arena expr with
  | zero => rfl
  | succ fuel next =>
    have same : PreservesErasure (build fuel) := next
    rw [build.eq_def (fuel + 1) resources arena (eraseAnchors expr),
      build.eq_def (fuel + 1) resources arena expr]
    dsimp only
    simp only [MatchArena.plan_erased, envelope_erasure]
    split
    · cases expr with
      | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
        simp only [eraseAnchors, RustNfaBuilderAtoms.buildAtom, RustNfaBuilderAtoms.kindOf]
      | concat parts span =>
        simpa only [eraseAnchors] using concat_erasure same resources arena parts
      | alt branches span =>
        simpa only [eraseAnchors] using alt_erasure same resources arena branches
      | «repeat» body lower upper span =>
        cases upper with
        | none => simpa only [eraseAnchors] using unbounded_erasure same resources arena body lower
        | some high =>
          simpa only [eraseAnchors] using
            congrArg (Option.map RepeatOutput.output) (bounded_erasure same resources arena body lower high)
    · rfl

theorem from_expr_anchor_erasure (resources : Resources) (expr : Expr) :
    fromExpr resources (eraseAnchors expr) = fromExpr resources expr := by
  simp only [fromExpr, buildFrom, MatchArena.plan_erased, build_anchor_erasure]

theorem captured_anchor_erasure (resources : Resources) (expr : Expr) :
    MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom
        resources (eraseAnchors expr) =
      MatchRelC2Compile.pinnedRoot.execute MatchRelC2Compile.pinnedBuilder.buildFrom resources expr := by
  simp only [MatchRelC2Compile.linked_compile_exact, from_expr_anchor_erasure]

end RegexRel.MatchRelC2AnchorErasure
