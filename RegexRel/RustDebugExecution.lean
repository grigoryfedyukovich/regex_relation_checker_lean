module

public import RegexRel.RustDebugDerived

@[expose] public section

/-!
# Deferred execution of ordinary derived Debug formatting

Child fields are callbacks to the source-shaped builders. A stored error skips
later child formatting while the builder's field bookkeeping still advances.
Leaf decimal/character formatters are parameters: the successful-output theorem
uses their output specifications, and does not assert arbitrary failing leaves
have the same internal write-call boundaries as compiled Rust.
-/

namespace RegexRel.RustDebugExecution

open RustAstAdapter
open RustDebugBuilder
open RustDebugDerived

structure LeafFormatters (σ : Type) where
  decimal : Nat → σ → Outcome σ
  character : Scalar → σ → Outcome σ

structure LeafOutputs (leaves : LeafFormatters Chars) (ops : Primitives) : Prop where
  decimal : ∀ value, Outputs (leaves.decimal value) (ops.decimal value)
  character : ∀ value, Outputs (leaves.character value) (ops.character value)

def appendLeaves (ops : Primitives) : LeafFormatters Chars where
  decimal := fun value => appendWriter (ops.decimal value)
  character := fun value => appendWriter (ops.character value)

theorem appendLeaves_outputs (ops : Primitives) : LeafOutputs (appendLeaves ops) ops :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def emitOption {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ) :
    Option Nat → σ → Outcome σ
  | none => write "None".toList
  | some value => runTupleCallbacks write "Some".toList [leaves.decimal value]

def emitSpan {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ)
    (span : Span) : σ → Outcome σ :=
  runRecordCallbacks write "Span".toList
    [("start".toList, leaves.decimal span.start), ("end".toList, leaves.decimal span.stop)]

def emitInterval {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ)
    (interval : Interval) : σ → Outcome σ :=
  runRecordCallbacks write "Interval".toList
    [("start".toList, leaves.decimal interval.lo), ("end".toList, leaves.decimal interval.hi)]

def emitSet {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ)
    (intervals : List Interval) : σ → Outcome σ :=
  runRecordCallbacks write "CharSet".toList
    [("intervals".toList,
      runListCallbacks write (intervals.map (emitInterval write leaves)))]

mutual
  def emitKind {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ) :
      Expr → σ → Outcome σ
    | .empty _ => write "Empty".toList
    | .literal value _ => runTupleCallbacks write "Literal".toList [leaves.character value]
    | .charSet set _ => runTupleCallbacks write "CharSet".toList [emitSet write leaves set.val]
    | .concat parts _ =>
        runTupleCallbacks write "Concat".toList
          [runListCallbacks write (exprCallbacks write leaves parts)]
    | .alt branches _ =>
        runTupleCallbacks write "Alt".toList
          [runListCallbacks write (exprCallbacks write leaves branches)]
    | .repeat body lo hi _ =>
        runRecordCallbacks write "Repeat".toList
          [("expr".toList, runRecordCallbacks write "Expr".toList
            [("kind".toList, emitKind write leaves body),
             ("span".toList, emitSpan write leaves body.span)]),
           ("min".toList, leaves.decimal lo), ("max".toList, emitOption write leaves hi)]
    | .anchorStart _ => write "AnchorStart".toList
    | .anchorEnd _ => write "AnchorEnd".toList
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  def exprCallbacks {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ) :
      List Expr → List (σ → Outcome σ)
    | [] => []
    | r :: rs =>
        runRecordCallbacks write "Expr".toList
          [("kind".toList, emitKind write leaves r),
           ("span".toList, emitSpan write leaves r.span)] :: exprCallbacks write leaves rs
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

def emitExpr {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ)
    (r : Expr) : σ → Outcome σ :=
  runRecordCallbacks write "Expr".toList
    [("kind".toList, emitKind write leaves r), ("span".toList, emitSpan write leaves r.span)]

theorem exprCallbacks_eq_map {σ : Type} (write : Writer σ) (leaves : LeafFormatters σ)
    (rs : List Expr) : exprCallbacks write leaves rs = rs.map (emitExpr write leaves) := by
  induction rs with
  | nil => simp [exprCallbacks]
  | cons r rs ih => simp [exprCallbacks, emitExpr, ih]

theorem outputs_map {α : Type} (values : List α)
    (format : α → Chars → Outcome Chars) (render : α → Chars)
    (hformat : ∀ value, Outputs (format value) (render value)) :
    List.Forall₂ Outputs (values.map format) (values.map render) := by
  induction values with
  | nil => exact .nil
  | cons value rest ih => exact .cons (hformat value) ih

theorem emitOption_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (value : Option Nat) :
    Outputs (emitOption appendWriter leaves value) (optionChars ops value) := by
  intro before
  cases value with
  | none => rfl
  | some value =>
      unfold emitOption optionChars
      apply runTupleCallbacks_append
      exact .cons (h.decimal value) .nil

theorem emitSpan_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (span : Span) :
    Outputs (emitSpan appendWriter leaves span) (spanChars ops span) := by
  intro before
  unfold emitSpan spanChars
  apply runRecordCallbacks_append
  exact .cons ⟨rfl, h.decimal span.start⟩ (.cons ⟨rfl, h.decimal span.stop⟩ .nil)

theorem emitInterval_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (interval : Interval) :
    Outputs (emitInterval appendWriter leaves interval) (intervalChars ops interval) := by
  intro before
  unfold emitInterval intervalChars
  apply runRecordCallbacks_append
  exact .cons ⟨rfl, h.decimal interval.lo⟩ (.cons ⟨rfl, h.decimal interval.hi⟩ .nil)

theorem emitSet_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (intervals : List Interval) :
    Outputs (emitSet appendWriter leaves intervals) (setChars ops intervals) := by
  intro before
  unfold emitSet setChars
  apply runRecordCallbacks_append
  refine .cons ⟨rfl, ?_⟩ .nil
  intro state
  apply runListCallbacks_append
  exact outputs_map intervals _ _ (emitInterval_outputs leaves ops h)

theorem emitKind_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (r : Expr) :
    Outputs (emitKind appendWriter leaves r) (kindChars ops r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => List.Forall₂ Outputs
        (exprCallbacks appendWriter leaves rs) (exprsChars ops rs)) with
  | empty span | anchorStart span | anchorEnd span =>
      intro before
      simp only [emitKind, kindChars, appendWriter]
  | literal value span =>
      intro before
      simp only [emitKind, kindChars]
      apply runTupleCallbacks_append
      exact .cons (h.character value) .nil
  | charSet set span =>
      intro before
      simp only [emitKind, kindChars]
      apply runTupleCallbacks_append
      exact .cons (emitSet_outputs leaves ops h set.val) .nil
  | concat parts span ih | alt parts span ih =>
      intro before
      simp only [emitKind, kindChars]
      apply runTupleCallbacks_append
      refine .cons ?_ .nil
      intro state
      exact runListCallbacks_append _ _ state ih
  | «repeat» body lo hi span ih =>
      intro before
      simp only [emitKind, kindChars]
      apply runRecordCallbacks_append
      refine .cons ⟨rfl, ?_⟩
        (.cons ⟨rfl, h.decimal lo⟩ (.cons ⟨rfl, emitOption_outputs leaves ops h hi⟩ .nil))
      intro state
      dsimp only [Prod.snd]
      apply runRecordCallbacks_append
      exact .cons ⟨rfl, ih⟩ (.cons ⟨rfl, emitSpan_outputs leaves ops h body.span⟩ .nil)
  | nil =>
      simp only [exprCallbacks, exprsChars]
      exact .nil
  | cons r rs ihr ihs =>
      simp only [exprCallbacks, exprsChars]
      refine .cons ?_ ihs
      intro before
      apply runRecordCallbacks_append
      exact .cons ⟨rfl, ihr⟩ (.cons ⟨rfl, emitSpan_outputs leaves ops h r.span⟩ .nil)

theorem emitExpr_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (r : Expr) :
    Outputs (emitExpr appendWriter leaves r) (exprChars ops r) := by
  intro before
  unfold emitExpr exprChars
  apply runRecordCallbacks_append
  exact .cons ⟨rfl, emitKind_outputs leaves ops h r⟩
    (.cons ⟨rfl, emitSpan_outputs leaves ops h r.span⟩ .nil)

theorem exprCallbacks_outputs (leaves : LeafFormatters Chars) (ops : Primitives)
    (h : LeafOutputs leaves ops) (rs : List Expr) :
    List.Forall₂ Outputs (exprCallbacks appendWriter leaves rs) (exprsChars ops rs) := by
  rw [exprCallbacks_eq_map, exprsChars_eq_map]
  exact outputs_map rs _ _ (emitExpr_outputs leaves ops h)

theorem emitKind_append (ops : Primitives) (r : Expr) (before : Chars) :
    emitKind appendWriter (appendLeaves ops) r before = .ok (before ++ kindChars ops r) :=
  emitKind_outputs (appendLeaves ops) ops (appendLeaves_outputs ops) r before

theorem emitExpr_append (ops : Primitives) (r : Expr) (before : Chars) :
    emitExpr appendWriter (appendLeaves ops) r before = .ok (before ++ exprChars ops r) :=
  emitExpr_outputs (appendLeaves ops) ops (appendLeaves_outputs ops) r before

theorem emitKind_source_append (r : Expr) (before : Chars) :
    emitKind appendWriter (appendLeaves sourcePrimitives) r before =
      .ok (before ++ kindChars (codecPrimitives RustUnicodeSearchClassifier.binaryPolicy) r) := by
  rw [emitKind_append, sourcePrimitives_eq_codec]

theorem emitExpr_source_append (r : Expr) (before : Chars) :
    emitExpr appendWriter (appendLeaves sourcePrimitives) r before =
      .ok (before ++ exprChars (codecPrimitives RustUnicodeSearchClassifier.binaryPolicy) r) := by
  rw [emitExpr_append, sourcePrimitives_eq_codec]

end RegexRel.RustDebugExecution
