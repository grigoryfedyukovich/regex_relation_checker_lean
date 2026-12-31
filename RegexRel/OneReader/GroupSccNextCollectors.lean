import RegexRel.OneReader.GroupSccRepeatOldModel
import RegexRel.OneReader.GroupSccConcatError
import RegexRel.OneReader.GroupSccAltError

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustAstAdapter (Expr)
open RustParserRecursive (concatNode altNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def modelPiece (e : Expr) : PieceInfo := ⟨modelKind e,e.span.start,e.span.stop⟩

theorem modelPiece_value (e : Expr) : (modelPiece e).encoded = modelValue e := rfl

theorem modelPieces_values (xs : List Expr) : (xs.map modelPiece).map PieceInfo.encoded = modelValues xs := by
  rw [modelValues_eq,List.map_map]
  rfl

/-- The collector's real singleton-elision and multi-piece span rules
are exactly the independent full AST model on arbitrary expression
constructors, not only empty/group spine pieces. -/
theorem concatResult_modelValue (input : String) (start stop : Nat) (xs : List Expr)
    (last : ∀ e, xs.getLast? = some e → e.span.stop = currentOffset input stop) :
    concatResult (currentOffset input start) (xs.map modelPiece) =
      modelValue (concatNode input start stop xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [concatResult,concatNode,modelValue,modelKind,RustAstAdapter.Expr.span,sourceSpan,emptyExpr]
  | append_singleton pre e ih =>
    have spanEnd := last e (by simp)
    cases pre with
    | nil => simp [concatResult,concatNode,modelPiece_value]
    | cons a as =>
      have shape : concatNode input start stop ((a::as) ++ [e]) =
          .concat ((a::as) ++ [e]) (sourceSpan input start stop) := by
        cases as <;> rfl
      rw [shape]
      have rev : (((a::as) ++ [e]).map modelPiece).reverse =
          modelPiece e :: ((a::as).map modelPiece).reverse := by
        simp [List.reverse_append]
      unfold concatResult
      rw [rev]
      cases h : ((a::as).map modelPiece).reverse with
      | nil => simp at h
      | cons x rest =>
        change expr (.node "Concat" [.node "slice" ((((a::as) ++ [e]).map modelPiece).map PieceInfo.encoded)]) (currentOffset input start) e.span.stop = _
        rw [modelPieces_values,spanEnd]
        simp [modelValue,modelKind,RustAstAdapter.Expr.span,sourceSpan]

/-- The alternative collector elides only the single branch and otherwise
uses the exact last branch's endpoint, as in the independent altNode. -/
theorem altResult_modelValue (input : String) (start stop : Nat) (first : Expr) (later : List Expr)
    (last : ∀ e, (first::later).getLast? = some e → e.span.stop = currentOffset input stop) :
    altResult (currentOffset input start) ((first::later).map modelPiece) =
      modelValue (altNode input start stop first later) := by
  induction later using List.reverseRecOn with
  | nil => simp [altResult,altNode,modelPiece_value]
  | append_singleton pre e ih =>
    have spanEnd := last e (List.getLast?_concat (l := first::pre) (a := e))
    have shape : altNode input start stop first (pre ++ [e]) =
      .alt (first :: (pre ++ [e])) (sourceSpan input start stop) := by
      cases pre <;> rfl
    rw [shape]
    have rev : ((first :: (pre ++ [e])).map modelPiece).reverse =
        modelPiece e :: ((first::pre).map modelPiece).reverse := by
      rw [show first::(pre++[e]) = (first::pre)++[e] by rfl]; simp [List.reverse_append]
    unfold altResult
    rw [rev]
    cases h : ((first::pre).map modelPiece).reverse with
    | nil => simp at h
    | cons x rest =>
      change expr (.node "Alt" [.node "slice" ((((first::pre) ++ [e]).map modelPiece).map PieceInfo.encoded)]) (currentOffset input start) e.span.stop = _
      rw [modelPieces_values,spanEnd]
      simp [modelValue,modelKind,RustAstAdapter.Expr.span,sourceSpan]

/-- Independent AST payload and exact owner cursor on the complete compiled
concat collector. The trace supplies only direct repeat/cursor facts. -/
theorem concatModelReturns (invoke : Invoke) (input : String) (config : Val) (start stop : Nat)
    (xs : List Expr)
    (offsetCall : invoke .offset (Owner input start config) = some (.nat (currentOffset input start),Owner input start config))
    (trace : PieceTrace invoke (Owner input start config) (Owner input stop config) (xs.map modelPiece))
    (last : ∀ e, xs.getLast? = some e → e.span.stop = currentOffset input stop) :
    Returns (world fixed {} invoke) code54411 0 (frame (Owner input start config))
      (fun t => t 0 = .node "Ok" [modelValue (concatNode input start stop xs)] ∧ t parserOwner = Owner input stop config) := by
  have ran := concatTraceReturns invoke _ _ _ _ offsetCall trace
  exact groupWeaken ran (fun t h => ⟨by simpa [concatResult_modelValue input start stop xs last] using h.1,h.2⟩)

/-- Independent AST payload and exact owner cursor on the complete compiled
alternative collector over arbitrary branches. Allocation is released. -/
theorem altModelReturns (invoke : Invoke) (input : String) (config : Val) (start mid stop : Nat)
    (first : Expr) (later : List Expr)
    (offsetCall : invoke .offset (Owner input start config) = some (.nat (currentOffset input start),Owner input start config))
    (firstCall : invoke .concat (Owner input start config) = some (.node "Ok" [modelValue first],Owner input mid config))
    (trace : BranchTrace invoke (Owner input mid config) (Owner input stop config) (later.map modelPiece))
    (last : ∀ e, (first::later).getLast? = some e → e.span.stop = currentOffset input stop) :
    Returns (world fixed {} invoke) code54102 0 (frame (Owner input start config))
      (fun t => t 0 = .node "Ok" [modelValue (altNode input start stop first later)] ∧
        t parserOwner = Owner input stop config ∧ t allocation = .released) := by
  have ran := altTraceReturns invoke _ _ _ _ (modelPiece first) _ offsetCall firstCall trace
  exact groupWeaken ran (fun t h => ⟨by simpa [←List.map_cons,altResult_modelValue input start stop first later last] using h.1,h.2⟩)

end RegexRel.OneReader.ParserGroup
