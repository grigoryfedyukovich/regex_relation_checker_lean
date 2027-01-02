import RegexRel.OneReader.ClosedBuilderTree
import RegexRel.OneReader.ClosedTreeBorrow
import RegexRel.OneReader.FrontendValueAdapter
import RegexRel.OneReader.RelocateFrame

/-! Concrete correspondence between the parser's owned tree, the entry's
path-pinned borrow, and the callee-local layout of the inherited Builder
runs. Only Expr boxes change. All constructors, scalar fields and spans
are retained. -/
namespace RegexRel.OneReader.Relocate
open ClosedRegistry
open ClosedStack
open RustAstAdapter (Expr Span)
open ParserGroup (modelValue modelValues modelKind)
open BuilderBuildLeaf (expr exprOwner literalKind charsetKind)
open BuilderRec (spanVal listKind)
open BuilderRecRepeat (encodeFull encodeFullList repeatTree optWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem scope_node {r : Nat} {t : String} (different : t ≠ "Box") (values : List Val) :
    scopeTree r (.node t values) = .node t (scopeTreeList r values) := by
  rw [scopeTree]
  all_goals simp_all

theorem pin_node {p : List Nat} {t : String} (different : t ≠ "Box") (values : List Val) :
    pinTree p (.node t values) = .node t (pinList p 0 values) := by
  rw [pinTree]
  simp_all

theorem scope_box (r : Nat) (fields : List Val) :
    scopeTree r (.node "Box" [.node "Expr" fields]) =
    .node "Box" [.boxPointer "ast::Expr" 8 r [0,0,1], scopeTree r (.node "Expr" fields)] := by
  rw [scopeTree]

theorem scope_pinned_box (r root : Nat) (p : List Nat) (fields : List Val) :
    scopeTree r (.node "Box" [.boxPointer "ast::Expr" 8 root p, .node "Expr" fields]) =
    .node "Box" [.boxPointer "ast::Expr" 8 r [0,0,1], scopeTree r (.node "Expr" fields)] := by
  rw [scopeTree]

private theorem scalar_eq (c : Scalar) : Char.ofNat c.val = RustDebugChar.toChar c := by
  rw [← RustDebugChar.toChar_toNat c,Char.ofNat_toNat]

private theorem scope_intervals (r : Nat) (xs : List Interval) :
    scopeTreeList r (xs.map CharSets.interval) = xs.map CharSets.interval := by
  induction xs with
  | nil => simp [scopeTreeList]
  | cons x xs ih =>
    simp [scopeTreeList,ih,CharSets.interval,scopeTree]

private theorem pin_intervals (xs : List Interval) (p : List Nat) (j : Nat) :
    pinList p j (xs.map CharSets.interval) = xs.map CharSets.interval := by
  induction xs generalizing j with
  | nil => simp [pinList]
  | cons x xs ih =>
    simp [pinList,ih,CharSets.interval,pinTree]

private theorem scope_charset (r : Nat) (xs : List Interval) :
    scopeTree r (CharSets.charset xs) = CharSets.charset xs := by
  simp only [CharSets.charset,CharSets.vector,scope_node (by decide : "CharSet" ≠ "Box"),
    scopeTreeList,scope_node (by decide : "slice" ≠ "Box"),scope_intervals]

private theorem pin_charset (xs : List Interval) (p : List Nat) :
    pinTree p (CharSets.charset xs) = CharSets.charset xs := by
  simp only [CharSets.charset,CharSets.vector,pin_node (by decide : "CharSet" ≠ "Box"),
    pinList,pin_node (by decide : "slice" ≠ "Box"),pin_intervals]

private theorem pin_span (p : List Nat) (sp : Span) :
    pinTree p (spanVal sp) = spanVal sp := by
  simp [spanVal,FrontendErrors.span,pinTree,pinList]

private theorem scope_span (r : Nat) (sp : Span) :
    scopeTree r (spanVal sp) = spanVal sp := by
  simp [spanVal,FrontendErrors.span,scopeTree,scopeTreeList]

private theorem pin_option (p : List Nat) (hi : Option Nat) :
    pinTree p (optWord hi) = optWord hi := by
  cases hi <;> simp [optWord,pinTree,pinList]

private theorem scope_option (r : Nat) (hi : Option Nat) :
    scopeTree r (optWord hi) = optWord hi := by
  cases hi <;> simp [optWord,scopeTree,scopeTreeList]

private theorem span_eq (sp : Span) : ParserGroup.span sp.start sp.stop = spanVal sp := rfl
private theorem option_eq (hi : Option Nat) : ParserGroup.option (hi.map Val.nat) = optWord hi := by
  cases hi <;> rfl

mutual
theorem scope_parser (e : Expr) :
    scopeTree exprOwner (modelValue e) = encodeFull e := by
  cases e with
  | empty sp | anchorStart sp | anchorEnd sp | literal _ sp =>
    simp [modelValue,modelKind,encodeFull,ParserGroup.expr,Expr.span,span_eq,expr,literalKind,scalar_eq,
      scopeTree,scopeTreeList,scope_span]
  | charSet set sp =>
    simp [modelValue,modelKind,encodeFull,ParserGroup.expr,Expr.span,span_eq,expr,charsetKind,
      scope_node (by decide : "Expr" ≠ "Box"),scope_node (by decide : "CharSet" ≠ "Box"),
      scopeTreeList,scope_span,scope_charset]
  | concat xs sp | alt xs sp =>
    simp [modelValue,modelKind,encodeFull,ParserGroup.expr,Expr.span,span_eq,expr,listKind,BuilderLeaves.vec,
      scope_node (by decide : "Expr" ≠ "Box"),scope_node (by decide : "Concat" ≠ "Box"),
      scope_node (by decide : "Alt" ≠ "Box"),scope_node (by decide : "slice" ≠ "Box"),scopeTreeList,
      scope_span,scope_parser_list xs]
  | «repeat» x lo hi sp =>
    have moved := scope_parser x
    simp [modelValue,ParserGroup.expr,Expr.span,span_eq,scopeTree,scopeTreeList,scope_span] at moved
    simp [modelValue,modelKind,encodeFull,ParserGroup.expr,Expr.span,span_eq,expr,repeatTree,
      BuilderRecRepeat.boxed,option_eq,scope_node (by decide : "Expr" ≠ "Box"),
      scope_node (by decide : "Repeat" ≠ "Box"),scopeTreeList,scope_box,scopeTree,scope_option,scope_span,
      moved]
termination_by sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

theorem scope_parser_list (xs : List Expr) :
    scopeTreeList exprOwner (modelValues xs) = encodeFullList xs := by
  cases xs with
  | nil => simp [modelValues,scopeTreeList,encodeFullList]
  | cons x xs =>
    rw [modelValues]
    change scopeTreeList exprOwner (modelValue x :: modelValues xs) = _
    simp [scopeTreeList,encodeFullList,scope_parser x,scope_parser_list xs]
termination_by sizeOf xs
decreasing_by all_goals (simp_wf <;> omega)
end

mutual
theorem scope_pinned_parser (r : Nat) (p : List Nat) (e : Expr) :
    scopeTree r (pinTree p (modelValue e)) = scopeTree r (modelValue e) := by
  cases e with
  | empty sp | anchorStart sp | anchorEnd sp | literal _ sp =>
    simp [modelValue,modelKind,ParserGroup.expr,Expr.span,span_eq,pinTree,pinList,pin_span]
  | charSet set sp =>
    simp [modelValue,modelKind,ParserGroup.expr,Expr.span,span_eq,pinTree,pinList,pin_span,pin_charset]
  | concat xs sp | alt xs sp =>
    simp [modelValue,modelKind,ParserGroup.expr,Expr.span,span_eq,pinTree,pinList,pin_span,
      scope_node (by decide : "Expr" ≠ "Box"),scope_node (by decide : "Concat" ≠ "Box"),
      scope_node (by decide : "Alt" ≠ "Box"),scope_node (by decide : "slice" ≠ "Box"),scopeTreeList,
      scope_pinned_parser_list r (p++[0,0]) 0 xs]
  | «repeat» x lo hi sp =>
    have moved := scope_pinned_parser r (p++[0]++[0]++[1]) x
    simp only [modelValue,ParserGroup.expr,span_eq] at moved
    simp only [modelValue,modelKind,ParserGroup.expr,show (.repeat x lo hi sp : Expr).span = sp from rfl,span_eq,option_eq]
    rw [pin_node (by decide : "Expr" ≠ "Box")]
    simp only [pinList,Nat.zero_add,pin_span]
    rw [pin_node (by decide : "Repeat" ≠ "Box")]
    simp only [pinList,Nat.zero_add,pin_option,pinTree.eq_1,pinTree.eq_3]
    have child := pin_node (p := p++[0]++[0]++[1]) (by decide : "Expr" ≠ "Box")
      [modelKind x, spanVal x.span]
    rw [child]
    simp only [scope_node (by decide : "Expr" ≠ "Box"),scope_node (by decide : "Repeat" ≠ "Box"),
      scopeTreeList,scope_box,scope_pinned_box]
    rw [child] at moved
    simp only [scope_node (by decide : "Expr" ≠ "Box"),scopeTreeList] at moved
    rw [moved]
termination_by sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

theorem scope_pinned_parser_list (r : Nat) (p : List Nat) (j : Nat) (xs : List Expr) :
    scopeTreeList r (pinList p j (modelValues xs)) = scopeTreeList r (modelValues xs) := by
  cases xs with
  | nil => simp [modelValues,pinList]
  | cons x xs =>
    rw [modelValues]
    change scopeTreeList r (pinList p j (modelValue x :: modelValues xs)) = _
    simp only [pinList,scopeTreeList,scope_pinned_parser r (p++[j]) x,
      scope_pinned_parser_list r p (j+1) xs]
    rfl
termination_by sizeOf xs
decreasing_by all_goals (simp_wf <;> omega)
end

theorem pinned_parser_replays (e : Expr) (p : List Nat) :
    scopeTree exprOwner (pinTree p (modelValue e)) = encodeFull e :=
  (scope_pinned_parser exprOwner p e).trans (scope_parser e)

mutual
theorem scope_parser_moves {ρ : Map} {r : Nat} (root : ρ exprOwner r []) (e : Expr) :
    Same ρ (encodeFull e) (scopeTree r (modelValue e)) := by
  cases e with
  | empty sp | anchorStart sp | anchorEnd sp | literal _ sp =>
    rw [← scope_parser]
    simp [modelValue,modelKind,ParserGroup.expr,Expr.span,span_eq,scopeTree,scopeTreeList,scope_span]
    exact same_solid _ (by rfl)
  | charSet set sp =>
    rw [← scope_parser]
    simp [modelValue,modelKind,ParserGroup.expr,Expr.span,span_eq,scopeTree,scopeTreeList,scope_span,scope_charset]
    refine .node _ (.cons (.node _ (.cons (same_solid _ ?_) .nil)) (.cons (same_solid _ (by rfl)) .nil))
    change (solidList (set.val.map CharSets.interval) && true) = true
    induction set.val with
    | nil => rfl
    | cons x xs ih => simpa [solidList,CharSets.interval,solid] using ih
  | concat xs sp | alt xs sp =>
    simp [modelValue,modelKind,encodeFull,ParserGroup.expr,Expr.span,span_eq,expr,listKind,BuilderLeaves.vec,
      scope_node (by decide : "Expr" ≠ "Box"),scope_node (by decide : "Concat" ≠ "Box"),
      scope_node (by decide : "Alt" ≠ "Box"),scope_node (by decide : "slice" ≠ "Box"),scopeTreeList,scope_span]
    exact .node _ (.cons (.node _ (.cons (.node _ (scope_parser_moves_list root xs)) .nil))
      (.cons (same_solid _ (by rfl)) .nil))
  | «repeat» x lo hi sp =>
    have moved := scope_parser_moves root x
    simp only [modelValue,ParserGroup.expr,Expr.span,span_eq,scope_node (by decide : "Expr" ≠ "Box"),
      scopeTreeList,scope_span] at moved
    simp only [modelValue,modelKind,encodeFull,ParserGroup.expr,Expr.span,span_eq,expr,repeatTree,
      BuilderRecRepeat.boxed,option_eq,scope_node (by decide : "Expr" ≠ "Box"),
      scope_node (by decide : "Repeat" ≠ "Box"),scopeTreeList,scope_box,scope_option,scope_span]
    have marker : Same ρ (.boxPointer "ast::Expr" 8 exprOwner [0,0,1]) (.boxPointer "ast::Expr" 8 r [0,0,1]) :=
      Same.box "ast::Expr" 8 [0,0,1] root
    have bound : Same ρ (optWord hi) (optWord hi) := by cases hi <;> exact same_solid _ (by rfl)
    have num : scopeTree r (.nat lo) = .nat lo := by simp [scopeTree]
    rw [num]
    exact .node _ (.cons (.node _ (.cons (.node _ (.cons marker (.cons moved .nil)))
      (.cons (.nat _) (.cons bound .nil)))) (.cons (same_solid _ (by rfl)) .nil))
termination_by sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

theorem scope_parser_moves_list {ρ : Map} {r : Nat} (root : ρ exprOwner r []) (xs : List Expr) :
    SameL ρ (encodeFullList xs) (scopeTreeList r (modelValues xs)) := by
  cases xs with
  | nil => simp only [modelValues,scopeTreeList,encodeFullList]; exact .nil
  | cons x xs =>
    rw [modelValues,encodeFullList]
    change SameL ρ (_ :: _) (scopeTreeList r (modelValue x :: modelValues xs))
    rw [scopeTreeList]
    exact .cons (scope_parser_moves root x) (scope_parser_moves_list root xs)
termination_by sizeOf xs
decreasing_by all_goals (simp_wf <;> omega)
end

end RegexRel.OneReader.Relocate
