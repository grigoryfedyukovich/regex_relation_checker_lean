import RegexRel.OneReader.AnchorProof
/-! A depth-parametric recursive pilot. For repeat spines, every callee is
executed through the exact recursive MIR body. List branches are executable
too, but the universal model theorem below is restricted to the spine. -/
namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested isAnchor)
open RustSourceCandidates (subexprs)
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def Spine : Expr → Prop
  | .concat .. | .alt .. => False
  | .repeat x .. => Spine x
  | _ => True

def height : Expr → Nat
  | .repeat x .. => height x + 1
  | _ => 1

theorem nested_repeat (x : Expr) (lo : Nat) (hi : Option Nat) (sp : Span) :
    nested (.repeat x lo hi sp) = nested x := by
  simp [nested,subexprs,isAnchor]

theorem linked_spine {img : Array String} (ok : nestedCheck img = true)
    (n : FrontendErrors.newCheck img = true) (u : FrontendErrors.unsupportedCheck img = true)
    (x : Expr) (spine : Spine x) (depth : Nat) (enough : height x ≤ depth) :
    execute img 5 depth (encoded x) = some (readResult (nested x)) := by
  induction x using Expr.rec (motive_2 := fun _ => True) generalizing depth with
  | nil => trivial
  | cons => trivial
  | concat xs sp ih => simp [Spine] at spine
  | alt xs sp ih => simp [Spine] at spine
  | empty sp =>
    cases depth with
    | zero => simp [height] at enough
    | succ d =>
      simp only [execute,ok,↓reduceIte]
      change runBody img (execute img 5 d) 5 (.empty sp) = _
      rw [run_empty img (execute img 5 d) sp 2]
      simp [nested,subexprs,isAnchor,readResult]
  | literal c sp =>
    cases depth with
    | zero => simp [height] at enough
    | succ d =>
      simp only [execute,ok,↓reduceIte]
      change runBody img (execute img 5 d) 5 (.literal c sp) = _
      rw [run_literal img (execute img 5 d) c sp 2]
      simp [nested,subexprs,isAnchor,readResult]
  | charSet c sp =>
    cases depth with
    | zero => simp [height] at enough
    | succ d =>
      simp only [execute,ok,↓reduceIte]
      change runBody img (execute img 5 d) 5 (.charSet c sp) = _
      rw [run_charset img (execute img 5 d) c sp 2]
      simp [nested,subexprs,isAnchor,readResult]
  | anchorStart sp =>
    cases depth with
    | zero => simp [height] at enough
    | succ d =>
      simp only [execute,ok,↓reduceIte]
      change runBody img (execute img 5 d) 5 (if true then .anchorStart sp else .anchorEnd sp) = _
      rw [run_anchor n u (execute img 5 d) sp 1 true]
      simp [nested,subexprs,isAnchor,readResult,RustAstAdapter.Expr.span]
  | anchorEnd sp =>
    cases depth with
    | zero => simp [height] at enough
    | succ d =>
      simp only [execute,ok,↓reduceIte]
      change runBody img (execute img 5 d) 5 (if false then .anchorStart sp else .anchorEnd sp) = _
      rw [run_anchor n u (execute img 5 d) sp 1 false]
      simp [nested,subexprs,isAnchor,readResult,RustAstAdapter.Expr.span]
  | «repeat» body lo hi sp ih =>
    cases depth with
    | zero => simp [height] at enough
    | succ d =>
      have enoughBody : height body ≤ d := by simpa [height] using enough
      have bodySpine : Spine body := by simpa [Spine] using spine
      have child := ih bodySpine d enoughBody
      simp only [execute,ok,↓reduceIte]
      rw [nested_repeat]
      exact run_repeat img (execute img 5 d) body lo hi sp 0 _ child

end RegexRel.OneReader.AnchorReader
