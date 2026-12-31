import RegexRel.OneReader.GroupSccRepeatOldModel
import RegexRel.OneReader.AnchorOuter

namespace RegexRel.OneReader.ParserOuter
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- Convert the actual full value-memory AST to the established read-only
anchor validator frame, preserving its constructor, span, vector order,
and recursive child values. Leaf payloads are not inspected by the anchor
reader. No AST from the source model is supplied to this executable adapter. -/
def projectAnchor : Nat → Val → Option Val
  | 0,_ => none
  | n+1,.node "Expr" [.node kind vals,sp] =>
    match kind,vals with
    | "Empty",[] | "AnchorStart",[] | "AnchorEnd",[] =>
      some (.node "Expr" [.node kind [],sp])
    | "Literal",[_] | "CharSet",[_] => some (.node "Expr" [.node kind [],sp])
    | "Concat",[.node "slice" children] | "Alt",[.node "slice" children] => do
      let parts ← children.mapM (projectAnchor n)
      return .node "Expr" [.node kind [.node "slice" parts],sp]
    | "Repeat",[.node "Box" [body],lo,hi] => do
      let part ← projectAnchor n body
      return .node "Expr" [.node "Repeat" [.node "Box" [.boxPointer "ast::Expr" 8 40 [0,0,1],part],lo,hi],sp]
    | _,_ => none
  | _ , _ => none

def runAnchorValue (img : Array String) (projectFuel blocks depth : Nat) (v : Val) : Option Val := do
  let x ← projectAnchor projectFuel v
  if AnchorReader.validateCheck img then
    (run (AnchorReader.outerWorld img (AnchorReader.execute img blocks depth)) AnchorReader.validateCode blocks 0
      (AnchorReader.frame x)).map (· 0)
  else none

theorem mapM_project (xs : List Expr) (n : Nat)
    (parts : ∀ e ∈ xs, projectAnchor n (ParserGroup.modelValue e) = some (AnchorReader.encoded e)) :
    (xs.map ParserGroup.modelValue).mapM (projectAnchor n) = some (xs.map AnchorReader.encoded) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have first := parts x (by simp)
    have rest := ih (fun e h => parts e (by simp [h]))
    simp [List.mapM_cons,first,rest]

theorem projectAnchor_model (x : Expr) (fuel : Nat) (enough : sizeOf x ≤ fuel) :
    projectAnchor fuel (ParserGroup.modelValue x) = some (AnchorReader.encoded x) := by
  revert fuel
  induction x using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, ∀ fuel, sizeOf x ≤ fuel →
      projectAnchor fuel (ParserGroup.modelValue x) = some (AnchorReader.encoded x)) with
  | nil => rename_i x mem fuel enough; cases mem
  | cons x xs ih ihs =>
    rename_i y mem fuel enough
    rcases List.mem_cons.mp mem with h | h
    · rw [h] at enough ⊢; exact ih fuel enough
    · exact ihs _ h fuel enough
  | empty sp => intro fuel enough; cases fuel <;> simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span] at enough ⊢ <;> omega
  | literal c sp => intro fuel enough; cases fuel <;> simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span] at enough ⊢ <;> omega
  | charSet c sp => intro fuel enough; cases fuel <;> simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span] at enough ⊢ <;> omega
  | anchorStart sp => intro fuel enough; cases fuel <;> simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span] at enough ⊢ <;> omega
  | anchorEnd sp => intro fuel enough; cases fuel <;> simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span] at enough ⊢ <;> omega
  | «repeat» x lo hi sp ih =>
    intro fuel enough
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have smaller : sizeOf x ≤ n := by rw [Expr.repeat.sizeOf_spec] at enough; omega
      have child := ih n smaller
      cases hi <;> simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span,ParserGroup.option] at child ⊢ <;> simp [child]
  | concat xs sp ih =>
    intro fuel enough
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have kids : ∀ e ∈ xs, projectAnchor n (ParserGroup.modelValue e) = some (AnchorReader.encoded e) := by
        intro e mem
        have small := List.sizeOf_lt_of_mem mem
        rw [Expr.concat.sizeOf_spec] at enough
        exact ih e mem n (by omega)
      simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.modelValues_eq,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span,mapM_project xs n kids]
  | alt xs sp ih =>
    intro fuel enough
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have kids : ∀ e ∈ xs, projectAnchor n (ParserGroup.modelValue e) = some (AnchorReader.encoded e) := by
        intro e mem
        have small := List.sizeOf_lt_of_mem mem
        rw [Expr.alt.sizeOf_spec] at enough
        exact ih e mem n (by omega)
      simp [projectAnchor,ParserGroup.modelValue,ParserGroup.modelKind,ParserGroup.modelValues_eq,ParserGroup.expr,ParserGroup.span,AnchorReader.encoded,AnchorReader.spanVal,FrontendErrors.span,RustAstAdapter.Expr.span,mapM_project xs n kids]

end RegexRel.OneReader.ParserOuter
