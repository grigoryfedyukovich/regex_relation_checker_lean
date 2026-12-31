import RegexRel.OneReader.ParserAtomNextSccClosed
import RegexRel.OneReader.SizedBuilderSource
namespace RegexRel.OneReader.FrontendValueAdapter
open RustAstAdapter (Expr)
open ParserGroup (modelValue modelKind modelValues)
open BuilderRecRepeat (encodeFull encodeFullList)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/- Translate the live parsed owner to the size and builder frame layouts.
No model AST is consulted. Repeated children remain explicit owned payloads;
logical pointer tokens identify their actual path in the new local frame. -/
mutual
def adapt (owner : Nat) (path : List Nat) (v : Val) : Option (Val × Val) :=
  match v with
  | .node "Expr" [.node "Empty" [],sp] =>
    some (.node "Expr" [.node "Empty" []],.node "Expr" [.node "Empty" [],sp])
  | .node "Expr" [.node "Literal" [.char c],sp] =>
    some (.node "Expr" [.node "Literal" []],.node "Expr" [.node "Literal" [.char c],sp])
  | .node "Expr" [.node "CharSet" [set],sp] =>
    some (.node "Expr" [.node "CharSet" []],.node "Expr" [.node "CharSet" [set],sp])
  | .node "Expr" [.node "AnchorStart" [],sp] =>
    some (.node "Expr" [.node "AnchorStart" []],.node "Expr" [.node "AnchorStart" [],sp])
  | .node "Expr" [.node "AnchorEnd" [],sp] =>
    some (.node "Expr" [.node "AnchorEnd" []],.node "Expr" [.node "AnchorEnd" [],sp])
  | .node "Expr" [.node "Concat" [.node "slice" xs],sp] => do
    let (ss,bs) ← adaptList owner (path++[0,0]) 0 xs
    return (.node "Expr" [.node "Concat" [.node "slice" ss]],.node "Expr" [.node "Concat" [.node "slice" bs],sp])
  | .node "Expr" [.node "Alt" [.node "slice" xs],sp] => do
    let (ss,bs) ← adaptList owner (path++[0,0]) 0 xs
    return (.node "Expr" [.node "Alt" [.node "slice" ss]],.node "Expr" [.node "Alt" [.node "slice" bs],sp])
  | .node "Expr" [.node "Repeat" [.node "Box" [x],.nat lo,hi],sp] => do
    let upper ← match hi with
      | .node "None" [] => some none
      | .node "Some" [.nat n] => some (some n)
      | _ => none
    let (sv,bv) ← adapt owner (path++[1]) x
    return (.node "Expr" [.node "Repeat" [.node "Box" [.boxPointer "ast::Expr" 8 owner (path++[1])],
      .nat lo,SizeRec.optionWord upper],sv],BuilderRecRepeat.repeatTree bv lo upper sp)
  | _ => none
termination_by sizeOf v
decreasing_by all_goals simp_wf; all_goals omega
def adaptList (owner : Nat) (path : List Nat) (start : Nat) (xs : List Val) : Option (List Val × List Val) :=
  match xs with
  | [] => some ([],[])
  | v::vs => do
    let (s,b) ← adapt owner (path++[start]) v
    let (ss,bs) ← adaptList owner path (start+1) vs
    return (s::ss,b::bs)
termination_by sizeOf xs
decreasing_by all_goals simp_wf; all_goals omega
end

private theorem span_eq (sp : RustAstAdapter.Span) : ParserGroup.span sp.start sp.stop = BuilderRec.spanVal sp := rfl
private theorem scalar_eq (c : Scalar) : Char.ofNat c.val = RustDebugChar.toChar c := by
  rw [← RustDebugChar.toChar_toNat c,Char.ofNat_toNat]

mutual
theorem adapt_exact (e : Expr) (owner : Nat) (path : List Nat) :
    adapt owner path (modelValue e) = some (SizeRec.encode owner path e,encodeFull e) := by
  cases e with
  | empty sp => simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderBuildLeaf.expr]
  | anchorStart sp => simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderBuildLeaf.expr]
  | anchorEnd sp => simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderBuildLeaf.expr]
  | literal c sp => simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderBuildLeaf.expr,BuilderBuildLeaf.literalKind,scalar_eq]
  | charSet set sp => simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderBuildLeaf.expr,BuilderBuildLeaf.charsetKind]
  | concat xs sp =>
    simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderRec.listKind,
      BuilderBuildLeaf.expr,BuilderLeaves.vec,adapt_list_exact xs owner (path++[0,0]) 0]
  | alt xs sp =>
    simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,BuilderRec.listKind,
      BuilderBuildLeaf.expr,BuilderLeaves.vec,adapt_list_exact xs owner (path++[0,0]) 0]
  | «repeat» child lo hi sp =>
    have childExact := adapt_exact child owner (path++[1])
    simp only [modelValue,ParserGroup.expr,span_eq,Expr.span] at childExact
    cases hi <;> simp [modelValue,modelKind,adapt,SizeRec.encode,encodeFull,ParserGroup.expr,Expr.span,span_eq,
      ParserGroup.option,SizeRec.optionWord,childExact]
termination_by sizeOf e
decreasing_by all_goals simp_wf; all_goals omega
theorem adapt_list_exact (xs : List Expr) (owner : Nat) (path : List Nat) (start : Nat) :
    adaptList owner path start (modelValues xs) =
      some (SizeRec.encodeList owner path start xs,encodeFullList xs) := by
  cases xs with
  | nil => simp [modelValues,adaptList,SizeRec.encodeList,encodeFullList]
  | cons e es =>
    rw [modelValues]
    change adaptList owner path start (modelValue e :: modelValues es) = _
    simp [adaptList,SizeRec.encodeList,encodeFullList,adapt_exact e owner (path++[start]),
      adapt_list_exact es owner path (start+1)]
termination_by sizeOf xs
decreasing_by all_goals simp_wf; all_goals omega
end

end RegexRel.OneReader.FrontendValueAdapter
