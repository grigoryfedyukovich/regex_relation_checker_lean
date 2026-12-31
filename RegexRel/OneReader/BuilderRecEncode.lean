import RegexRel.OneReader.BuilderRecModelLists

namespace RegexRel.OneReader.BuilderRec
open BuilderBuildLeaf BuilderLeaves RustAstAdapter

def spanVal (s : Span) : Val := FrontendErrors.span s.start s.stop

mutual
  /-- Concrete first-party value layout for recursively carried expressions. The
  Repeat payload is unused here; that arm remains outside ListTree. -/
  def encode : Expr → Val
    | .empty s => expr (.node "Empty" []) (spanVal s)
    | .anchorStart s => expr (.node "AnchorStart" []) (spanVal s)
    | .anchorEnd s => expr (.node "AnchorEnd" []) (spanVal s)
    | .literal x s => expr (literalKind (RustDebugChar.toChar x)) (spanVal s)
    | .charSet x s => expr (charsetKind x) (spanVal s)
    | .concat xs s => listKind "Concat" (encodeList xs) (spanVal s)
    | .alt xs s => listKind "Alt" (encodeList xs) (spanVal s)
    | .repeat _ _ _ s => expr (.node "Repeat" []) (spanVal s)
    termination_by e => sizeOf e
    decreasing_by all_goals simp_wf; all_goals omega
  def encodeList : List Expr → List Val
    | [] => []
    | x::xs => encode x :: encodeList xs
    termination_by es => sizeOf es
    decreasing_by all_goals simp_wf; all_goals omega
end

theorem encodeList_map (xs : List Expr) : encodeList xs = xs.map encode := by
  induction xs with
  | nil => simp [encodeList]
  | cons x xs ih => simp [encodeList,ih]

/-- The bound is on each body, not on the total number of recursive calls.
The latter is determined by the current syntax depth and the actual iterator.
The Repeat constructor is intentionally absent until its checked proof is linked. -/
inductive ListTree (B : Nat) : Expr → Prop
  | empty (s) (fuel : 9 ≤ B) : ListTree B (.empty s)
  | anchorStart (s) (fuel : 9 ≤ B) : ListTree B (.anchorStart s)
  | anchorEnd (s) (fuel : 9 ≤ B) : ListTree B (.anchorEnd s)
  | literal (x s) (fuel : 9 ≤ B) : ListTree B (.literal x s)
  | charSet (x s) (fuel : 9 ≤ B) : ListTree B (.charSet x s)
  | concat (xs s) (fuel : 5*xs.length+7 ≤ B)
      (children : ∀ e ∈ xs, ListTree B e) : ListTree B (.concat xs s)
  | alt (xs s) (fuel : 5*xs.length+9 ≤ B)
      (children : ∀ e ∈ xs, ListTree B e) : ListTree B (.alt xs s)

end RegexRel.OneReader.BuilderRec
