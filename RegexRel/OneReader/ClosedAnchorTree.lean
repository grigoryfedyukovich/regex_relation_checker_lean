import RegexRel.OneReader.ClosedMarshalling

/-! The anchor checks only read constructor tags, child vectors and
spans. Their copied tree uses the same relative logical Box pointer in
each recursive frame. The immutable backing and the argument reference
stay in the current frame. -/
namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ClosedImage ValueMemory
set_option maxRecDepth 16000

abbrev anchorSlot := 40

def anchorTreeName (n : String) : Bool := n == "validate_anchors" || n == "reject_nested_anchor"

mutual
  def anchorTree : Val → Val
    | .node "Expr" [.node "Literal" [_],sp] => .node "Expr" [.node "Literal" [],sp]
    | .node "Expr" [.node "CharSet" [_],sp] => .node "Expr" [.node "CharSet" [],sp]
    | .node "Expr" [.node "Concat" [.node "slice" xs],sp] =>
      .node "Expr" [.node "Concat" [.node "slice" (anchorTreeList xs)],sp]
    | .node "Expr" [.node "Alt" [.node "slice" xs],sp] =>
      .node "Expr" [.node "Alt" [.node "slice" (anchorTreeList xs)],sp]
    | .node "Expr" [.node "Repeat" [.node "Box" [child],lo,hi],sp] =>
      .node "Expr" [.node "Repeat" [.node "Box" [.boxPointer "ast::Expr" 8 anchorSlot [0,0,1],anchorTree child],lo,hi],sp]
    | v => v
  def anchorTreeList : List Val → List Val
    | [] => []
    | v::vs => anchorTree v :: anchorTreeList vs
end

def anchorView (name : String) (tree : Val) : Val :=
  if name = "validate_anchors" then anchorTree tree else tree

def withAnchorTree (pin img : Array String) (n : String) (f : Frame) : Option Frame := do
  let b ← directBody pin img n
  guard (b.locals.all fun l => decide (l.1 < anchorSlot))
  let borrowed ← ClosedCallbacks.readRef f.initial (f.initial 1)
  let tree ← ClosedStack.pop (ClosedStack.width b) borrowed
  return {f with initial := (f.initial.set anchorSlot (anchorView n tree)).set 1 (.ref anchorSlot [])}

theorem withAnchorTree_code {pin img n f g} (got : withAnchorTree pin img n f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish ∧ g.fuel = f.fuel := by
  simp only [withAnchorTree,Bind.bind,Option.bind_eq_some_iff] at got
  obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := got
  cases Option.some.inj eq
  exact ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.OneReader.ClosedRegistry
