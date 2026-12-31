import RegexRel.OneReader.ClosedMarshalling

/-! The older Builder runs copy each argument tree into the callee. At a
Repeat node they use the box pointer relative to that callee's root. A tree
borrowed from the entry frame instead has absolute paths into that frame:
different nested boxes cannot all be related to the single relative pointer
of the older run. Refresh the logical pointer in a private read-only view of
the selected expression. The view keeps the payload and retains its Rust
alignment token. The mutable Builder reference and all caller slots are
unchanged. Only the two recursive consumers need this view. -/
namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ClosedImage ValueMemory
set_option maxRecDepth 12000

def treeSlot : Nat := 198

mutual
def scopeTree (root : Nat) : Val → Val
  | .node "Box" [child@(.node "Expr" _)]
  | .node "Box" [.boxPointer "ast::Expr" 8 _ _, child@(.node "Expr" _)] =>
      .node "Box" [.boxPointer "ast::Expr" 8 root [0,0,1], scopeTree root child]
  | .node tag xs => .node tag (scopeTreeList root xs)
  | v => v
def scopeTreeList (root : Nat) : List Val → List Val
  | [] => []
  | x::xs => scopeTree root x :: scopeTreeList root xs
end

def builderTreeName (name : String) : Bool :=
  name == "nfa::Builder::build" || name == "nfa::Builder::repeat"

def withBuilderTree (pin img : Array String) (name : String) (f : Frame) : Option Frame := do
  if builderTreeName name then
    let body ← directBody pin img name
    guard (body.locals.all fun l => decide (l.1 < treeSlot))
    let tree ← ClosedCallbacks.readRef f.initial (f.initial 2)
    return { f with initial := (f.initial.set treeSlot (scopeTree treeSlot tree)).set 2 (.ref treeSlot []) }
  else return f

theorem withBuilderTree_code {pin img name f g} (success : withBuilderTree pin img name f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish ∧ g.fuel = f.fuel := by
  unfold withBuilderTree at success
  split at success
  · simp only [Bind.bind,Option.bind_eq_some_iff] at success
    obtain ⟨_,_,_,_,_,_,eq⟩ := success
    cases Option.some.inj eq
    exact ⟨rfl,rfl,rfl,rfl⟩
  · cases Option.some.inj success
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem withBuilderTree_exact {pin img name f g} (builder : builderTreeName name = true)
    (success : withBuilderTree pin img name f = some g) :
    ∃ body tree, directBody pin img name = some body ∧
      ClosedCallbacks.readRef f.initial (f.initial 2) = some tree ∧
      g.initial = (f.initial.set treeSlot (scopeTree treeSlot tree)).set 2 (.ref treeSlot []) ∧
      (∀ l ∈ body.locals, l.1 < treeSlot) ∧ treeSlot < ClosedStack.width body := by
  simp only [withBuilderTree,builder,↓reduceIte,Bind.bind,Option.bind_eq_some_iff] at success
  obtain ⟨body,loaded,_,safe,tree,read,eq⟩ := success
  have space : (body.locals.all fun l => decide (l.1 < treeSlot)) = true := by
    cases h : (body.locals.all fun l => decide (l.1 < treeSlot)) <;> simp [guard,h] at safe ⊢
  cases Option.some.inj eq
  exact ⟨body,tree,loaded,read,rfl,fun l member => of_decide_eq_true (List.all_eq_true.mp space _ member),
    Nat.lt_trans (by decide : treeSlot < 200) (ClosedStack.cast_private body)⟩

-- These captures return unit without assigning the zero-sized return place.
def builderUnitName (name : String) : Bool :=
  name == "nfa::Builder::epsilon" || name == "nfa::Builder::transition" || name == "CharSet::push_merged"

def builderAdaptName (name : String) : Bool := builderTreeName name || builderUnitName name

def unitReturn (body : Body) : Bool :=
  body.capture.signature.endsWith ") -> () {" && body.locals.lookup 0 == some "()"

def withBuilderUnit (pin img : Array String) (name : String) (f : Frame) : Option Frame := do
  if builderUnitName name then
    let body ← directBody pin img name
    guard (unitReturn body)
    return { f with initial := f.initial.set 0 (.node "()" []) }
  else return f

theorem withBuilderUnit_code {pin img name f g} (success : withBuilderUnit pin img name f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish ∧ g.fuel = f.fuel := by
  unfold withBuilderUnit at success
  split at success
  · simp only [Bind.bind,Option.bind_eq_some_iff] at success
    obtain ⟨_,_,_,_,eq⟩ := success
    cases Option.some.inj eq
    exact ⟨rfl,rfl,rfl,rfl⟩
  · cases Option.some.inj success
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem withBuilderUnit_exact {pin img name f g} (builder : builderUnitName name = true)
    (success : withBuilderUnit pin img name f = some g) :
    ∃ body, directBody pin img name = some body ∧
      body.capture.signature.endsWith ") -> () {" = true ∧ body.locals.lookup 0 = some "()" ∧
      g.initial = f.initial.set 0 (.node "()" []) := by
  simp only [withBuilderUnit,builder,↓reduceIte,Bind.bind,Option.bind_eq_some_iff] at success
  obtain ⟨body,loaded,_,safe,eq⟩ := success
  have typed : unitReturn body = true := by
    cases h : unitReturn body <;> simp [guard,h] at safe ⊢
  simp only [unitReturn,Bool.and_eq_true,beq_iff_eq] at typed
  cases Option.some.inj eq
  exact ⟨body,loaded,typed.1,typed.2,rfl⟩

def withBuilderView (pin img : Array String) (name : String) (f : Frame) : Option Frame :=
  (withBuilderTree pin img name f).bind (withBuilderUnit pin img name)

theorem withBuilderView_identity {pin img name f} (off : builderAdaptName name = false) :
    withBuilderView pin img name f = some f := by
  simp only [builderAdaptName,Bool.or_eq_false_iff] at off
  simp [withBuilderView,withBuilderTree,withBuilderUnit,off]

theorem withBuilderView_code {pin img name f g} (success : withBuilderView pin img name f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish ∧ g.fuel = f.fuel := by
  obtain ⟨mid,tree,unit⟩ := Option.bind_eq_some_iff.mp success
  have ht := withBuilderTree_code tree
  have hu := withBuilderUnit_code unit
  exact ⟨hu.1.trans ht.1,hu.2.1.trans ht.2.1,hu.2.2.1.trans ht.2.2.1,hu.2.2.2.trans ht.2.2.2⟩

end RegexRel.OneReader.ClosedRegistry
