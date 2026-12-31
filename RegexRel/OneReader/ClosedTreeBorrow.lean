import RegexRel.OneReader.ClosedBuilderTree
import RegexRel.OneReader.ClosedAnchorTree

/-! The size and NFA entry readers use a private tree view with each boxed
payload linked to its path. The anchor readers use their original relative
Box pointer in a separate checked view. -/
namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ClosedImage ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

mutual
def pinTree (p : List Nat) : Val → Val
  | .node "Box" [child@(.node "Expr" _)] =>
    .node "Box" [.boxPointer "ast::Expr" 8 198 (p++[1]),pinTree (p++[1]) child]
  | .node tag xs => .node tag (pinList p 0 xs)
  | v => v
def pinList (p : List Nat) (i : Nat) : List Val → List Val
  | [] => []
  | v::vs => pinTree (p++[i]) v :: pinList p (i+1) vs
end

theorem pinned_child (p : List Nat) (fields : List Val) :
    pinTree p (.node "Box" [.node "Expr" fields]) =
      .node "Box" [.boxPointer "ast::Expr" 8 198 (p++[1]),pinTree (p++[1]) (.node "Expr" fields)] := by
  rw [pinTree]

theorem pinned_index (p : List Nat) (vs : List Val) (start i : Nat) :
    (pinList p start vs)[i]? = vs[i]?.map (pinTree (p++[start+i])) := by
  induction vs generalizing start i with
  | nil => simp [pinList]
  | cons v vs ih =>
    cases i with
    | zero => simp [pinList]
    | succ i => simp [pinList,ih,Nat.add_assoc,Nat.add_comm 1]

def readsPinnedTree (n : String) := n == "required_states" || n == "Nfa::from_expr"
def readsTree (n : String) := readsPinnedTree n || anchorTreeName n

def withTree (pin img : Array String) (n : String) (f : Frame) : Option Frame := do
  if anchorTreeName n then withAnchorTree pin img n f
  else if readsPinnedTree n then
    let b ← directBody pin img n
    guard (b.locals.all fun l => decide (l.1 < 198))
    let tree ← ClosedCallbacks.readRef f.initial (f.initial 1)
    return {f with initial := (f.initial.set 198 (pinTree [] tree)).set 1 (.ref 198 [])}
  else return f

theorem withTree_code {pin img n f g} (got : withTree pin img n f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish ∧ g.fuel = f.fuel := by
  unfold withTree at got
  split at got
  · exact withAnchorTree_code got
  · split at got
    · simp only [Bind.bind,Option.bind_eq_some_iff] at got
      obtain ⟨_,_,_,_,_,_,eq⟩ := got
      cases Option.some.inj eq
      exact ⟨rfl,rfl,rfl,rfl⟩
    · cases Option.some.inj got
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem withTree_exact {pin img n f g} (caller : readsPinnedTree n = true)
    (got : withTree pin img n f = some g) :
    ∃ b tree, directBody pin img n = some b ∧
      ClosedCallbacks.readRef f.initial (f.initial 1) = some tree ∧
      ClosedCallbacks.readRef g.initial (g.initial 1) = some (pinTree [] tree) ∧
      (∀ i, i ≠ 1 → i ≠ 198 → g.initial i = f.initial i) ∧
      (∀ l ∈ b.locals, l.1 < 198) ∧ 198 < ClosedStack.width b := by
  have anchor : anchorTreeName n = false := by
    simp only [readsPinnedTree,Bool.or_eq_true,beq_iff_eq] at caller
    rcases caller with rfl | rfl <;> rfl
  simp only [withTree,anchor,caller,↓reduceIte] at got
  obtain ⟨b,loaded,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,safe,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨t,read,eq⟩ := Option.bind_eq_some_iff.mp rest
  have space : (b.locals.all fun l => decide (l.1 < 198)) = true := by
    cases h : (b.locals.all fun l => decide (l.1 < 198)) <;> simp [guard,h] at safe ⊢
  cases Option.some.inj eq
  refine ⟨b,t,loaded,read,?_,fun i a c => by simp [Store.set,a,c],
    fun l hl => of_decide_eq_true (List.all_eq_true.mp space _ hl),
    Nat.lt_trans (by decide : 198 < 200) (ClosedStack.cast_private b)⟩
  rfl

def prepared (pin img : Array String) (n : String) (f : Frame) : Option Frame :=
  ((withStatic pin img n f).bind (withTree pin img n)).bind (withBuilderView pin img n)

theorem prepared_small {pin img n f}
    (static : staticOwner n = none) (tree : readsTree n = false) (builder : builderAdaptName n = false) :
    prepared pin img n f = some f := by
  obtain ⟨pinned,anchor⟩ := Bool.or_eq_false_iff.mp tree
  simp [prepared,withStatic,static,withTree,pinned,anchor,withBuilderView_identity builder]

theorem prepared_code {pin img n f g} (got : prepared pin img n f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish := by
  obtain ⟨tree,initial,view⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨mid,s,t⟩ := Option.bind_eq_some_iff.mp initial
  have hs := withStatic_code s
  have ht := withTree_code t
  have hv := withBuilderView_code view
  exact ⟨hv.1.trans (ht.1.trans hs.1), hv.2.1.trans (ht.2.1.trans hs.2.1),
    hv.2.2.1.trans (ht.2.2.1.trans hs.2.2)⟩

end RegexRel.OneReader.ClosedRegistry
