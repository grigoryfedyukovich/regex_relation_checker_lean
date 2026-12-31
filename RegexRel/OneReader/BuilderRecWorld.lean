import RegexRel.OneReader.BuilderBuildCharsetFacts

/-! Value-memory execution of recursive list arms. A child call reads the
currently selected expression value at the actual iterator-produced path and
re-enters a separate owned builder frame. Its local store writes are discarded;
only the updated builder owner and fragment are returned. The recursion fuel
and each body block budget are explicit, independent bounds. -/
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open Decimal (readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
abbrev Child := Val → Val → Option (Val × Val)

def tagNumber (s : String) :=
  if s = "Some" then 1 else if s = "None" then 0 else kindTag s

def iterVal (r : Val) (i : Nat) : Val := .node "Iter" [r,.nat i]
def listRef : Val := .ref exprOwner [0,0]

def recWorld (img : Array String) (build : Child) : World :=
  { BuilderBuildLeaf.world img with
    tagNumber := tagNumber
    call := fun name args s => do
      match name,args with
      | "<Vec<Expr> as Deref>::deref",[r] => do
        let .node "slice" _ ← readRef s r | none
        return (r,s)
      | "core::slice::<impl [Expr]>::iter",[r]
      | "<&Vec<Expr> as IntoIterator>::into_iter",[r] => do
        let .node "slice" _ ← readRef s r | none
        return (iterVal r 0,s)
      | "<std::slice::Iter<'_, Expr> as IntoIterator>::into_iter",[i@(.node "Iter" _)] =>
        return (i,s)
      | "<std::slice::Iter<'_, Expr> as Iterator>::next",[r@(.ref root path)] => do
        let .node "Iter" [.ref r2 p2,.nat j] ← readRef s r | none
        let .node "slice" values ← sub (s r2) p2 | none
        if j < values.length then
          let updated ← put (iterVal (.ref r2 p2) (j+1)) (s root) path
          return (.node "Some" [.ref r2 (p2++[j])],s.set root updated)
        else return (.node "None" [],s)
      | "nfa::Builder::build",[.ref root [],r] => do
        guard (root = builderOwner)
        let expr ← readRef s r
        let (out,next) ← build (s root) expr
        return (out,s.set root next)
      | _,_ => (BuilderBuildLeaf.world img).call name args s }

def listKind (tag : String) (children : List Val) (sp : Val) : Val :=
  expr (.node tag [vec children]) sp

def runBody (img : Array String) (child : Child) (blockFuel : Nat) (owner tree : Val) : Option (Val × Val) := do
  guard (gate img)
  let g ← buildRead
  let t ← run (recWorld img child) g blockFuel 0 (buildFrame owner tree)
  return (t 0,t builderOwner)

/-- Recursive execution is through the whole lowered body at every node. -/
def runTree (img : Array String) (blockFuel : Nat) : Nat → Child
  | 0 => fun _ _ => none
  | n+1 => runBody img (runTree img blockFuel n) blockFuel

def altTail (img : Array String) (child : Child) (entry exit : Nat) :
    Val → List Val → Option Val
  | owner,[] => some owner
  | owner,x::xs => do
      let (.node "Fragment" [.nat begin,.nat final],after) ← child owner x | none
      let enter ← runEpsilon img after entry begin
      let leave ← runEpsilon img enter final exit
      altTail img child entry exit leave xs

/-- Direct sequential specification, using actual child values and compiled
epsilon/state calls, not a supplied caller result or a block schedule. -/
def altSpec (img : Array String) (child : Child) (owner : Val) (xs : List Val) : Option (Val × Val) := do
  let (.nat entry,one) ← runState img owner | none
  let (.nat exit,two) ← runState img one | none
  let final ← altTail img child entry exit two xs
  return (fragVal entry exit,final)

def concatTail (img : Array String) (child : Child) (entry : Nat) :
    Nat → Val → List Val → Option (Val × Val)
  | exit,owner,[] => some (fragVal entry exit,owner)
  | exit,owner,x::xs => do
      let (.node "Fragment" [.nat begin,.nat final],after) ← child owner x | none
      let linked ← runEpsilon img after exit begin
      concatTail img child entry final linked xs

def concatSpec (img : Array String) (child : Child) (owner : Val) (xs : List Val) : Option (Val × Val) :=
  match xs with
  | [] => runEmpty img owner
  | x::xs => do
      let (.node "Fragment" [.nat entry,.nat exit],one) ← child owner x | none
      concatTail img child entry exit one xs

end RegexRel.OneReader.BuilderRec
