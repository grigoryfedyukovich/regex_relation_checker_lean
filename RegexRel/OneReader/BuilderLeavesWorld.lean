import RegexRel.OneReader.BuilderLeavesCode
import RegexRel.OneReader.EscapeLiteralEscapeCalls
import RegexRel.RustNfaBuilderPrimitives

/-! Value-memory execution of the pinned builder leaf bodies. Vector push is
the successful E3 service on a resolved live reference and records the
updated vector. Allocation denial and machine-layout provenance are not
claimed by these lemmas; the resource-model bridge has explicit room/word
premises. All first-party calls run their own captured MIR body. -/
namespace RegexRel.OneReader.BuilderLeaves
open BuilderLeavesCode
open RustNfaArena
open Decimal (blank readRef bound)
open EscapeLiteral
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def unit : Val := .node "()" []
def vec (xs : List Val) : Val := .node "slice" xs
def edgeVal (e : Transition) : Val := .node "Transition" [CharSets.charset e.label.val,.nat e.target]
def stateVal (s : State) : Val := .node "State" [vec (s.epsilon.map Val.nat),vec (s.transitions.map edgeVal)]
def arenaVal (a : Arena) : Val := vec (a.map stateVal)
def builderVal (a : Arena) : Val := .node "Builder" [arenaVal a]
def fragVal (start stop : Nat) : Val := .node "Fragment" [.nat start,.nat stop]
def builderOwner : Nat := 180
def builderRef : Val := .ref builderOwner []
def frame (owner : Val) : Store :=
  (((blank.set 0 unit).set builderOwner owner).set 1 builderRef)

def pushVec (s : Store) (r v : Val) : Option (Val × Store) := do
  let .ref owner path := r | none
  let .node "slice" xs ← sub (s owner) path | none
  guard (xs.length+1 < bound)
  let new ← put (vec (xs++[v])) (s owner) path
  return (unit,s.set owner new)

def indexMut (s : Store) (r : Val) (i : Nat) : Option (Val × Store) := do
  let .ref owner path := r | none
  let .node "slice" xs ← sub (s owner) path | none
  guard (i < bound)
  let _ ← xs[i]?
  return (.ref owner (path++[i]),s)

def defaultWorld : World := ⟨fun _ => 0,fun _ => none,fun n args s =>
  match n,args with
  | "<Vec<usize> as Default>::default",[] | "<Vec<Transition> as Default>::default",[] =>
    some (vec [],s)
  | _,_ => none⟩

def runDefault (img : Array String) : Option Val := do
  guard (stateDefaultCheck img)
  let g ← stateDefaultRead
  let t ← run defaultWorld g 3 0 blank
  return t 0

def basicWorld (img : Array String) : World := { defaultWorld with call := fun n args s => do
  match n,args with
  | "<State as Default>::default",[] => return (← runDefault img,s)
  | "Vec::<State>::len",[r] =>
    let .node "slice" xs ← readRef s r | none
    guard (xs.length < bound)
    return (.nat xs.length,s)
  | "Vec::<State>::push",[r,v]
  | "Vec::<usize>::push",[r,v]
  | "Vec::<Transition>::push",[r,v] => pushVec s r v
  | "<Vec<State> as IndexMut<usize>>::index_mut",[r,.nat i] => indexMut s r i
  | "CharSet::is_empty",[r] =>
    let xs ← decodeCharset (← readRef s r)
    return (← CharSets.runIsEmpty img blank xs,s)
  | "@drop",[.ref ..,.node "CharSet" [.node "slice" _]] => return (unit,s)
  | _,_ => defaultWorld.call n args s }

def stateGate (img : Array String) := builderStateCheck img && stateDefaultCheck img
def epsilonGate (img : Array String) := builderEpsilonCheck img
def transitionGate (img : Array String) := builderTransitionCheck img && CharSets.checkIsEmpty img

def runState (img : Array String) (owner : Val) : Option (Val × Val) := do
  guard (stateGate img)
  let g ← builderStateRead
  let t ← run (basicWorld img) g 4 0 (frame owner)
  return (t 0,t builderOwner)

def edgeFrame (owner : Val) (source target : Nat) : Store :=
  ((frame owner).set 2 (.nat source)).set 3 (.nat target)

def runEpsilon (img : Array String) (owner : Val) (source target : Nat) : Option Val := do
  guard (epsilonGate img)
  let g ← builderEpsilonRead
  let t ← run (basicWorld img) g 3 0 (edgeFrame owner source target)
  return t builderOwner

def runTransition (img : Array String) (owner : Val) (source target : Nat) (label : Val) : Option (Val × Val) := do
  guard (transitionGate img)
  let g ← builderTransitionRead
  let t ← run (basicWorld img) g 7 0 ((edgeFrame owner source target).set 4 label)
  return (t builderOwner,t 4)

def emptyWorld (img : Array String) : World := { basicWorld img with call := fun n args s => do
  match n,args with
  | "nfa::Builder::state",[.ref root []] =>
    guard (root = builderOwner)
    let (out,next) ← runState img (s root)
    return (out,s.set root next)
  | "nfa::Builder::epsilon",[.ref root [],.nat source,.nat target] =>
    guard (root = builderOwner)
    let next ← runEpsilon img (s root) source target
    return (unit,s.set root next)
  | _,_ => (basicWorld img).call n args s }

def emptyGate (img : Array String) := builderEmptyCheck img && stateGate img && epsilonGate img

def runEmpty (img : Array String) (owner : Val) : Option (Val × Val) := do
  guard (emptyGate img)
  let g ← builderEmptyRead
  let t ← run (emptyWorld img) g 4 0 (frame owner)
  return (t 0,t builderOwner)

end RegexRel.OneReader.BuilderLeaves
