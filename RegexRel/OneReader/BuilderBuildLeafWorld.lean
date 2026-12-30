import RegexRel.OneReader.BuilderBuildLowered
import RegexRel.OneReader.BuilderLeavesWorld
import RegexRel.OneReader.EscapeLiteralAdjacent

/-! This executable runs the complete captured Builder::build body on the
leaf expression arms. Recursive Concat, Alt and Repeat services are refused
by this world; those rows remain open until their own recursive simulation.
No leaf result or scheduling is supplied as a premise to the caller. -/
namespace RegexRel.OneReader.BuilderBuildLeaf
open BuilderBuildCapture
open RustNfaArena
open BuilderLeaves
open Decimal (readRef)
set_option maxRecDepth 20000

def exprOwner : Nat := 181
def exprRef : Val := .ref exprOwner []
def kindTag : String → Nat
  | "Empty" => 0
  | "Literal" => 1
  | "CharSet" => 2
  | "Concat" => 3
  | "Alt" => 4
  | "Repeat" => 5
  | "AnchorStart" => 6
  | "AnchorEnd" => 7
  | _ => 8

def world (img : Array String) : World := { emptyWorld img with
  tagNumber := kindTag
  call := fun name args s => do
    match name,args with
    | "nfa::Builder::empty",[.ref root []] =>
      guard (root = builderOwner)
      let (out,next) ← runEmpty img (s root)
      return (out,s.set root next)
    | "CharSet::singleton",[.char c] =>
      return (← EscapeLiteral.ConstructorWorld.runSingleton img c,s)
    | "<CharSet as Clone>::clone",[r] =>
      let v ← readRef s r
      let (out,_) ← EscapeLiteral.Adjacent.runClone img v
      return (out,s)
    | "nfa::Builder::transition",[.ref root [],.nat source,.nat target,label] =>
      guard (root = builderOwner)
      let (next,_) ← runTransition img (s root) source target label
      return (unit,s.set root next)
    | _,_ => (emptyWorld img).call name args s }

def gate (img : Array String) :=
  buildCheck img && emptyGate img && transitionGate img &&
    EscapeLiteralCode.singletonCheck img && EscapeLiteralCode.intervalNewCheck img &&
    EscapeLiteral.Adjacent.charsetCloneGate img

def expr (kind sp : Val) := Val.node "Expr" [kind,sp]
def buildFrame (owner tree : Val) := ((frame owner).set exprOwner tree).set 2 exprRef

def runLeaf (img : Array String) (owner tree : Val) : Option (Val × Val) := do
  guard (gate img)
  let g ← buildRead
  let t ← run (world img) g 9 0 (buildFrame owner tree)
  return (t 0,t builderOwner)

end RegexRel.OneReader.BuilderBuildLeaf
