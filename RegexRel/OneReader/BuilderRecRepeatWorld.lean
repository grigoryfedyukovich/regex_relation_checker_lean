import RegexRel.OneReader.BuilderRecTree
import RegexRel.OneReader.BuilderRecRepeatLowered

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open Decimal (bound readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def range (lo hi : Nat) : Val := .node "Range" [.nat lo,.nat hi]
def optWord : Option Nat → Val
  | none => .node "None" []
  | some n => .node "Some" [.nat n]
def optFrag : Option (Nat × Nat) → Val
  | none => .node "None" []
  | some (entry,exit) => .node "Some" [fragVal entry exit]

/-- The range iterator advances exactly the stored cursor, not a supplied
copy-count schedule. These are the two standard-library services reached by
the actual repeat loops. -/
def repeatWorld (img : Array String) (child : Child) : World :=
  { recWorld img child with
    call := fun name args s => do
      match name,args with
      | "<std::ops::Range<usize> as IntoIterator>::into_iter",[v@(.node "Range" [.nat a,.nat b])] =>
        guard (a < bound ∧ b < bound)
        return (v,s)
      | "<std::ops::Range<usize> as Iterator>::next",[r@(.ref root path)] => do
        let .node "Range" [.nat a,.nat b] ← readRef s r | none
        guard (a < bound ∧ b < bound)
        if a < b then
          let next ← put (range (a+1) b) (s root) path
          return (.node "Some" [.nat a],s.set root next)
        else return (.node "None" [],s)
      | _,_ => (recWorld img child).call name args s }

def repeatFrame (owner tree : Val) (lo : Nat) (hi : Option Nat) : Store :=
  ((buildFrame owner tree).set 3 (.nat lo)).set 4 (optWord hi)

def repeatGate (img : Array String) := gate img && repeatCheck img

def runRepeat (img : Array String) (child : Child) (blockFuel : Nat)
    (owner tree : Val) (lo : Nat) (hi : Option Nat) : Option (Val × Val) := do
  guard (repeatGate img)
  let g ← repeatRead
  let t ← run (repeatWorld img child) g blockFuel 0 (repeatFrame owner tree lo hi)
  return (t 0,t builderOwner)

end RegexRel.OneReader.BuilderRecRepeat
