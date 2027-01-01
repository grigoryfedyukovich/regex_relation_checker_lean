import RegexRel.OneReader.RelationSearchGraph
import RegexRel.OneReader.RelationReconstructExact

/-! Shared E3 value-level container operations for the two pinned BFS
bodies. All first-party key callbacks execute their pinned code. The
initial Box address/size/alignment is a named E3 receipt, not a proved
native allocation. Allocation of other containers is not yet metered. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustSearchStorage (Node)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def unit : Val := .node "()" []
def queue (ids : List Nat) : Val := .node "Queue" (ids.map Val.nat)
def visited (q : Query) (ks : List (Key q)) : Val :=
  .node "HashSet" (ks.map (RelationKeys.encode q))
def nodes (q : Query) (st : RustSearchStorage.Store q) : Val :=
  RelationReconstruct.nodesVal (RelationKeys.encode q) st

def nodeType : Query → String
  | .single _ => "analysis::SearchNode<SubsetKey>"
  | .product _ _ _ => "analysis::SearchNode<analysis::ProductKey>"
def keyType : Query → String
  | .single _ => "SubsetKey"
  | .product _ _ _ => "analysis::ProductKey"
def pointee : Query → String
  | .single _ => "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>"
  | .product _ _ _ => "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>"

def writeRef (s : Store) (r v : Val) : Option Store := do
  let .ref root path := r | none
  let value ← put v (s root) path
  return s.set root value

def indexRef (s : Store) (r : Val) (i : Nat) : Option Val := do
  let .ref root path := r | none
  let .node "slice" xs ← deref s r | none
  let _ ← xs[i]?
  return .ref root (path ++ [i])

def pushSlice (s : Store) (r v : Val) : Option Store := do
  let .node "slice" xs ← deref s r | none
  writeRef s r (.node "slice" (xs ++ [v]))

def popQueue (s : Store) (r : Val) : Option (Val × Store) := do
  let .node "Queue" xs ← deref s r | none
  match xs with
  | [] => return (.node "None" [],s)
  | .nat id :: rest =>
    return (.node "Some" [.nat id],← writeRef s r (.node "Queue" rest))
  | _ => none

def pushQueue (s : Store) (r : Val) (id : Nat) : Option Store := do
  let .node "Queue" xs ← deref s r | none
  writeRef s r (.node "Queue" (xs ++ [.nat id]))

def insertKey (img : Array String) (q : Query) (s : Store) (r v : Val) : Option (Val × Store) := do
  let .node "HashSet" ks ← deref s r | none
  let (added,after) ← RelationKeys.insert img q v ks
  let t ← if added then writeRef s r (.node "HashSet" after) else some s
  return (.bool added,t)

structure BoxReceipt where
  alignment : Nat
  size : Nat
  address : Nat

def boxSlot : Nat := 503
def boxValue (q : Query) (b : BoxReceipt) : Val :=
  .node "Box" [.boxPointer (pointee q) b.address boxSlot []]
def backing : Val := .node "MaybeUninit" [.released,.node "ManuallyDrop" [.released]]

def newBox (q : Query) (receipt : Option BoxReceipt) (s : Store) : Option (Val × Store) := do
  let b ← receipt
  let .released := s boxSlot | none
  return (boxValue q b,s.set boxSlot backing)

def finishBox (q : Query) (receipt : Option BoxReceipt) (s : Store) (raw : Val) :
    Option (Val × Store) := do
  let b ← receipt
  let .node "Box" [.boxPointer ty addr slot path] := raw | none
  guard (ty = pointee q ∧ addr = b.address ∧ slot = boxSlot ∧ path = [])
  let .node "[]" [n] ← sub (s slot) [1,0] | none
  return (.node "slice" [n],s.set slot .released)

def cloneCall (img : Array String) (q : Query) (s : Store) (r : Val) : Option Val := do
  let v ← deref s r
  RelationKeys.clone img q v

/-- The same reconstruction body for both monomorphized callees; the
actual raw node vector is read at its passed path. Fuel is only an
interpreter bound and does not supply a reconstruct result. -/
def rawReconstructFrame (v : Val) (id : Nat) : Store
  | 1 => .ref 17 []
  | 2 => .nat id
  | 17 => v
  | _ => .released

def reconstructRaw (img : Array String) (s : Store) (r : Val) (id fuel : Nat) : Option Val :=
  if RelationReconstruct.body.check img then
    (deref s r).bind fun v =>
      (compile RelationReconstruct.capture.text).bind fun code =>
        (run RelationReconstruct.world code fuel 0 (rawReconstructFrame v id)).map (· 0)
  else none

end RegexRel.OneReader.RelationSearch
