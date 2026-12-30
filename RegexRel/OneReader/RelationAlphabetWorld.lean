import RegexRel.OneReader.RelationAlphabetCapture

/-! Value-level E3 services for the pinned representative alphabet loop.
The input slice and every Iterator reference resolve their actual owner
positions. CharSet::intervals and contains execute the admitted body.
The expanded vec![D800,E000] Box is explicitly transferred and retired. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture RustIntervals
open RustAstAdapter (CheckedSet)
open RustNfaRepresentatives (sortBoundaries sortedBoundaries representatives)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def blank : Store := fun _ => .released
def root : Nat := 100
def allocation : Nat := 43
def boxType := "std::mem::MaybeUninit<[u32; 2]>"
def backing : Val := .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" [.released,.released]]]
def boxValue (address : Nat) : Val := .node "Box" [.boxPointer boxType address allocation []]
def natVector (xs : List Nat) : Val := .node "Vec" (xs.map .nat)
def labelVector (xs : List (List Interval)) : Val := .node "slice" (xs.map CharSets.charset)
def unit := Val.node "()" []

def readInterval : Val → Option Interval
  | .node "Interval" [.nat lo,.nat hi] => some ⟨lo,hi⟩
  | _ => none

def readCharSet : Val → Option (List Interval)
  | .node "CharSet" [.node "slice" xs] => xs.mapM readInterval
  | _ => none

def readPlain (s : Store) (a : Val) : Option Val := do
  let (none,v) ← receiver s a | none
  return v

def readBorrow (s : Store) (a : Val) : Option Val := do
  let v ← readPlain s a
  match v with
  | .node "CharSet" [_] => return a
  | r@(.ref _ _) =>
    let .node "CharSet" [_] ← readPlain s r | none
    return r
  | _ => none

def intervalRef (img : Array String) (s : Store) (a : Val) : Option Val := do
  let .ref r p := a | none
  let v ← readPlain s a
  let xs ← readCharSet v
  let .ref 20 [0] ← CharSets.runIntervals img blank xs | none
  return .ref r (p++[0])

def contains (img : Array String) (s : Store) (a : Val) (c : Char) : Option Val := do
  let v ← readPlain s a
  let xs ← readCharSet v
  CharSets.runContains img blank xs c

def readNats (xs : List Val) : Option (List Nat) :=
  xs.mapM fun x => match x with | .nat n => some n | _ => none

def iter (a : Val) (i : Nat) : Val := .node "SliceIter" [a,.nat i]

def intoSliceIter (s : Store) (a : Val) : Option (Val × Store) := do
  let .node "slice" _ ← readPlain s a | none
  return (iter a 0,s)

def nextSlice (s : Store) (n : Nat) : Option (Val × Store) := do
  let .node "SliceIter" [a@(.ref r p),.nat i] := s n | none
  let .node "slice" xs ← readPlain s a | none
  if i < xs.length then
    return (.node "Some" [.ref r (p++[i])],s.set n (iter a (i+1)))
  else if i = xs.length then return (.node "None" [],s) else none

def pushNat (s : Store) (n : Nat) : Option (Val × Store) := do
  let .node "Vec" xs := s 2 | none
  guard (decide (n < 2^32))
  return (unit,s.set 2 (.node "Vec" (xs++[.nat n])))

def world (img : Array String) (address : Nat) : World where
  tagNumber | "Some" => 1 | "None" => 0 | _ => 2
  const name := if name = layoutName boxType "ALIGN" then some (.nat 4)
    else if name = layoutName boxType "SIZE" then some (.nat 8) else none
  call name args s := do
    match name,args with
    | "Box::<[u32; 2]>::new_uninit",[] =>
      let .released := s allocation | none
      return (boxValue address,s.set allocation backing)
    | "std::boxed::box_assume_init_into_vec_unsafe::<u32, 2>",[.node "Box" [.boxPointer ty addr r []]] =>
      guard (ty == boxType && addr == address && r == allocation)
      let .node "MaybeUninit" [_,.node "ManuallyDrop" [.node "[]" [.nat a,.nat b]]] := s r | none
      return (natVector [a,b],s.set r .released)
    | "<&[T] as IntoIterator>::into_iter",[a]
    | "<&[Interval] as IntoIterator>::into_iter",[a] => intoSliceIter s a
    | "<std::slice::Iter<'_, T> as Iterator>::next",[.ref 5 []] => nextSlice s 5
    | "<std::slice::Iter<'_, Interval> as Iterator>::next",[.ref 13 []] => nextSlice s 13
    | "<T as Borrow<CharSet>>::borrow",[a] => return (← readBorrow s a,s)
    | "CharSet::intervals",[a] => return (← intervalRef img s a,s)
    | "Vec::<u32>::push",[.ref 2 [],.nat n] => pushNat s n
    | "<Vec<u32> as DerefMut>::deref_mut",[.ref 2 []] => return (.ref 2 [],s)
    | "core::slice::<impl [u32]>::sort_unstable",[.ref 2 []] =>
      let .node "Vec" xs := s 2 | none
      let values ← readNats xs
      return (unit,s.set 2 (natVector (sortBoundaries values)))
    | "Vec::<u32>::dedup",[.ref 2 []] =>
      let .node "Vec" xs := s 2 | none
      let values ← readNats xs
      return (unit,s.set 2 (natVector (RustNormalization.dedupAdjacent (· == ·) values)))
    | _,_ => none

def boundaryGate (img : Array String) : Bool := boundariesBody.check img && CharSets.checkIntervals img

def entry (labels : List (List Interval)) : Store :=
  (blank.set root (labelVector labels)).set 1 (.ref root [])

def loopFuel (labels : List (List Interval)) : Nat :=
  (labels.map (fun xs => 8 + 5*xs.length)).sum

def fuelFor (labels : List (List Interval)) : Nat := 12 + loopFuel labels

def invokeBoundaries (img : Array String) (address : Nat) (labels : List (List Interval)) : Option (Val × Val) := do
  guard (boundaryGate img)
  let code ← compile boundariesCapture.text
  let t ← run (world img address) code (fuelFor labels) 0 (entry labels)
  return (t 0,t allocation)

end RegexRel.OneReader.RelationAlphabet
