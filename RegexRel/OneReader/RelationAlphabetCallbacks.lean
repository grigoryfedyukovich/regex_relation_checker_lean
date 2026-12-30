import RegexRel.OneReader.RelationAlphabetWorld

/-! The two first-party representative_chars filters are executed from their
pinned bodies. Standard Iterator::any reads the actual slice and drives the
checked inner callback until the first true, with no membership result supplied. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture RustIntervals
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def charRoot : Nat := 101
def closureRoot : Nat := 102
def charClosure := "{closure@src/charset.rs:316:38: 316:43}"
def setsClosure := "{closure@src/charset.rs:316:17: 316:21}"
def readLabels : Val → Option (List (List Interval))
  | .node "slice" vs => vs.mapM readCharSet
  | _ => none

def innerWorld (img : Array String) : World :=
  let base := world img 4
  { base with call := fun name args s =>
    if name = "CharSet::contains" then
      match args with
      | [a,.char c] => (contains img s a c).map (·,s)
      | _ => none
    else base.call name args s }

def innerFrame (xs : List Interval) (c : Char) : Store :=
  ((((blank.set root (CharSets.charset xs)).set charRoot (.char c)).set closureRoot
    (.node charClosure [.ref charRoot []])).set 1 (.ref closureRoot [])).set 2 (.ref root [])

def invokeInner (img : Array String) (xs : List Interval) (c : Char) : Option Val :=
  containsBody.invoke img (innerWorld img) (innerFrame xs c)

/-- Rebase each borrowed label onto a local owner for the checked callback.
The input values come from the live slice, and the return retains how many
iterator elements were actually consumed. -/
def anyWalk (img : Array String) (c : Char) : List (List Interval) → Option (Bool × Nat)
  | [] => some (false,0)
  | xs::rest => do
    let .bool b ← invokeInner img xs c | none
    if b then return (true,1)
    else
      let (found,n) ← anyWalk img c rest
      return (found,n+1)

def outerWorld (img : Array String) : World :=
  let base := world img 4
  { base with call := fun name args s => do
    match name,args with
    | "core::slice::<impl [T]>::iter",[a] => intoSliceIter s a
    | "<std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>",
      [.ref n [],.node tag [a]] =>
      guard (tag == charClosure)
      let .node "SliceIter" [ref_,.nat i] := s n | none
      let labels ← readLabels (← readPlain s ref_)
      guard (decide (i ≤ labels.length))
      let .char c ← readPlain s a | none
      let (found,count) ← anyWalk img c (labels.drop i)
      return (.bool found,s.set n (iter ref_ (i+count)))
    | _,_ => base.call name args s }

def outerFrame (labels : List (List Interval)) (c : Char) : Store :=
  ((((blank.set root (labelVector labels)).set charRoot (.char c)).set closureRoot
    (.node setsClosure [.ref root []])).set 1 (.ref closureRoot [])).set 2 (.ref charRoot [])

def invokeOuter (img : Array String) (labels : List (List Interval)) (c : Char) : Option Val :=
  filterBody.invoke img (outerWorld img) (outerFrame labels c)

def callbackGate (img : Array String) : Bool :=
  containsBody.check img && filterBody.check img && CharSets.checkContains img

end RegexRel.OneReader.RelationAlphabet
