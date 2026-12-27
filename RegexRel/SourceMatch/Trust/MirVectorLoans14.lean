module

public import RegexRel.SourceMatch.Trust.MirEffect14

/-! Logical vector/iterator ownership operations used by the interval
normalizer. The iterator stores its unread suffix; the output vector is
represented in reverse, so last_mut addresses its head. All reference
operations use the live owner/token model, never separately supplied
item values. Allocation, sorting internals and the native Vec layout
remain external standard-library contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirVectorLoans14

open MirBorrow14 (Cell Ref Kind active read write push handle release borrow replace)
open MirEffect14 (reborrowExclusive)

def pulled (c : Cell (List α)) (xs : List α) : Cell (List α) :=
  {c with contents := some xs.tail,next := c.next+2}

/-- Iterator::next borrows the live iterator and reborrows its mutable
    reference for the primitive call. Its Option result is the actual
    head of the suffix; the authoritative suffix is advanced. -/
def nextItem (c : Cell (List α)) : Option (Cell (List α) × Option α) := do
  let (parent,opened) ← borrow c .exclusive
  let (child,locked) ← reborrowExclusive opened parent
  let xs ← read locked child
  let advanced ← write locked child xs.tail
  let returned ← release advanced child
  let after ← release returned parent
  return (after,xs.head?)

theorem next_exact (c : Cell (List α)) (xs : List α)
    (free : c.loans = []) (contents : c.contents = some xs) :
    nextItem c = some (pulled c xs,xs.head?) := by
  simp [nextItem,borrow,reborrowExclusive,MirBorrow14.read,write,release,active,push,handle,
    free,contents,pulled,Nat.add_assoc]

structure Last (α : Type) where
  parent : Ref
  child : Ref
  cell : Cell (List α)
  result : Option Ref

def parentOf (c : Cell (List α)) : Ref := handle c .exclusive
def childOf (c : Cell (List α)) : Ref := handle (push c .exclusive) .exclusive

def lastOpen (c : Cell (List α)) : Option (Last α) := do
  let (parent,opened) ← borrow c .exclusive
  let (child,locked) ← reborrowExclusive opened parent
  let xs ← read locked child
  return ⟨parent,child,locked,if xs.isEmpty then none else some child⟩

def openedLast (c : Cell (List α)) (xs : List α) : Last α :=
  ⟨parentOf c,childOf c,push (push c .exclusive) .exclusive,
    if xs.isEmpty then none else some (childOf c)⟩

theorem last_exact (c : Cell (List α)) (xs : List α)
    (free : c.loans = []) (contents : c.contents = some xs) :
    lastOpen c = some (openedLast c xs) := by
  simp [lastOpen,borrow,reborrowExclusive,MirBorrow14.read,active,push,handle,free,contents,
    openedLast,parentOf,childOf]

/-- Reading and writing the last field require the actual reference returned
    by last_mut and the still-live child, not the parent's suspended handle. -/
def readLast (lease : Last α) (r : Ref) : Option α := do
  if lease.result != some r then none else
    let xs ← read lease.cell r
    xs.head?

def writeLast (lease : Last α) (r : Ref) (v : α) : Option (Last α) := do
  if lease.result != some r then none else
    let _::xs ← read lease.cell r | none
    let after ← write lease.cell r (v::xs)
    return {lease with cell := after}

def closeLast (lease : Last α) : Option (Cell (List α)) := do
  let returned ← release lease.cell lease.child
  release returned lease.parent

def closed (c : Cell (List α)) (xs : List α) : Cell (List α) :=
  {c with next := c.next+2,contents := some xs}

theorem last_read_exact (c : Cell (List α)) (x : α) (xs : List α)
    (contents : c.contents = some (x::xs)) :
    readLast (openedLast c (x::xs)) (childOf c) = some x := by
  simp [readLast,openedLast,childOf,MirBorrow14.read,active,handle,push,contents]

theorem last_wrong_ref (c : Cell (List α)) (x : α) (xs : List α) :
    readLast (openedLast c (x::xs)) (parentOf c) = none := by
  have different : childOf c ≠ parentOf c := by
    intro same
    have tokens := congrArg (fun r : Ref => r.loan.token) same
    simp [childOf,parentOf,handle,push] at tokens
  simp [readLast,openedLast,different]

theorem close_exact (c : Cell (List α)) (xs : List α)
    (contents : c.contents = some xs) :
    closeLast (openedLast c xs) = some (closed c xs) := by
  simp [closeLast,openedLast,parentOf,childOf,release,active,push,handle,closed,contents,Nat.add_assoc]

theorem write_close_exact (c : Cell (List α)) (x : α) (xs : List α) (v : α)
    (contents : c.contents = some (x::xs)) :
    (writeLast (openedLast c (x::xs)) (childOf c) v).bind closeLast =
      some (closed c (v::xs)) := by
  simp [writeLast,openedLast,childOf,parentOf,MirBorrow14.read,write,closeLast,release,active,push,handle,
    closed,contents,Nat.add_assoc]

/-- The actual vector push uses a new loan after the last_mut loan ends. -/
def append (c : Cell (List α)) (v : α) : Option (Cell (List α)) := do
  let (r,locked) ← borrow c .exclusive
  let xs ← read locked r
  let after ← write locked r (v::xs)
  release after r

def appended (c : Cell (List α)) (xs : List α) (v : α) : Cell (List α) :=
  {c with next := c.next+1,contents := some (v::xs)}

theorem append_exact (c : Cell (List α)) (xs : List α) (v : α)
    (free : c.loans = []) (contents : c.contents = some xs) :
    append c v = some (appended c xs v) := by
  simp [append,borrow,MirBorrow14.read,write,release,active,push,handle,free,contents,appended]

def moved (c : Cell (List α)) : Cell (List α) :=
  {c with epoch := c.epoch+1,contents := none}

/-- The ownership move returns the actual payload; the old cell is empty
    and its generation is changed. Active loans prevent this transition. -/
def moveOut (c : Cell (List α)) : Option (Cell (List α) × List α) := do
  let xs ← c.contents
  let dead ← replace c none
  return (dead,xs)

theorem move_exact (c : Cell (List α)) (xs : List α)
    (free : c.loans = []) (contents : c.contents = some xs) :
    moveOut c = some (moved c,xs) := by simp [moveOut,moved,replace,free,contents]

theorem move_borrowed (c : Cell (List α)) (kind : Kind) :
    moveOut (push c kind) = none := by
  cases h : c.contents <;> simp [moveOut,replace,push,h]

theorem move_invalidates (c : Cell (List α)) (r : Ref) :
    read (moved c) r = none := by
  by_cases h : active (moved c) r = true
  · rw [MirBorrow14.read,if_pos h]; rfl
  · rw [MirBorrow14.read,if_neg h]

end RegexRel.SourceMatch.Trust.MirVectorLoans14
