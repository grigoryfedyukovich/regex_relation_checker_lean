module

public import RegexRel.SourceMatch.Trust.MirVectorLoans14
public import RegexRel.SourceMatch.Trust.MirInterval14

/-! Typed live-value execution of from_u32_intervals bb6--bb18. The
unread iterator suffix and the reversed output Vec are distinct owned
objects. next and last_mut return their actual Option values and
references, which determine the recorded branches. Incoming interval
and last-endpoint arithmetic uses u32-width values, not supplied outcomes.
A completed iteration releases its scratch loans; only the two owned
objects are carried to the loop head. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirNormalization14

open MirFrame14
open MirBorrow14 (Cell Ref)
open MirVectorLoans14
open MirInterval14 (U32)

structure WordInterval where
  lo : U32
  hi : U32

def project (x : WordInterval) : Interval := ⟨x.lo.val,x.hi.val⟩

def upper (a b : U32) : U32 :=
  if a.val ≤ b.val then b else a

theorem upper_value (a b : U32) : (upper a b).val = max a.val b.val := by
  unfold upper
  by_cases le : a.val ≤ b.val
  · simp [le,max_eq_right le]
  · simp [le,max_eq_left (Nat.le_of_not_ge le)]

def saturatingOne (a : U32) : U32 :=
  ⟨min (2^32-1) (a.val+1),by omega⟩

theorem saturating_value (a : U32) :
    (saturatingOne a).val = min (2^32-1) (a.val+1) := rfl

def adjacent (last incoming : WordInterval) : Bool :=
  decide (incoming.lo.val ≤ (saturatingOne last.hi).val)

def combined (last incoming : WordInterval) : WordInterval :=
  ⟨last.lo,upper last.hi incoming.hi⟩

def pushValue (acc : List WordInterval) (incoming : WordInterval) : List WordInterval :=
  match acc with
  | [] => [incoming]
  | last::rest =>
    if adjacent last incoming then combined last incoming :: rest else incoming::last::rest

inductive Value where
  | iteratorOwner (owner : Nat)
  | vectorOwner (owner : Nat)
  | optionalInterval (item : Option WordInterval)
  | interval (item : WordInterval)
  | optionalRef (last : Option Ref)
  | reference (r : Ref)
  | word (w : U32)
  | index (n : Nat)
  | keyPair (a b : U32)
  | closure
  | tag (n : Nat)
  | flag (b : Bool)
  | vector (items : List WordInterval)
  | charset (items : List WordInterval)

def copyable : Value → Bool
  | .iteratorOwner _ | .vectorOwner _ | .reference _ | .optionalRef _ | .vector _ | .charset _ => false
  | _ => true

abbrev Locals := Frame Value
abbrev Vector := Cell (List WordInterval)

/-- _10 and _5 denote the actual, distinct logical owners at the loop
head; scratch slots which cannot be read before reinitialization are
not carried across an iteration. -/
def loopFrame (iter out : Vector) : Locals :=
  put (put empty 10 (some (.iteratorOwner iter.owner))) 5 (some (.vectorOwner out.owner))

def nextFrame (iter : Vector) (f : Locals) : Option (Vector × Locals) := do
  let .iteratorOwner id ← f 10 | none
  if id ≠ iter.owner then none else
    let (after,item) ← nextItem iter
    let g ← init f 11 (.optionalInterval item)
    return (after,g)

def itemTag (f : Locals) : Option (Nat × Locals) := do
  let .optionalInterval item ← f 11 | none
  let g ← init f 13 (.tag (if item.isSome then 1 else 0))
  let (.tag n,h) ← fetch copyable g (.move 13) | none
  return (n,h)

def loadItem (f : Locals) : Option (Locals) := do
  let .optionalInterval (some incoming) ← f 11 | none
  init f 14 (.interval incoming)

def itemFrame (iter out : Vector) (incoming : WordInterval) : Locals :=
  put (put (put (loopFrame iter out) 11 (some (.optionalInterval (some incoming)))) 13 none) 14
    (some (.interval incoming))

theorem next_path (iter out : Vector) (xs : List WordInterval)
    (free : iter.loans = []) (contents : iter.contents = some xs) :
    (do let (after,g) ← nextFrame iter (loopFrame iter out)
        let (tag,h) ← itemTag g
        return (after,tag,h)) =
      some (pulled iter xs,(if xs.isEmpty then 0 else 1),
        put (put (loopFrame iter out) 11 (some (.optionalInterval xs.head?))) 13 none) := by
  cases xs <;> simp [nextFrame,loopFrame,next_exact _ _ free contents,itemTag,init,fetch,copyable,
    put,empty]
  all_goals {
    funext j
    simp [put]
    by_cases h : j = 13 <;> simp [h]
  }

/-- bb9--bb12: borrow the actual output owner, derive its last_mut
    reference, and compute the Option tag from _15. -/
def lastFrame (out : Vector) (f : Locals) : Option (Last WordInterval × Nat × Locals) := do
  let .vectorOwner id ← f 5 | none
  if id ≠ out.owner then none else
    let lease ← lastOpen out
    let g ← init f 15 (.optionalRef lease.result)
    let h ← init g 18 (.tag (if lease.result.isSome then 1 else 0))
    let (.tag tag,j) ← fetch copyable h (.move 18) | none
    return (lease,tag,j)

def lastLocals (f : Locals) (lease : Last WordInterval) : Locals :=
  put (put f 15 (some (.optionalRef lease.result))) 18 none

theorem last_path (iter out : Vector) (incoming : WordInterval) (xs : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some xs) :
    lastFrame out (itemFrame iter out incoming) =
      some (openedLast out xs,(if xs.isEmpty then 0 else 1),
        lastLocals (itemFrame iter out incoming) (openedLast out xs)) := by
  cases xs <;> simp [lastFrame,last_exact _ _ free contents,openedLast,itemFrame,lastLocals,
    loopFrame,init,fetch,copyable,put,empty]
  all_goals {
    funext j
    simp [put]
    by_cases h : j = 18 <;> simp [h]
  }

def extractRef (f : Locals) : Option (Ref × Locals) := do
  let (.optionalRef (some r),g) ← fetch copyable f (.move 15) | none
  let h ← init g 19 (.reference r)
  return (r,h)

def wordLoad (f : Locals) (dest : Nat) (w : U32) : Option (Locals) :=
  init f dest (.word w)

def saturated (f : Locals) : Option (Locals) := do
  let (.word w,g) ← fetch copyable f (.move 23) | none
  wordLoad g 22 (saturatingOne w)

def compareWords (f : Locals) : Option (Bool × Locals) := do
  let (.word a,g) ← fetch copyable f (.move 21) | none
  let (.word b,h) ← fetch copyable g (.move 22) | none
  let i ← init h 20 (.flag (decide (a.val ≤ b.val)))
  let (.flag result,j) ← fetch copyable i (.move 20) | none
  return (result,j)

/-- Read the incoming start and actual last end, then execute the
    saturating-add, comparison and move of the condition. -/
def comparison (lease : Last WordInterval) (f : Locals) : Option (Bool × Locals) := do
  let (r,g) ← extractRef f
  let .interval item ← g 14 | none
  let last ← readLast lease r
  let h ← wordLoad g 21 item.lo
  let i ← wordLoad h 23 last.hi
  let j ← saturated i
  compareWords j

def comparedLocals (f : Locals) (r : Ref) : Locals :=
  put (put (put (put (put (put f 15 none) 19 (some (.reference r))) 21 none) 23 none) 22 none) 20 none

theorem comparison_exact (iter out : Vector) (incoming last : WordInterval) (rest : List WordInterval)
    (contents : out.contents = some (last::rest)) :
    comparison (openedLast out (last::rest))
        (lastLocals (itemFrame iter out incoming) (openedLast out (last::rest))) =
      some (adjacent last incoming,
        comparedLocals (lastLocals (itemFrame iter out incoming) (openedLast out (last::rest))) (childOf out)) := by
  have lr := last_read_exact out last rest contents
  simp [openedLast] at lr
  simp [comparison,extractRef,wordLoad,saturated,compareWords,fetch,copyable,init,
    comparedLocals,lastLocals,itemFrame,loopFrame,put,empty,openedLast,adjacent,lr]
  all_goals {
    funext j
    simp [put]
    by_cases h15 : j = 15 <;> by_cases h19 : j = 19 <;> by_cases h20 : j = 20 <;>
      by_cases h21 : j = 21 <;> by_cases h22 : j = 22 <;> by_cases h23 : j = 23 <;> simp [*]
  }

def maxWords (f : Locals) : Option (Locals) := do
  let (.word a,g) ← fetch copyable f (.move 25) | none
  let (.word b,h) ← fetch copyable g (.move 26) | none
  wordLoad h 24 (upper a b)

/-- bb15--bb16: verify that _19 is the live last_mut result.
    Read its end and the incoming end, move their maximum from _24 and
    update only the selected interval's end. End the last_mut scope. -/
def mergeWrite (lease : Last WordInterval) (f : Locals) : Option Vector := do
  let .reference r ← f 19 | none
  let .interval incoming ← f 14 | none
  let last ← readLast lease r
  let g ← wordLoad f 25 last.hi
  let h ← wordLoad g 26 incoming.hi
  let i ← maxWords h
  let (.word hi,_) ← fetch copyable i (.move 24) | none
  let changed ← writeLast lease r ⟨last.lo,hi⟩
  closeLast changed

theorem merge_write_exact (iter out : Vector) (incoming last : WordInterval) (rest : List WordInterval)
    (contents : out.contents = some (last::rest)) :
    mergeWrite (openedLast out (last::rest))
        (comparedLocals (lastLocals (itemFrame iter out incoming) (openedLast out (last::rest))) (childOf out)) =
      some (closed out (combined last incoming::rest)) := by
  have lr := last_read_exact out last rest contents
  have wr := write_close_exact out last rest (combined last incoming) contents
  simp [mergeWrite,wordLoad,maxWords,comparedLocals,lastLocals,itemFrame,loopFrame,
    fetch,copyable,init,put,empty,lr,combined] at *
  exact wr

/-- bb17: after the last_mut scope closes, a separate mutable borrow
    appends the actual copy of _14. -/
def appendIncoming (lease : Last WordInterval) (f : Locals) : Option Vector := do
  let (.interval incoming,_) ← fetch copyable f (.copy 14) | none
  let after ← closeLast lease
  append after incoming

theorem append_exact_after_last (iter out : Vector) (incoming : WordInterval) (xs : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some xs) :
    appendIncoming (openedLast out xs) (lastLocals (itemFrame iter out incoming) (openedLast out xs)) =
      some (appended (closed out xs) xs incoming) := by
  simp [appendIncoming,lastLocals,itemFrame,loopFrame,fetch,copyable,put,empty,
    close_exact out xs contents,append_exact (closed out xs) xs incoming (by exact free) rfl]

theorem append_exact_after_comparison (iter out : Vector) (incoming last : WordInterval) (rest : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some (last::rest)) :
    appendIncoming (openedLast out (last::rest))
        (comparedLocals (lastLocals (itemFrame iter out incoming) (openedLast out (last::rest))) (childOf out)) =
      some (appended (closed out (last::rest)) (last::rest) incoming) := by
  simp [appendIncoming,comparedLocals,lastLocals,itemFrame,loopFrame,fetch,copyable,put,empty,
    close_exact out (last::rest) contents,append_exact (closed out (last::rest)) (last::rest) incoming (by exact free) rfl]

def process (out : Vector) (f : Locals) : Option (Vector × List Nat) := do
  let (lease,tag,g) ← lastFrame out f
  if tag = 0 then return (← appendIncoming lease g,[9,11,12,17])
  else if tag = 1 then
    let (merge,h) ← comparison lease g
    if merge then return (← mergeWrite lease h,[9,11,12,13,14,15,16])
    else return (← appendIncoming lease h,[9,11,12,13,14,17])
  else none

def updatedAcc (out : Vector) (xs : List WordInterval) (incoming : WordInterval) : Vector :=
  match xs with
  | [] => appended (closed out []) [] incoming
  | last::rest =>
    if adjacent last incoming then closed out (combined last incoming::rest)
    else appended (closed out (last::rest)) (last::rest) incoming

def branchTrace (xs : List WordInterval) (incoming : WordInterval) : List Nat :=
  match xs with
  | [] => [9,11,12,17]
  | last::_ => if adjacent last incoming then [9,11,12,13,14,15,16] else [9,11,12,13,14,17]

theorem process_exact (iter out : Vector) (incoming : WordInterval) (xs : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some xs) :
    process out (itemFrame iter out incoming) =
      some (updatedAcc out xs incoming,branchTrace xs incoming) := by
  unfold process
  rw [last_path iter out incoming xs free contents]
  cases xs with
  | nil =>
    simp [updatedAcc,branchTrace,append_exact_after_last iter out incoming [] free contents]
  | cons last rest =>
    change (do
      let (merge,h) ← comparison (openedLast out (last::rest))
        (lastLocals (itemFrame iter out incoming) (openedLast out (last::rest)))
      if merge then return (← mergeWrite (openedLast out (last::rest)) h,[9,11,12,13,14,15,16])
      else return (← appendIncoming (openedLast out (last::rest)) h,[9,11,12,13,14,17])) = _
    rw [comparison_exact iter out incoming last rest contents]
    cases hit : adjacent last incoming <;>
      simp [hit,updatedAcc,branchTrace,merge_write_exact iter out incoming last rest contents,
        append_exact_after_comparison iter out incoming last rest free contents]

theorem updated_contents (out : Vector) (xs : List WordInterval) (incoming : WordInterval) :
    (updatedAcc out xs incoming).contents = some (pushValue xs incoming) ∧
      (updatedAcc out xs incoming).loans = out.loans ∧ (updatedAcc out xs incoming).owner = out.owner := by
  cases xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons last rest =>
    cases hit : adjacent last incoming <;> simp [hit,updatedAcc,pushValue,closed,appended]

end RegexRel.SourceMatch.Trust.MirNormalization14
