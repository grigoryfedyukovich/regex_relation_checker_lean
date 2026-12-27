module

public import RegexRel.SourceMatch.Trust.MirNormalizationLoop14
public import RegexRel.MatchRelA3CharsetMergeImage

/-! Full logical execution of the normalization prefix (bb0--bb5),
its actual sort-key closure, and the loop. Sorting follows the decoded
lexicographic key contract; Vec::with_capacity uses its normal-return
allocation contract. The input vector is moved to the iterator; the
iterator and output vector use distinct logical owners. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirNormalizationEntry14

open MirFrame14
open MirBorrow14 (Cell Ref Kind fresh handle push active borrow read write release)
open MirVectorLoans14
open MirNormalization14
open MirNormalizationLoop14 (Receipt Finished)
open MatchRelA3Charset (pinnedNormalize PushProgram NormalizeProgram BoundField)

/-- The closure's return tuple is the pair of fields read from its live
    shared Interval argument, in the order of the two actual moves. -/
def keyCallback (cell : Cell WordInterval) (f : Locals) : Option Value := do
  let .closure ← f 1 | none
  let .reference r ← f 2 | none
  let item ← read cell r
  if r.loan.kind ≠ .shared then none else
    let g ← wordLoad f 3 item.lo
    let h ← wordLoad g 4 item.hi
    let (.word lo,i) ← fetch copyable h (.move 3) | none
    let (.word hi,j) ← fetch copyable i (.move 4) | none
    let k ← init j 0 (.keyPair lo hi)
    let (ret,_) ← fetch copyable k (.move 0)
    return ret

theorem key_exact (cell : Cell WordInterval) (r : Ref) (item : WordInterval)
    (live : read cell r = some item) (shared : r.loan.kind = .shared) :
    keyCallback cell (args [.closure,.reference r]) = some (.keyPair item.lo item.hi) := by
  simp [keyCallback,wordLoad,fetch,copyable,init,args,install,put,empty,live,shared]

def keyCmp (a b : WordInterval) : Bool :=
  decide (a.lo.val < b.lo.val ∨ a.lo.val = b.lo.val ∧ a.hi.val ≤ b.hi.val)

def sorted (xs : List WordInterval) : List WordInterval := xs.mergeSort keyCmp

theorem key_refines (a b : WordInterval) :
    keyCmp a b = pinnedNormalize.key.compare true (project a) (project b) := rfl

theorem sort_refines (xs : List WordInterval) :
    (sorted xs).map project = (xs.map project).mergeSort (pinnedNormalize.key.compare true) := by
  exact List.map_mergeSort (fun a _ b _ => key_refines a b)

theorem push_refines (acc : List WordInterval) (x : WordInterval) :
    (pushValue acc x).map project =
      pinnedNormalize.merge.push RustCharsetPrimitives.u32Max (acc.map project) (project x) := by
  cases acc with
  | nil => rfl
  | cons last tail =>
    unfold pushValue
    by_cases nearby : x.lo.val ≤ 4294967295 ∧ x.lo.val ≤ last.hi.val+1
    · simp [adjacent,saturating_value,nearby,pinnedNormalize,PushProgram.push,BoundField.read,
        RustCharsetPrimitives.u32Max,project,combined,upper_value]
    · simp [adjacent,saturating_value,nearby,pinnedNormalize,PushProgram.push,BoundField.read,
        RustCharsetPrimitives.u32Max,project,combined,upper_value]

theorem fold_refines (xs acc : List WordInterval) :
    (xs.foldl pushValue acc).map project =
      (xs.map project).foldl (pinnedNormalize.merge.push RustCharsetPrimitives.u32Max) (acc.map project) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih,push_refines]

def sortCell (c : Vector) : Option Vector := do
  let (r,locked) ← borrow c .exclusive
  let xs ← read locked r
  let after ← write locked r (sorted xs)
  release after r

def sortedCell (c : Vector) (xs : List WordInterval) : Vector :=
  {c with next := c.next+1,contents := some (sorted xs)}

theorem sort_cell_exact (c : Vector) (xs : List WordInterval)
    (free : c.loans = []) (contents : c.contents = some xs) :
    sortCell c = some (sortedCell c xs) := by
  simp [sortCell,borrow,MirBorrow14.read,write,release,active,push,handle,free,contents,sortedCell]

def lengthCell (c : Vector) : Option (Vector × Nat) := do
  let (r,locked) ← borrow c .shared
  let xs ← read locked r
  let after ← release locked r
  return (after,xs.length)

def measuredCell (c : Vector) : Vector := {c with next := c.next+1}

theorem length_exact (c : Vector) (xs : List WordInterval)
    (free : c.loans = []) (contents : c.contents = some xs) :
    lengthCell c = some (measuredCell c,xs.length) := by
  simp [lengthCell,borrow,MirBorrow14.read,release,active,push,handle,free,contents,measuredCell]

structure Prefix where
  source : Vector
  iterator : Vector
  output : Vector
  frame : Locals

def sourceArgs (input : Vector) : Locals := args [.vectorOwner input.owner]

/-- Prefix bb0--bb5: the shared and mutable primitive scopes are explicit
    in sortCell/lengthCell. The returned length is moved from _6 to
    with_capacity; the sorted _1 owner is moved through _9 to into_iter,
    and the resulting iterator moves through _8 into _10. -/
def prelude (input : Vector) (f : Locals) : Option Prefix := do
  let .vectorOwner inputId ← f 1 | none
  if inputId ≠ input.owner then none else
    let ordered ← sortCell input
    let (measured,n) ← lengthCell ordered
    let g ← init f 6 (.index n)
    let (.index capacity,h) ← fetch copyable g (.move 6) | none
    if capacity ≥ 2^64 then none else
      let output := fresh (input.owner+1) ([] : List WordInterval)
      let j ← init h 5 (.vectorOwner output.owner)
      let (.vectorOwner id,k) ← fetch copyable j (.move 1) | none
      let l ← init k 9 (.vectorOwner id)
      let (.vectorOwner moving,m) ← fetch copyable l (.move 9) | none
      if moving ≠ measured.owner then none else
        let (dead,items) ← moveOut measured
        let iterator := fresh (input.owner+2) items
        let n ← init m 8 (.iteratorOwner iterator.owner)
        let (.iteratorOwner iterId,p) ← fetch copyable n (.move 8) | none
        let q ← init p 10 (.iteratorOwner iterId)
        return ⟨dead,iterator,output,q⟩

def iterator (input : Vector) (xs : List WordInterval) : Vector := fresh (input.owner+2) (sorted xs)
def output (input : Vector) : Vector := fresh (input.owner+1) []

def preludeFrame (input : Vector) : Locals :=
  put (put (put (put (put (put (sourceArgs input) 6 none) 5 (some (.vectorOwner (input.owner+1))))
    1 none) 9 none) 8 none) 10 (some (.iteratorOwner (input.owner+2)))

theorem prefix_exact (input : Vector) (xs : List WordInterval)
    (free : input.loans = []) (contents : input.contents = some xs)
    (width : xs.length < 2^64) :
    prelude input (sourceArgs input) =
      some ⟨moved (measuredCell (sortedCell input xs)),iterator input xs,output input,preludeFrame input⟩ := by
  have wide : ¬ 18446744073709551616 ≤ xs.length := by
    change xs.length < 18446744073709551616 at width
    omega
  have hlen := length_exact (sortedCell input xs) (sorted xs) (by exact free) rfl
  have hmove := move_exact (measuredCell (sortedCell input xs)) (sorted xs) (by exact free) rfl
  simp [sortedCell,measuredCell,sorted] at hlen hmove
  simp [prelude,sourceArgs,sort_cell_exact input xs free contents,hlen,hmove,
    iterator,output,preludeFrame,sortedCell,measuredCell,fresh,fetch,copyable,
    init,args,install,put,empty,sorted,wide]
  all_goals {
    funext j
    simp [put]
    by_cases h1 : j = 1 <;> by_cases h6 : j = 6 <;> by_cases h8 : j = 8 <;>
      by_cases h9 : j = 9 <;> simp [*]
  }

theorem prefix_owners (input : Vector) (xs : List WordInterval) :
    (iterator input xs).owner ≠ (output input).owner ∧
      (iterator input xs).owner ≠ input.owner ∧ (output input).owner ≠ input.owner := by
  simp [iterator,output,fresh]

theorem prefix_locals (input : Vector) :
    preludeFrame input 1 = none ∧ preludeFrame input 9 = none ∧
    preludeFrame input 8 = none ∧ preludeFrame input 10 = some (.iteratorOwner (input.owner+2)) ∧
    preludeFrame input 5 = some (.vectorOwner (input.owner+1)) := by
  simp [preludeFrame,sourceArgs,args,install,put]

/-- The normalizer's public value is moved from the final vector. All
    three original owners (input, iterator, accumulator) are dead on
    normal return in the logical semantics. -/
structure FullReceipt where
  source : Vector
  loop : Receipt

def body (input : Vector) : Option FullReceipt := do
  let prefixResult ← prelude input (sourceArgs input)
  let items ← prefixResult.iterator.contents
  let result ← MirNormalizationLoop14.run (items.length+1) prefixResult.iterator prefixResult.output
  return ⟨prefixResult.source,result⟩

theorem body_exact (input : Vector) (xs : List WordInterval)
    (free : input.loans = []) (contents : input.contents = some xs)
    (width : xs.length < 2^64) :
    ∃ receipt, body input = some receipt ∧ receipt.source.contents = none ∧
      Finished receipt.loop (iterator input xs) (output input) (((sorted xs).foldl pushValue []).reverse) ∧
      receipt.loop.value.map project = pinnedNormalize.run (xs.map project) := by
  obtain ⟨r,ran,fin⟩ := MirNormalizationLoop14.run_exact (iterator input xs) (output input) (sorted xs) []
    rfl rfl rfl rfl
  refine ⟨⟨moved (measuredCell (sortedCell input xs)),r⟩,?_,rfl,fin,?_⟩
  · unfold body
    rw [prefix_exact input xs free contents width]
    change (MirNormalizationLoop14.run ((sorted xs).length+1) (iterator input xs) (output input)).bind
      (fun r => some (⟨moved (measuredCell (sortedCell input xs)),r⟩ : FullReceipt)) = _
    rw [ran]
    rfl
  · rw [fin.1,List.map_reverse,fold_refines,sort_refines]
    rfl

end RegexRel.SourceMatch.Trust.MirNormalizationEntry14
