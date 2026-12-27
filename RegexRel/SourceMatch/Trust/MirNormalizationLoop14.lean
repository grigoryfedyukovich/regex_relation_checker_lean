module

public import RegexRel.SourceMatch.Trust.MirNormalization14

/-! Whole loop and ownership exit of the selected interval normalizer.
Each successful iteration consumes one actual iterator element; its
returned Option tag determines whether the loop executes or exits. The
exit drops the exhausted iterator, moves _5 to _29 and then to the
returned CharSet. No live owned vector is retained by the old frame. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirNormalizationLoop14

open MirFrame14
open MirVectorLoans14
open MirNormalization14

structure Receipt where
  iterator : Vector
  accumulator : Vector
  value : List WordInterval
  blocks : List Nat

inductive Step where
  | again (iter out : Vector) (trace : List Nat)
  | done (receipt : Receipt)

def finish (iter out : Vector) (f : Locals) : Option Receipt := do
  let (.iteratorOwner iterId,g) ← fetch copyable f (.move 10) | none
  if iterId ≠ iter.owner then none else
    let (deadIter,unread) ← moveOut iter
    if !unread.isEmpty then none else
      let (.vectorOwner outId,h) ← fetch copyable g (.move 5) | none
      if outId ≠ out.owner then none else
        let (deadOut,rev) ← moveOut out
        let j ← init h 29 (.vector rev.reverse)
        let (.vector items,k) ← fetch copyable j (.move 29) | none
        let l ← init k 0 (.charset items)
        let (.charset ret,_) ← fetch copyable l (.move 0) | none
        return ⟨deadIter,deadOut,ret,[10,18]⟩

def tagFrame (iter out : Vector) (item : Option WordInterval) : Locals :=
  put (put (loopFrame iter out) 11 (some (.optionalInterval item))) 13 none

theorem finish_exact (iter out : Vector) (items : List WordInterval)
    (iterFree : iter.loans = []) (iterEmpty : iter.contents = some [])
    (outFree : out.loans = []) (outItems : out.contents = some items) :
    finish iter out (tagFrame iter out none) =
      some ⟨moved iter,moved out,items.reverse,[10,18]⟩ := by
  simp [finish,tagFrame,loopFrame,fetch,copyable,init,put,empty,
    move_exact iter [] iterFree iterEmpty,move_exact out items outFree outItems]

theorem item_projection (iter out : Vector) (x : WordInterval) :
    loadItem (tagFrame iter out (some x)) = some (itemFrame iter out x) := by
  simp [loadItem,tagFrame,itemFrame,loopFrame,init,put,empty]

def startStep (iter out : Vector) : Option (Vector × Nat × Locals) := do
  let (after,g) ← nextFrame iter (loopFrame iter out)
  let (tag,h) ← itemTag g
  return (after,tag,h)

def step (iter out : Vector) : Option Step := do
  let (after,tag,g) ← startStep iter out
  if tag = 0 then
    let done ← finish after out g
    return .done {done with blocks := [6,7] ++ done.blocks}
  else if tag = 1 then
    let h ← loadItem g
    let (updated,trace) ← process out h
    return .again after updated ([6,7] ++ trace)
  else none

theorem step_empty (iter out : Vector) (acc : List WordInterval)
    (iterFree : iter.loans = []) (iterEmpty : iter.contents = some [])
    (outFree : out.loans = []) (outItems : out.contents = some acc) :
    step iter out =
      some (.done ⟨moved (pulled iter []),moved out,acc.reverse,[6,7,10,18]⟩) := by
  have h : startStep iter out =
      some (pulled iter [],0,tagFrame iter out none) :=
    next_path iter out [] iterFree iterEmpty
  have sameFrame : tagFrame iter out none = tagFrame (pulled iter []) out none := rfl
  have f := finish_exact (pulled iter []) out acc (by exact iterFree) rfl outFree outItems
  simp [step,h,sameFrame,f]

theorem step_item (iter out : Vector) (x : WordInterval) (xs acc : List WordInterval)
    (iterFree : iter.loans = []) (iterItems : iter.contents = some (x::xs))
    (outFree : out.loans = []) (outItems : out.contents = some acc) :
    step iter out = some (.again (pulled iter (x::xs)) (updatedAcc out acc x)
      ([6,7] ++ branchTrace acc x)) := by
  have h : startStep iter out =
      some (pulled iter (x::xs),1,tagFrame iter out (some x)) :=
    next_path iter out (x::xs) iterFree iterItems
  simp [step,h,item_projection iter out x,process_exact iter out x acc outFree outItems]

def run : Nat → Vector → Vector → Option Receipt
  | 0,_,_ => none
  | n+1,iter,out => do
    let stepResult ← step iter out
    match stepResult with
    | .done r => some r
    | .again it acc trace => do
      let rest ← run n it acc
      return {rest with blocks := trace ++ rest.blocks}

def Finished (r : Receipt) (iter out : Vector) (value : List WordInterval) : Prop :=
  r.value = value ∧ r.iterator.contents = none ∧ r.accumulator.contents = none ∧
  r.iterator.owner = iter.owner ∧ r.accumulator.owner = out.owner ∧
  r.iterator.loans = [] ∧ r.accumulator.loans = [] ∧
  r.iterator.epoch = iter.epoch+1 ∧ r.accumulator.epoch = out.epoch+1

/-- Every input suffix is consumed. Both logical vector owners are dead
    when the published CharSet value returns; the output is exactly the
    fold of the decoded merge operation in iteration order. -/
theorem run_exact (iter out : Vector) (xs acc : List WordInterval)
    (iterFree : iter.loans = []) (iterItems : iter.contents = some xs)
    (outFree : out.loans = []) (outItems : out.contents = some acc) :
    ∃ r, run (xs.length+1) iter out = some r ∧
      Finished r iter out ((xs.foldl pushValue acc).reverse) := by
  induction xs generalizing iter out acc with
  | nil =>
    refine ⟨⟨moved (pulled iter []),moved out,acc.reverse,[6,7,10,18]⟩,?_,?_⟩
    · rw [show ([] : List WordInterval).length+1 = 1 by rfl,run,
        step_empty iter out acc iterFree iterItems outFree outItems]
      rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,iterFree,outFree,rfl,rfl⟩
  | cons x xs ih =>
    let it := pulled iter (x::xs)
    let merged := updatedAcc out acc x
    have accContents := updated_contents out acc x
    have epochSame : merged.epoch = out.epoch := by
      unfold merged updatedAcc
      cases acc with
      | nil => rfl
      | cons last tail =>
        by_cases h : adjacent last x = true <;> simp [h,closed,appended]
    obtain ⟨rest,ran,finished⟩ := ih it merged (pushValue acc x)
      iterFree rfl (accContents.2.1.trans outFree) accContents.1
    refine ⟨{rest with blocks := [6,7] ++ branchTrace acc x ++ rest.blocks},?_,?_⟩
    · rw [show (x::xs).length+1 = (xs.length+1)+1 by simp,run,
        step_item iter out x xs acc iterFree iterItems outFree outItems]
      change (run (xs.length+1) it merged).bind (fun rest =>
        some {rest with blocks := ([6,7] ++ branchTrace acc x) ++ rest.blocks}) = _
      rw [ran]
      simp [List.append_assoc]
    · have h : merged.owner = out.owner := accContents.2.2
      exact ⟨finished.1,finished.2.1,finished.2.2.1,finished.2.2.2.1,
        finished.2.2.2.2.1.trans h,finished.2.2.2.2.2.1,finished.2.2.2.2.2.2.1,
        finished.2.2.2.2.2.2.2.1,finished.2.2.2.2.2.2.2.2.trans (congrArg (·+1) epochSame)⟩

end RegexRel.SourceMatch.Trust.MirNormalizationLoop14
