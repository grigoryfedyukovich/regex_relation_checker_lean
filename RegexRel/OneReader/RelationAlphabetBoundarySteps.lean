import RegexRel.OneReader.RelationAlphabetCallbackExact
import RegexRel.OneReader.MatchPathRun

/-! The nested loops of the pinned alphabet_boundaries function, retaining the
actual slice cursor and vector accumulator at every backedge. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture MatchSizeBuilderCalls RustIntervals
open RustNfaRepresentatives (sortBoundaries)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

structure OuterFrame (labels : List (List Interval)) (idx : Nat) (acc : List Nat) (s : Store) : Prop where
  owner : s root = labelVector labels
  cursor : s 5 = iter (.ref root []) idx
  value : s 2 = natVector acc
  retired : s allocation = .released

structure InnerFrame (labels : List (List Interval)) (j i : Nat) (acc : List Nat) (s : Store) : Prop extends
    OuterFrame labels (j+1) acc s where
  inner : s 13 = iter (.ref root [j,0]) i

@[simp] theorem labelAt (pre : List (List Interval)) (xs : List Interval) (post : List (List Interval)) :
    sub (labelVector (pre++xs::post)) [pre.length] = some (CharSets.charset xs) := by
  simp [labelVector,sub,List.getElem?_append]
@[simp] theorem sliceAt (pre : List (List Interval)) (xs : List Interval) (post : List (List Interval)) :
    sub (labelVector (pre++xs::post)) [pre.length,0] = some (CharSets.vector xs) := by
  simp [labelVector,sub,List.getElem?_append,CharSets.charset]
@[simp] theorem itemAt (pre post : List (List Interval)) (before after : List Interval) (i : Interval) :
    sub (labelVector (pre++(before++i::after)::post)) [pre.length,0,before.length] = some (CharSets.interval i) := by
  simp [labelVector,sub,List.getElem?_append,CharSets.charset,CharSets.vector]

private theorem outer_next {s : Store} {pre xs post acc} (held : OuterFrame (pre++xs::post) pre.length acc s) :
    nextSlice s 5 = some (.node "Some" [.ref root [pre.length]],s.set 5 (iter (.ref root []) (pre.length+1))) := by
  have h : pre.length < (pre++xs::post).length := by simp
  simp [nextSlice,held.cursor,iter,readPlain,receiver,sub,held.owner,labelVector,h]
private theorem outer_end {s : Store} {labels acc} (held : OuterFrame labels labels.length acc s) :
    nextSlice s 5 = some (.node "None" [],s) := by
  simp [nextSlice,held.cursor,iter,readPlain,receiver,sub,held.owner,labelVector]
private theorem inner_next {s : Store} {pre post before after i acc}
    (held : InnerFrame (pre++(before++i::after)::post) pre.length before.length acc s) :
    nextSlice s 13 = some (.node "Some" [.ref root [pre.length,0,before.length]],
      s.set 13 (iter (.ref root [pre.length,0]) (before.length+1))) := by
  have h : before.length < (before++i::after).length := by simp
  simp [nextSlice,held.inner,iter,readPlain,receiver,held.owner,sliceAt,CharSets.vector,h]
private theorem inner_end {s : Store} {pre post xs acc}
    (held : InnerFrame (pre++xs::post) pre.length xs.length acc s) :
    nextSlice s 13 = some (.node "None" [],s) := by
  simp [nextSlice,held.inner,iter,readPlain,receiver,held.owner,sliceAt,CharSets.vector]

local macro "followStep" : tactic => `(tactic|
  (rewrite [follow_step]
   case found => rfl
   case moved =>
     simp [advance,boundariesCode,world,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
       truth,ss,so,readBorrow,readPlain,receiver,readCharSet_exact,intervalRef,intoSliceIter,iter,unit,
       nextSlice,root,allocation,labelVector,CharSets.charset,CharSets.vector,CharSets.interval,List.getElem?_append,
       pushNat,natVector,guard,pure,bind,wordBinary,binary,unaryValue,binaryValue,compareUnsigned, *] <;> rfl))

theorem enter_inner {img : Array String} (ok : CharSets.checkIntervals img = true) (address : Nat)
    (pre post : List (List Interval)) (xs : List Interval) (acc : List Nat) (s : Store)
    (held : OuterFrame (pre++xs::post) pre.length acc s) :
    ∃ t, follow (world img address) boundariesCode [4,5,7,9,10,11,12] s = some t ∧
      InnerFrame (pre++xs::post) pre.length 0 acc t := by
  obtain ⟨owner,cursor,value,retired⟩ := held
  have next := outer_next (show OuterFrame (pre++xs::post) pre.length acc s from ⟨owner,cursor,value,retired⟩)
  have read := (CharSets.intervals_exact img blank xs ok).1
  have decoded : readCharSet (.node "CharSet" [.node "slice" (xs.map CharSets.interval)]) = some xs := readCharSet_exact xs
  simp [root,allocation,iter,natVector,labelVector] at owner cursor value retired
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 6 followStep
    rw [follow_last]
    try rfl
  · constructor
    · exact ⟨by simp [ss,so,owner,root,labelVector],by simp [ss,so,cursor,root,iter],by simp [ss,so,value,natVector],by simp [ss,so,retired,allocation]⟩
    · simp [ss,so,iter,root]

theorem inner_step {img : Array String} (address : Nat) (pre post : List (List Interval))
    (before after : List Interval) (i : Interval) (acc : List Nat) (s : Store)
    (held : InnerFrame (pre++(before++i::after)::post) pre.length before.length acc s)
    (lo : i.lo < 2^32) (hi : i.hi+1 < 2^32) :
    ∃ t, follow (world img address) boundariesCode [12,13,14,15,16,12] s = some t ∧
      InnerFrame (pre++(before++i::after)::post) pre.length (before.length+1) (acc++[i.lo,i.hi+1]) t := by
  obtain ⟨⟨owner,cursor,value,retired⟩,inner⟩ := held
  have hi' : i.hi < 2^32 := by omega
  have modEq := Nat.mod_eq_of_lt hi
  have nlt : ¬2^32 ≤ i.hi+1 := by omega
  have lo' : i.lo < 4294967296 := lo
  have hi'' : i.hi+1 < 4294967296 := hi
  simp [root,allocation,iter] at inner
  have modEq' : (i.hi+1)%4294967296 = i.hi+1 := modEq
  have nlt' : ¬4294967296 ≤ i.hi+1 := nlt
  have hiWord : i.hi < 4294967296 := hi'
  have nltHi : ¬4294967295 ≤ i.hi := by omega
  simp [root,allocation,iter,natVector,labelVector] at owner cursor value retired
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 5 followStep
    rw [follow_last]
    try rfl
  · constructor
    · exact ⟨by simp [ss,so,owner,root,labelVector],by simp [ss,so,cursor,root,iter],
        by simp [ss,so,natVector,List.map_append,List.append_assoc],by simp [ss,so,retired,allocation]⟩
    · simp [ss,so,iter,root]

theorem exit_inner {img : Array String} (address : Nat) (pre post : List (List Interval))
    (xs : List Interval) (acc : List Nat) (s : Store)
    (held : InnerFrame (pre++xs::post) pre.length xs.length acc s) :
    ∃ t, follow (world img address) boundariesCode [12,13,4] s = some t ∧
      OuterFrame (pre++xs::post) (pre.length+1) acc t := by
  obtain ⟨⟨owner,cursor,value,retired⟩,inner⟩ := held
  simp [root,allocation,iter] at inner
  simp [root,allocation,iter,natVector,labelVector] at owner cursor value retired
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 2 followStep
    rw [follow_last]
    try rfl
  · exact ⟨by simp [ss,so,owner,root,labelVector],by simp [ss,so,cursor,root,iter],by simp [ss,so,value,natVector],by simp [ss,so,retired,allocation]⟩

def finishValue (acc : List Nat) : Val := natVector (RustNormalization.dedupAdjacent (· == ·) (sortBoundaries acc))

theorem finish_outer {img : Array String} (address : Nat) (labels : List (List Interval))
    (acc : List Nat) (s : Store) (held : OuterFrame labels labels.length acc s) :
    ∃ t, follow (world img address) boundariesCode [4,5,8,17,18,19] s = some t ∧
      t 2 = finishValue acc ∧ t allocation = .released := by
  obtain ⟨owner,cursor,value,retired⟩ := held
  have decoded : readNats (acc.map Val.nat) = some acc := readNats_exact acc
  have decodedSort : readNats ((sortBoundaries acc).map Val.nat) = some (sortBoundaries acc) := readNats_exact _
  simp [root,allocation,iter,natVector,labelVector] at owner cursor value retired
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 5 followStep
    rw [follow_last]
    try rfl
  · exact ⟨by simp [ss,so,finishValue,natVector],by simp [ss,so,retired,allocation]⟩

end RegexRel.OneReader.RelationAlphabet
