import RegexRel.OneReader.RelationAlphabetCallbacks
import RegexRel.OneReader.MatchPathRun

namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture RustIntervals
open ReportHelpers (observe)
open MatchSizeBuilderCalls
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

@[simp] theorem readInterval_exact (i : Interval) : readInterval (CharSets.interval i) = some i := by
  cases i <;> rfl
@[simp] theorem readCharSet_exact (xs : List Interval) : readCharSet (CharSets.charset xs) = some xs := by
  simp only [readCharSet,CharSets.charset,CharSets.vector]
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [List.mapM_cons,ih]
@[simp] theorem readLabels_exact (xs : List (List Interval)) : readLabels (labelVector xs) = some xs := by
  simp only [readLabels,labelVector]
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [List.mapM_cons,ih]
@[simp] theorem readNats_exact (xs : List Nat) : readNats (xs.map Val.nat) = some xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    simp [readNats] at ih
    simp [readNats,List.mapM_cons,ih]

private def innerMid (xs : List Interval) (c : Char) : Store :=
  (innerFrame xs c).set 3 (.ref root [])
private def innerDone (xs : List Interval) (c : Char) : Store :=
  (((innerMid xs c).set 5 (.ref charRoot [])).set 4 (.char c)).set 0
    (.bool (containsRaw xs c.toNat))
private theorem inner_first (img : Array String) (xs : List Interval) (c : Char) :
    advance (innerWorld img) containsCode[0] (innerFrame xs c) = some (1,innerMid xs c) := by
  simp [advance,containsCode,innerWorld,world,innerFrame,innerMid,blank,root,charRoot,closureRoot,
    readBorrow,readPlain,receiver,CharSets.charset,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,ss,so]
private theorem inner_second {img : Array String} (containsOk : CharSets.checkContains img = true)
    (xs : List Interval) (c : Char) (fit : xs.length < 2^64) :
    advance (innerWorld img) containsCode[1] (innerMid xs c) = some (2,innerDone xs c) := by
  have actual := CharSets.contains_exact img blank xs c containsOk fit
  simp only [RustIntervals.test,RustDebugChar.ofChar] at actual
  simp [advance,containsCode,innerWorld,innerFrame,innerMid,innerDone,blank,root,charRoot,closureRoot,
    contains,readPlain,receiver,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,ss,so,actual]

theorem inner_exact {img : Array String} (ok : containsBody.check img = true)
    (containsOk : CharSets.checkContains img = true) (xs : List Interval) (c : Char)
    (fit : xs.length < 2^64) :
    invokeInner img xs c = some (.bool (containsRaw xs c.toNat)) := by
  rw [invokeInner,containsBody.invoke_eq ok]
  change (run (innerWorld img) containsCode 3 0 (innerFrame xs c)).map (· 0) = _
  rw [run_advance (by rfl) (inner_first img xs c),run_advance (by rfl) (inner_second containsOk xs c fit)]
  rfl

theorem any_exact {img : Array String} (ok : containsBody.check img = true)
    (containsOk : CharSets.checkContains img = true) (c : Char) (labels : List (List Interval))
    (fit : ∀ xs ∈ labels, xs.length < 2^64) :
    (anyWalk img c labels).map Prod.fst = some (labels.any (fun xs => containsRaw xs c.toNat)) := by
  induction labels with
  | nil => rfl
  | cons head rest ih =>
    have step := inner_exact ok containsOk head c (fit head (by simp))
    have restFit := ih (fun xs h => fit xs (by simp [h]))
    simp only [anyWalk,step,List.any_cons]
    cases h : containsRaw head c.toNat
    · cases tail : anyWalk img c rest with
      | none => simp [tail] at restFit
      | some pair =>
        obtain ⟨found,n⟩ := pair
        simp [tail] at restFit
        simp [tail,restFit]
    · rfl

private def outerMid (labels : List (List Interval)) (c : Char) : Store :=
  ((outerFrame labels c).set 6 (.ref root [])).set 4 (iter (.ref root []) 0)
private def outerDone (labels : List (List Interval)) (c : Char) (found : Bool) (n : Nat) : Store :=
  ((((outerMid labels c).set 3 (.ref 4 [])).set 5 (.node charClosure [.ref charRoot []])).set 4
    (iter (.ref root []) n)).set 0 (.bool found)
private theorem outer_first (img : Array String) (labels : List (List Interval)) (c : Char) :
    advance (outerWorld img) filterCode[0] (outerFrame labels c) = some (1,outerMid labels c) := by
  simp [advance,filterCode,outerWorld,outerFrame,outerMid,blank,root,charRoot,closureRoot,setsClosure,
    intoSliceIter,readPlain,receiver,labelVector,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,ss,so]
private theorem outer_second {img : Array String} (labels : List (List Interval)) (c : Char)
    (found : Bool) (n : Nat) (h : anyWalk img c labels = some (found,n)) :
    advance (outerWorld img) filterCode[1] (outerMid labels c) = some (2,outerDone labels c found n) := by
  have decoded : readLabels (Val.node "slice" (labels.map CharSets.charset)) = some labels := readLabels_exact labels
  simp [advance,filterCode,outerWorld,outerFrame,outerMid,outerDone,blank,root,charRoot,closureRoot,charClosure,
    iter,intoSliceIter,readPlain,receiver,labelVector,decoded,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,ss,so,h]

theorem outer_exact {img : Array String} (ok : filterBody.check img = true)
    (innerOk : containsBody.check img = true) (containsOk : CharSets.checkContains img = true)
    (labels : List (List Interval)) (c : Char) (fit : ∀ xs ∈ labels, xs.length < 2^64) :
    invokeOuter img labels c = some (.bool (labels.any (fun xs => containsRaw xs c.toNat))) := by
  rw [invokeOuter,filterBody.invoke_eq ok]
  have actual := any_exact innerOk containsOk c labels fit
  cases h : anyWalk img c labels with
  | none => simp [h] at actual
  | some pair =>
    obtain ⟨found,n⟩ := pair
    simp [h] at actual
    change (run (outerWorld img) filterCode 3 0 (outerFrame labels c)).map (· 0) = _
    rw [run_advance (by rfl) (outer_first img labels c),run_advance (by rfl) (outer_second labels c found n h)]
    simp [run,filterCode,assignAll,outerDone,ss,actual]

end RegexRel.OneReader.RelationAlphabet
