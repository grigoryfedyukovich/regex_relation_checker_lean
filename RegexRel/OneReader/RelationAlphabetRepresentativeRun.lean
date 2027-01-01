import RegexRel.OneReader.RelationAlphabetRepresentatives

/-! The actual representative wrapper's six block path, factored from the
nested loop proof so the callback and allocation obligations can be discharged
independently. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture MatchSizeBuilderCalls RustIntervals
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) : s.set k v j = s j := by simp [Store.set,ne]

def rep1 (labels : List (List Interval)) (ns : List Nat) : Store := (entry labels).set 5 (natVector ns)
def rep2 (labels : List (List Interval)) (ns : List Nat) : Store := (rep1 labels ns).set 4 (.node "IterU32" (ns.map .nat))
def rep3 (labels : List (List Interval)) (ns : List Nat) : Store := (rep2 labels ns).set 3 (.node "FilterMapChar" (ns.map .nat))
def rep4 (labels : List (List Interval)) (ns : List Nat) : Store :=
  ((rep3 labels ns).set 6 (.node setsClosure [.ref root []])).set 2
    (.node "FilterChar" [.node "FilterMapChar" (ns.map .nat),.ref root []])
def rep5 (labels : List (List Interval)) (ns : List Nat) : Store :=
  (rep4 labels ns).set 0 (charVector (modelChars labels ns))

local macro "step_simp" : tactic => `(tactic|
  simp [advance,representativesCode,representativeWorld,entry,rep1,rep2,rep3,rep4,rep5,ss,so,root,
    labelVector,natVector,charVector,setsClosure,fromU32Name,fromU32Token,readPlain,receiver,assignAll,Rhs.eval,Arg.eval,
    load,store,locate,walk,sub,put,End.next, *])

private theorem rep_first {img : Array String} (address : Nat) (labels : List (List Interval)) (ns : List Nat)
    (bounds : invokeBoundaries img address labels = some (natVector ns,.released)) :
    advance (representativeWorld img address) representativesCode[0] (entry labels) = some (1,rep1 labels ns) := by
  have decoded : readLabels (.node "slice" (labels.map CharSets.charset)) = some labels := readLabels_exact labels
  step_simp

private theorem rep_second (img : Array String) (address : Nat) (labels : List (List Interval)) (ns : List Nat) :
    advance (representativeWorld img address) representativesCode[1] (rep1 labels ns) = some (2,rep2 labels ns) := by
  step_simp

private theorem rep_third (img : Array String) (address : Nat) (labels : List (List Interval)) (ns : List Nat) :
    advance (representativeWorld img address) representativesCode[2] (rep2 labels ns) = some (3,rep3 labels ns) := by
  step_simp

private theorem rep_fourth (img : Array String) (address : Nat) (labels : List (List Interval)) (ns : List Nat) :
    advance (representativeWorld img address) representativesCode[3] (rep3 labels ns) = some (4,rep4 labels ns) := by
  step_simp

private theorem rep_fifth {img : Array String} (address : Nat) (labels : List (List Interval)) (ns : List Nat)
    (filterOk : filterBody.check img = true) (innerOk : containsBody.check img = true)
    (containsOk : CharSets.checkContains img = true) (fit : ∀ xs ∈ labels, xs.length < 2^64) :
    advance (representativeWorld img address) representativesCode[4] (rep4 labels ns) = some (5,rep5 labels ns) := by
  have decoded : readLabels (.node "slice" (labels.map CharSets.charset)) = some labels := readLabels_exact labels
  have collected := collect_exact filterOk innerOk containsOk labels fit ns
  step_simp

theorem representative_run {img : Array String} (gate : representativeGate img = true)
    (address : Nat) (labels : List (List Interval)) (ns : List Nat)
    (fit : ∀ xs ∈ labels, xs.length < 2^64)
    (bounds : invokeBoundaries img address labels = some (natVector ns,.released)) :
    invokeRepresentatives img address labels = some (charVector (modelChars labels ns)) := by
  have parts : representativesBody.check img = true ∧ boundaryGate img = true ∧
      filterBody.check img = true ∧ containsBody.check img = true ∧ CharSets.checkContains img = true := by
    simp only [representativeGate,callbackGate,Bool.and_eq_true,and_assoc] at gate
    exact ⟨gate.1,gate.2.1,gate.2.2.2.1,gate.2.2.1,gate.2.2.2.2⟩
  simp only [invokeRepresentatives,gate,ite_true,representativesBody.invoke_eq parts.1]
  change (run (representativeWorld img address) representativesCode 6 0 (entry labels)).map (· 0) = _
  rw [run_advance (by rfl) (rep_first address labels ns bounds),run_advance (by rfl) (rep_second img address labels ns),
    run_advance (by rfl) (rep_third img address labels ns),run_advance (by rfl) (rep_fourth img address labels ns),
    run_advance (by rfl) (rep_fifth address labels ns parts.2.2.1 parts.2.2.2.1 parts.2.2.2.2 fit)]
  rfl

end RegexRel.OneReader.RelationAlphabet
