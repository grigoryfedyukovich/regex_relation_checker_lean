import RegexRel.OneReader.SizeSliceTail

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Each child takes at most thirteen sum-loop blocks, including its call
and all result-selection blocks. The terminal empty iterator takes four.
The caller uses a larger fixed budget 19*(len+1) in the actual world. -/
theorem slice_loop {call : Dispatch} {cost : SliceCost} {root : Nat}
    {path : List Nat} {values : List Val}
    (outside : 100 ≤ root) (cap depth : Nat) (capFit : cap < word) (depthFit : depth+1 < word)
    (calls : SliceCalls call cost root path values cap depth)
    (remaining : List Val) (i total : Nat) (s : Store)
    (shape : values.drop i = remaining) (inv : sliceInv s root path values i total cap depth) :
    Within (sumWorld call) sumCode (13*remaining.length+4) 2 s
      (fun t => t 0 = outcome (sliceSpec cost cap i total remaining)) := by
  induction remaining generalizing i total s with
  | nil =>
    have len := congrArg List.length shape
    simp only [List.length_drop,List.length_nil] at len
    have done : values.length ≤ i := by omega
    exact slice_done outside inv done
  | cons v vs ih =>
    have item : values[i]? = some v := by
      have h := congrArg (fun l : List Val => l[0]?) shape
      simpa [List.getElem?_drop] using h
    have shape' : values.drop (i+1) = vs := by
      have h := congrArg (List.drop 1) shape
      simpa [List.drop_drop,Nat.add_comm] using h
    rw [show 13*(v::vs).length+4 = ((13*vs.length+4)+9)+4 from by simp; omega]
    apply slice_prefix outside inv item depthFit calls
    intro t nextInv saved res
    cases result : cost i with
    | error e =>
      have h : t 17 = err e := by simpa [result,outcome] using res
      simpa [sliceSpec,result,outcome] using
        (Within.widen (show 4 ≤ 13*vs.length+4+9 by omega) (slice_branch_error (call:=call) h))
    | ok n =>
      have h : t 17 = ok n := by simpa [result,outcome] using res
      apply slice_branch_value outside nextInv h saved capFit
      · intro u uInv within
        simpa [sliceSpec,result,within] using ih (i+1) (total+n) u shape' uInv
      · intro tooLarge u out
        simpa [sliceSpec,result,Nat.not_le_of_gt tooLarge,outcome] using out

/-- The actual caller's frame restoration and fixed fuel are included. -/
theorem sum_at_exact (s : Store) (root : Nat) (path : List Nat) (values : List Val)
    (own cap depth : Nat) (call : Dispatch) (cost : SliceCost) (outside : 100 ≤ root)
    (read : sub (s root) path = some (.node "slice" values))
    (capFit : cap < word) (depthFit : depth+1 < word)
    (calls : SliceCalls call cost root path values cap depth) :
    invoke (sumWorld call) sumCode (19*(values.length+1))
      [.nat own,.ref root path,.nat cap,.nat depth] s =
      some (outcome (sliceSpec cost cap 0 own values),s) := by
  have a : Within (sumWorld call) sumCode (13*values.length+4+2) 0
      (frame s [.nat own,.ref root path,.nat cap,.nat depth])
      (fun t => t 0 = outcome (sliceSpec cost cap 0 own values)) :=
    sliceFrame_inv s root path values own cap depth _ call outside read
      (fun t h => slice_loop outside cap depth capFit depthFit calls values 0 own t (by simp) h)
  obtain ⟨t,out,ran⟩ := Within.widen (show 13*values.length+4+2 ≤ 19*(values.length+1) by omega) a
  unfold invoke
  rw [ran]
  simp [out]

end RegexRel.OneReader.SizeRec
