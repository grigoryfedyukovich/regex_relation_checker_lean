import RegexRel.OneReader.SizeSumTail

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem sum_loop {call : Dispatch} {cost : ChildCost} {values : List Val}
    (cap depth : Nat) (capFit : cap < word) (depthFit : depth+1 < word)
    (calls : SumCalls call cost values cap depth)
    (remaining : List Val) (i total : Nat) (s : Store)
    (shape : values.drop i = remaining) (inv : sumInv s values i total cap depth) :
    Returns (sumWorld call) sumCode 2 s
      (fun t => t 0 = outcome (sumSpec cost cap total remaining)) := by
  induction remaining generalizing i total s with
  | nil =>
    have len := congrArg List.length shape
    simp only [List.length_drop,List.length_nil] at len
    have done : values.length ≤ i := by omega
    exact sum_done inv done
  | cons v vs ih =>
    have item : values[i]? = some v := by
      have h := congrArg (fun l : List Val => l[0]?) shape
      simpa [List.getElem?_drop] using h
    have shape' : values.drop (i+1) = vs := by
      have h := congrArg (List.drop 1) shape
      simpa [List.drop_drop,Nat.add_comm] using h
    apply sum_prefix inv item depthFit calls
    intro t nextInv saved res
    cases result : cost v with
    | error e =>
      have h : t 17 = err e := by simpa [result,outcome] using res
      simpa [sumSpec,result,outcome] using (sum_branch_error (call:=call) h)
    | ok n =>
      have h : t 17 = ok n := by simpa [result,outcome] using res
      apply sum_branch_value nextInv h saved capFit
      · intro u uInv within
        simpa [sumSpec,result,within] using ih (i+1) (total+n) u shape' uInv
      · intro tooLarge u out
        simpa [sumSpec,result,Nat.not_le_of_gt tooLarge,outcome] using out

/-- Full compiled loop result on an arbitrary finite slice. The only
first-party premise is the actual child count call contract. It covers
success, child error, checked_add overflow, and cap refusal. -/
theorem sum_exact {img : Array String} (checked : sumCheck img = true)
    (call : Dispatch) (cost : ChildCost) (values : List Val)
    (own cap depth : Nat) (capFit : cap < word) (depthFit : depth+1 < word)
    (calls : SumCalls call cost values cap depth) :
    ∃ fuel, ∀ extra, runSum img (fuel+extra) call values own cap depth =
      some (outcome (sumSpec cost cap own values)) := by
  have h := sumFrame_inv values own cap depth call
    (P := fun t => t 0 = outcome (sumSpec cost cap own values))
    (fun s inv => sum_loop cap depth capFit depthFit calls values 0 own s (by simp) inv)
  obtain ⟨n,t,out,ran⟩ := h
  exact ⟨n,fun k => by simp [runSum,checked,ran k,out]⟩

end RegexRel.OneReader.SizeRec
