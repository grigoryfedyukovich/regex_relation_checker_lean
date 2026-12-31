import RegexRel.OneReader.SizeSumModel

namespace RegexRel.OneReader.SizeRec

/-- This is the actual interprocedural dispatch of the inherited recursive
size interpreter, factored out solely to instantiate the loop theorem. -/
def actualDispatch (fuel : Nat) : Dispatch := fun name args s =>
  let w := world fuel
  match name,args with
  | "count_states",[r@(.ref _ _),.nat cap,.nat d] => invoke w countCode 49 [r,.nat cap,.nat d] s
  | "sum_states",[.nat own,r@(.ref _ _),.nat cap,.nat d] => do
    let .node "slice" values ← readRef s r | none
    invoke w sumCode (19*(values.length+1)) [.nat own,r,.nat cap,.nat d] s
  | "count_states::{closure#0}",[c,.nat n] => invoke w addJointsCode 2 [c,.nat n] s
  | "count_states::{closure#1}",[c,.nat n] => invoke w addPairCode 2 [c,.nat n] s
  | _,_ => none

theorem actual_world (fuel : Nat) :
    sumWorld (actualDispatch fuel) = world (fuel+1) := rfl

/-- The entire loop in the actual inherited interprocedural size world,
with only the selected child's actual invocation equality remaining.
No synthetic result is substituted by the theorem. -/
theorem sum_actual_exact {img : Array String} (checked : sumCheck img = true)
    (recFuel : Nat) (cost : ChildCost) (values : List Val) (own cap depth : Nat)
    (capFit : cap < word) (depthFit : depth+1 < word)
    (child : ∀ s i v, s sumOwner = .node "slice" values → values[i]? = some v →
      invoke (world recFuel) countCode 49 [.ref sumOwner [i],.nat cap,.nat (depth+1)] s =
        some (outcome (cost v),s)) :
    ∃ fuel, ∀ k,
      (run (world (recFuel+1)) sumCode (fuel+k) 0 (sumFrame values own cap depth)).map (· 0) =
        some (outcome (sumSpec cost cap own values)) := by
  have calls : SumCalls (actualDispatch recFuel) cost values cap depth := by
    intro s i v owner held
    exact child s i v owner held
  obtain ⟨n,h⟩ := sum_exact checked (actualDispatch recFuel) cost values own cap depth capFit depthFit calls
  exact ⟨n,fun k => by simpa [runSum,checked,actual_world] using h k⟩

end RegexRel.OneReader.SizeRec
