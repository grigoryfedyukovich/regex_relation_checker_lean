import RegexRel.OneReader.RelationAlphabetBoundaryInit
import RegexRel.OneReader.RelationAlphabetBoundaryInduction

/-! Induction over both actual slice cursors. Exact block fuel is a derived
upper bound; the interpreter never receives the witness path or a membership
answer. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture MatchSizeBuilderCalls RustIntervals
open RustAstAdapter (CheckedSet)
open RustNfaRepresentatives (sortedBoundaries)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem bind_return_map (x : Option α) (f : α → β) :
    x.bind (fun a => some (f a)) = x.map f := by cases x <;> rfl

/-- Whole 22-block alphabet_boundaries function, with arbitrary valid address
and arbitrary finite width-correct label vectors. The old model's sorted
boundaries are obtained from actual pushes, sort, and dedup. -/
theorem boundaries_exact {img : Array String} (gate : boundaryGate img = true) (address : Nat)
    (addressOK : AddressOK address) (labels : List (List Interval))
    (fit : ∀ xs ∈ labels, EndpointFits xs) :
    invokeBoundaries img address labels = some (finishValue (rawBoundaries labels),.released) := by
  have hs : boundariesBody.check img = true ∧ CharSets.checkIntervals img = true := (Bool.and_eq_true_iff.mp gate)
  have code : compile boundariesCapture.text = some boundariesCode := boundariesBody.compiled hs.1
  obtain ⟨u,path,held⟩ := start_loop (img:=img) address addressOK labels
  have frame : OuterFrame ([]++labels) 0 [55296,57344] u := by simpa using held
  obtain ⟨t,ran,value,retired⟩ := outer_loop hs.2 address labels [] [55296,57344] u 0 fit frame
  simp only [invokeBoundaries,gate,guard,ite_true,code,bind,pure,Option.bind_some]
  change (run (world img address) boundariesCode (fuelFor labels) 0 (entry labels)).bind
    (fun t => some (t 0,t allocation)) = _
  have eq : fuelFor labels = [1,20,21,2,3].length+1+(loopFuel labels+6+0) := by simp [fuelFor]; omega
  rw [eq,run_resume [1,20,21,2,3] 0 4 (loopFuel labels+6+0) path,ran]
  simp [value,retired,endpoints,rawBoundaries]

theorem boundaries_model {img : Array String} (gate : boundaryGate img = true) (address : Nat)
    (addressOK : AddressOK address) (labels : List CheckedSet)
    (fit : ∀ xs ∈ labels, EndpointFits xs.val) :
    invokeBoundaries img address (labels.map Subtype.val) = some (natVector (sortedBoundaries labels),.released) := by
  rw [boundaries_exact gate address addressOK _ (by
    intro xs member
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp member
    exact fit ys hy)]
  rfl

end RegexRel.OneReader.RelationAlphabet
