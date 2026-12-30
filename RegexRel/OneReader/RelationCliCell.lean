import RegexRel.OneReader.Cell
import RegexRel.OneReader.RelationCliOrientation

/-! Actual constructor and shared read-only accessor. A successful accessor
returns its copied value, the restored owner, the retired guard and the
failed post-drop reference read. Neither adapter offers mutable borrow. -/
namespace RegexRel.OneReader.RelationCli
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def newFrame (inner direction : Val) : Store := ((show Store from fun _ => Val.released).set 1 inner).set 2 direction
def selectionFrame (owner : Val) : Store := ((show Store from fun _ => Val.released).set 10 owner).set 1 (.ref 10 [])
def invokeNew (img : Array String) (inner direction : Val) : Option Val :=
  (Cell.runChecked Cell.newCapture img 2 (newFrame inner direction)).map (· 0)
def invokeSelection (img : Array String) (caller : Store) (r : Val) :
    Option (Val × Val × Val × Option Val) := do
  let (some _,owner) ← receiver caller r | none
  (Cell.runChecked Cell.selectionCapture img 5 (selectionFrame owner)).map Cell.observeAccessor

theorem new_exact {img : Array String} (gate : Cell.newCapture.check img = true)
    (inner direction : Val) :
    invokeNew img inner direction = some (Cell.backendValue inner direction .free none) := by
  rw [invokeNew,Cell.runChecked_eq _ _ _ _ gate]
  exact Cell.new_exact (fun _ => .released) inner direction

theorem selection_exact {img caller r inner direction tag choice} (gate : Cell.selectionCapture.check img = true)
    (owner : receiver caller r = some (some tag,Cell.backendValue inner direction .free choice)) :
    invokeSelection img caller r = some (Cell.selection choice,Cell.backendValue inner direction .free choice,.released,none) := by
  rw [invokeSelection,owner]
  change (Cell.runChecked Cell.selectionCapture img 5 (selectionFrame (Cell.backendValue inner direction .free choice))).map Cell.observeAccessor = _
  rw [Cell.runChecked_eq _ _ _ _ gate]
  exact Cell.orientation_selection_exact (fun _ => .released) inner direction .free choice (by decide)

theorem constructor_no_mutable (inner direction : Val) :
    Cell.trace [.borrow,.dereference,.dropGuard] .free = some .free ∧
    Cell.service Cell.borrowMutName [inner,direction] (newFrame inner direction) = none := by
  exact ⟨rfl,Cell.mutable_borrow_refused _ _⟩

end RegexRel.OneReader.RelationCli
