module

public import RegexRel.RustDriftParallelStack

@[expose] public section

/-!
# Numeric operations on parallel driftsort stack arrays

Stage89 projects a completed cell-array replay to run and depth arrays.  Here
the two arrays have their own numeric read and write operations.  A write
updates both arrays at one index, and a push writes the descriptor and depth
at the length of the surviving stack.  Projection commutes with these actual
list updates, including out-of-range updates; initialized-prefix preservation
and successful reads additionally require the stated active-index bounds.

Popping changes the interpreted active prefix without clearing stale slots.
The results concern initialized values and numeric indices.  Raw allocation,
pointer provenance, Rust `MaybeUninit`, and panic/unwind behavior remain
separate execution refinements.
-/

namespace RegexRel.RustDriftParallelOps

open RustDriftDriver RustDriftOuter
open RustDriftStackSlots RustDriftStackReplay RustDriftParallelStack

universe u
variable {T : Type u}

/-- The independently updated source run/depth arrays. -/
abbrev Arrays := RunSlots × DepthSlots

/-- Relate a logical cell array to the two source-shaped arrays. -/
def project (scratch : Nat) (slots : Slots T) : Arrays :=
  (runSlots scratch slots, depthSlots slots)

/-- Both fixed arrays start with no initialized values. -/
def empty : Arrays :=
  (List.replicate 66 none, List.replicate 66 none)

/-- A successful paired read requires an initialized value in each array. -/
def read (arrays : Arrays) (index : Nat) :
    Option (RustDriftScheduler.Run × RustDriftScheduler.Depth) :=
  match arrays.1[index]?, arrays.2[index]? with
  | some (some run), some (some depth) => some (run, depth)
  | _, _ => none

/-- Write the two independently stored components at the same numeric index. -/
def write (arrays : Arrays) (index : Nat) (run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth) : Arrays :=
  (arrays.1.set index (some run), arrays.2.set index (some depth))

/-- Push the collapsed run above the surviving active stack. -/
def push (scratch : Nat) (arrays : Arrays)
    (collapsed : List (TreeCell T) × MergeTree T)
    (incoming : RustDriftScheduler.Depth) : Arrays :=
  write arrays collapsed.1.length (MergeTree.descriptor scratch collapsed.2) incoming

private theorem map_set_commutes {A B : Type*} (f : A → B)
    (values : List A) (index : Nat) (value : A) :
    (values.set index value).map f = (values.map f).set index (f value) := by
  induction values generalizing index with
  | nil => cases index <;> rfl
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index =>
          change f head :: (tail.set index value).map f =
            f head :: ((tail.map f).set index (f value))
          exact congrArg (List.cons (f head)) (ih index)

/-- Cell projection and paired numeric writing commute exactly. -/
theorem project_set (scratch : Nat) (slots : Slots T) (index : Nat)
    (cell : TreeCell T) :
    project scratch (slots.set index (some cell)) =
      write (project scratch slots) index
        (MergeTree.descriptor scratch cell.tree) cell.desiredDepth := by
  apply Prod.ext
  · exact map_set_commutes
      (fun slot : Option (TreeCell T) =>
        slot.map (fun current => MergeTree.descriptor scratch current.tree))
      slots index (some cell)
  · exact map_set_commutes
      (fun slot : Option (TreeCell T) => slot.map (fun current => current.desiredDepth))
      slots index (some cell)

/-- One source-shaped push agrees with the accepted cell-array push. -/
theorem project_push (scratch : Nat) (slots : Slots T)
    (collapsed : List (TreeCell T) × MergeTree T)
    (incoming : RustDriftScheduler.Depth) :
    project scratch (pushCell slots collapsed incoming) =
      push scratch (project scratch slots) collapsed incoming := by
  exact project_set scratch slots collapsed.1.length ⟨collapsed.2, incoming⟩

/-- Projection of the initial uninitialized cell array is the two empty arrays. -/
theorem project_empty (scratch : Nat) :
    project scratch (List.replicate 66 (none : Option (TreeCell T))) = empty := by
  apply Prod.ext <;> simp [project, empty, runSlots, depthSlots]

/-- Both capacities are preserved by every numeric write. -/
theorem write_lengths (arrays : Arrays) (index : Nat) (run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth) :
    (write arrays index run depth).1.length = arrays.1.length ∧
      (write arrays index run depth).2.length = arrays.2.length := by
  simp [write]

/-- A bounded write initializes the exact requested position in both arrays. -/
theorem write_at (arrays : Arrays) (index : Nat) (run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth) (runBound : index < arrays.1.length)
    (depthBound : index < arrays.2.length) :
    (write arrays index run depth).1[index]? = some (some run) ∧
      (write arrays index run depth).2[index]? = some (some depth) := by
  exact ⟨List.getElem?_set_self runBound, List.getElem?_set_self depthBound⟩

/-- A write frames every other array position, including inactive stale cells. -/
theorem write_frames (arrays : Arrays) (index : Nat) (run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth) (query : Nat) (other : query ≠ index) :
    (write arrays index run depth).1[query]? = arrays.1[query]? ∧
      (write arrays index run depth).2[query]? = arrays.2[query]? := by
  exact ⟨List.getElem?_set_ne (Ne.symm other), List.getElem?_set_ne (Ne.symm other)⟩

/-- A bounded write is observed by the independent paired-read operation. -/
theorem read_write (arrays : Arrays) (index : Nat) (run : RustDriftScheduler.Run)
    (depth : RustDriftScheduler.Depth) (runBound : index < arrays.1.length)
    (depthBound : index < arrays.2.length) :
    read (write arrays index run depth) index = some (run, depth) := by
  have written := write_at arrays index run depth runBound depthBound
  simp only [read, written.1, written.2]

/-- The initial parallel arrays represent the empty active stack. -/
theorem empty_initialized (scratch : Nat) :
    ParallelInitialized scratch empty.1 empty.2 ([] : List (TreeCell T)) := by
  refine ⟨by simp [empty], by simp [empty], ?_⟩
  intro index cell active _
  simp at active

private theorem reversed_top (cell : TreeCell T) (stack : List (TreeCell T)) :
    (cell :: stack).reverse[stack.length]? = some cell := by
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

/-- An active cell can be read directly from the separately stored components. -/
theorem read_active {scratch : Nat} {arrays : Arrays} {stack : List (TreeCell T)}
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack)
    (index : Nat) (cell : TreeCell T) (active : index < stack.length)
    (atIndex : stack.reverse[index]? = some cell) :
    read arrays index = some (MergeTree.descriptor scratch cell.tree, cell.desiredDepth) := by
  have observed := initialized.active index cell active atIndex
  simp only [read, observed.1, observed.2]

/-- Both separate top-cell reads are initialized and contain the expected data. -/
theorem top_slots {scratch : Nat} {arrays : Arrays}
    {top : TreeCell T} {rest : List (TreeCell T)}
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 (top :: rest)) :
    arrays.1[rest.length]? = some (some (MergeTree.descriptor scratch top.tree)) ∧
      arrays.2[rest.length]? = some (some top.desiredDepth) := by
  exact initialized.active rest.length top (by simp) (reversed_top top rest)

/-- The top index lies inside each fixed array, as witnessed by its initialized read. -/
theorem top_bounds {scratch : Nat} {arrays : Arrays}
    {top : TreeCell T} {rest : List (TreeCell T)}
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 (top :: rest)) :
    rest.length < arrays.1.length ∧ rest.length < arrays.2.length := by
  have observed := top_slots initialized
  exact ⟨(List.getElem?_eq_some_iff.mp observed.1).choose,
    (List.getElem?_eq_some_iff.mp observed.2).choose⟩

/-- A pop retains both arrays and merely shortens their interpreted active prefix. -/
theorem pop_preserves {scratch : Nat} {arrays : Arrays}
    {top : TreeCell T} {rest : List (TreeCell T)}
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 (top :: rest)) :
    ParallelInitialized scratch arrays.1 arrays.2 rest := by
  refine ⟨initialized.runCapacity, initialized.depthCapacity, ?_⟩
  intro index cell active atIndex
  apply initialized.active index cell (by simp only [List.length_cons]; omega)
  rw [List.reverse_cons,
    List.getElem?_append_left (by simpa only [List.length_reverse] using active)]
  exact atIndex

/-- Writing above the active prefix initializes the new top and preserves all
surviving active cells, independently of any cell-array projection. -/
theorem write_preserves {scratch : Nat} {arrays : Arrays} {stack : List (TreeCell T)}
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 stack)
    (cell : TreeCell T) (room : stack.length < 66) :
    ParallelInitialized scratch
      (write arrays stack.length (MergeTree.descriptor scratch cell.tree) cell.desiredDepth).1
      (write arrays stack.length (MergeTree.descriptor scratch cell.tree) cell.desiredDepth).2
      (cell :: stack) := by
  have runBound : stack.length < arrays.1.length := by
    simpa only [initialized.runCapacity] using room
  have depthBound : stack.length < arrays.2.length := by
    simpa only [initialized.depthCapacity] using room
  refine ⟨by simpa [write] using initialized.runCapacity,
    by simpa [write] using initialized.depthCapacity, ?_⟩
  intro index current active atIndex
  by_cases atTop : index = stack.length
  · subst index
    have currentEq : current = cell :=
      Option.some.inj (atIndex.symm.trans (reversed_top cell stack))
    subst current
    exact write_at arrays stack.length (MergeTree.descriptor scratch cell.tree)
      cell.desiredDepth runBound depthBound
  · have previous : index < stack.length := by
      simp only [List.length_cons] at active
      omega
    have oldIndex : stack.reverse[index]? = some current := by
      have reversedBound : index < stack.reverse.length := by
        rw [List.length_reverse]
        exact previous
      have retained :
          (cell :: stack).reverse[index]? = stack.reverse[index]? := by
        rw [List.reverse_cons]
        exact List.getElem?_append_left reversedBound
      exact retained.symm.trans atIndex
    have observed := initialized.active index current previous oldIndex
    have framed := write_frames arrays stack.length (MergeTree.descriptor scratch cell.tree)
      cell.desiredDepth index atTop
    exact ⟨framed.1.trans observed.1, framed.2.trans observed.2⟩

/-- The independent source push preserves the surviving stack's representation. -/
theorem push_preserves {scratch : Nat} {arrays : Arrays}
    (collapsed : List (TreeCell T) × MergeTree T) (incoming : RustDriftScheduler.Depth)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 collapsed.1)
    (room : collapsed.1.length < 66) :
    ParallelInitialized scratch (push scratch arrays collapsed incoming).1
      (push scratch arrays collapsed incoming).2 (⟨collapsed.2, incoming⟩ :: collapsed.1) := by
  exact write_preserves initialized ⟨collapsed.2, incoming⟩ room

end RegexRel.RustDriftParallelOps
