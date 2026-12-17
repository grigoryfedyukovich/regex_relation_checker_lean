module

public import RegexRel.RustOwnedBulk
public import RegexRel.RustMergeReplayNormalize

@[expose] public section

/-!
# Checked complete merge execution with retained source payload

The interpreter loads values from live cells in the current input and scratch
buffers.  Comparison events recompute the comparator result from those loads;
the recorded values do not supply values to any write.  Save, transfer, and
restoration operations are checked before they update storage.

The generated merge trace always passes these checks.  Its complete execution
and every prefix preserve both capacities and all owned occurrences.  A refused
merge has the accepted generator's empty trace and leaves the buffer unchanged;
the exact full-Debug sorting theorem retains the ordered-halves and scratch
capacity premises.  Released scratch cells may retain stale payload.

This proves successful value-storage execution of the accepted operation trace.
The trace generator still supplies control flow.  Raw bytes, pointer provenance,
allocation, destructor execution, and panic restoration remain separate.
-/

namespace RegexRel.RustOwnedMergeReplay

open RustOwnedStorage

universe u
variable {T : Type u}

/-- Vacant cells, including cells with retained payload, cannot be read as live. -/
def read (buffer : Buffer T) (scratch : Bool) (index : Nat) : Option T :=
  if scratch then (buffer.scratch[index]?).bind Cell.owned
  else (buffer.input[index]?).bind Cell.owned

theorem read_project (buffer : Buffer T) (scratch : Bool) (index : Nat) :
    read buffer scratch index = RustMergeReplay.read buffer.project scratch index := by
  cases scratch with
  | false =>
      change (buffer.input[index]?).bind Cell.owned =
        ((projectSlots buffer.input)[index]?).join
      rw [projectSlots_get]
      cases buffer.input[index]? <;> rfl
  | true =>
      change (buffer.scratch[index]?).bind Cell.owned =
        ((projectSlots buffer.scratch)[index]?).join
      rw [projectSlots_get]
      cases buffer.scratch[index]? <;> rfl

/-- Checked operations inspect current storage.  The comparison payload fields
are observations only, and the Boolean answer is checked against a fresh call. -/
def apply (less : T → T → Bool) (buffer : Buffer T) :
    RustMergeReplay.Op T → Option (Buffer T)
  | .compare rs ri ls li _ _ answer =>
      match read buffer rs ri, read buffer ls li with
      | some right, some left =>
          if less right left = answer then some buffer else none
      | _, _ => none
  | .save source count => RustOwnedBulk.save buffer source count
  | .moveScratch source destination => buffer.moveScratch source destination
  | .moveInput source destination => buffer.moveInput source destination
  | .restore source destination count =>
      RustOwnedBulk.restore buffer source destination count

/-- Every numerically valid step is admitted by the independent checked cell
operation, and its result has exactly the accepted ownership projection. -/
theorem valid_apply (less : T → T → Bool) (buffer : Buffer T)
    (op : RustMergeReplay.Op T) (h : RustMergeReplay.Valid less buffer.project op) :
    ∃ result, apply less buffer op = some result ∧
      result.project = RustMergeReplay.apply buffer.project op := by
  cases op with
  | compare rs ri ls li right left answer =>
      obtain ⟨hr, hl, ha⟩ := h
      have hr' : read buffer rs ri = some right :=
        (read_project buffer rs ri).trans hr
      have hl' : read buffer ls li = some left :=
        (read_project buffer ls li).trans hl
      refine ⟨buffer, ?_, rfl⟩
      simp only [apply, hr', hl', if_pos ha.symm]
  | save source count =>
      exact RustOwnedBulk.valid_save buffer source count h.1 h.2
  | moveScratch source destination =>
      exact RustOwnedBulk.valid_moveScratch buffer source destination h
  | moveInput source destination =>
      exact RustOwnedBulk.valid_moveInput buffer source destination h
  | restore source destination count =>
      exact RustOwnedBulk.valid_restore buffer source destination count h.1 h.2

/-- Stop on the first rejected operation; values are carried only by the
current cell buffers, not by the operation trace's comparison observations. -/
def replay (less : T → T → Bool) (buffer : Buffer T) :
    List (RustMergeReplay.Op T) → Option (Buffer T)
  | [] => some buffer
  | op :: ops =>
      match apply less buffer op with
      | none => none
      | some next => replay less next ops

@[simp] theorem replay_nil (less : T → T → Bool) (buffer : Buffer T) :
    replay less buffer [] = some buffer := rfl

theorem valid_replay (less : T → T → Bool) (buffer : Buffer T)
    (ops : List (RustMergeReplay.Op T))
    (h : RustMergeReplay.ValidTrace less buffer.project ops) :
    ∃ result, replay less buffer ops = some result ∧
      result.project = RustMergeReplay.replay buffer.project ops := by
  induction ops generalizing buffer with
  | nil => exact ⟨buffer, rfl, rfl⟩
  | cons op ops ih =>
      obtain ⟨next, hstep, hproject⟩ := valid_apply less buffer op h.1
      have htail : RustMergeReplay.ValidTrace less next.project ops := by
        rw [hproject]
        exact h.2
      obtain ⟨result, hrun, hresult⟩ := ih next htail
      refine ⟨result, ?_, ?_⟩
      · simp only [replay, hstep, hrun]
      · exact hresult.trans
          (congrArg (fun b => RustMergeReplay.replay b ops) hproject)

theorem valid_replay_contract (less : T → T → Bool) (buffer : Buffer T)
    (ops : List (RustMergeReplay.Op T))
    (h : RustMergeReplay.ValidTrace less buffer.project ops) :
    ∃ result, replay less buffer ops = some result ∧
      result.project = RustMergeReplay.replay buffer.project ops ∧
      result.input.length = buffer.input.length ∧
      result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned := by
  obtain ⟨result, hrun, hproject⟩ := valid_replay less buffer ops h
  have hlength := RustMergeReplay.validTrace_replay_lengths less buffer.project ops h
  have howned := RustMergeReplay.validTrace_replay_owned_perm less buffer.project ops h
  refine ⟨result, hrun, hproject, ?_, ?_, ?_⟩
  · have hi : result.project.input.length = buffer.project.input.length := by
      rw [hproject]
      exact hlength.1
    simpa only [Buffer.project, projectSlots_length] using hi
  · have hs : result.project.scratch.length = buffer.project.scratch.length := by
      rw [hproject]
      exact hlength.2
    simpa only [Buffer.project, projectSlots_length] using hs
  · change result.project.owned.Perm buffer.project.owned
    rw [hproject]
    exact howned

def execute (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) : Option (Buffer T) :=
  replay less (Buffer.ofList entries scratchLength)
    (RustMergeReplay.trace less scratchLength mid entries)

/-- The actual merge generator supplies all admission premises.  No trace
validity or caller-supplied successful-execution hypothesis is required. -/
theorem execute_success (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) :
    ∃ result, execute less scratchLength mid entries = some result ∧
      result.project = RustMergeReplay.execute less scratchLength mid entries := by
  have hv : RustMergeReplay.ValidTrace less (Buffer.ofList entries scratchLength).project
      (RustMergeReplay.trace less scratchLength mid entries) := by
    rw [Buffer.project_ofList]
    exact RustMergeReplay.trace_valid less scratchLength mid entries
  obtain ⟨result, hrun, hproject⟩ := valid_replay less
    (Buffer.ofList entries scratchLength)
    (RustMergeReplay.trace less scratchLength mid entries) hv
  refine ⟨result, hrun, ?_⟩
  unfold RustMergeReplay.execute
  rw [Buffer.project_ofList] at hproject
  exact hproject

/-- Every result returned by the generated trace has the accepted numeric
merge result, using the uniqueness of an `Option` result. -/
theorem execute_project (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) (result : Buffer T)
    (h : execute less scratchLength mid entries = some result) :
    result.project = RustMergeReplay.execute less scratchLength mid entries := by
  obtain ⟨checked, hchecked, hproject⟩ := execute_success less scratchLength mid entries
  have heq : checked = result := Option.some.inj (hchecked.symm.trans h)
  exact heq ▸ hproject

/-- Complete checked merge execution preserves capacities and owned
occurrences.  In the refused case this includes the unchanged input. -/
theorem execute_contract (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) :
    ∃ result, execute less scratchLength mid entries = some result ∧
      result.project = RustMergeSlots.Buffer.ofList
        (RustMergeRuns.run less scratchLength mid entries).output scratchLength ∧
      result.input.length = entries.length ∧
      result.scratch.length = scratchLength ∧
      result.owned.Perm entries := by
  have hv : RustMergeReplay.ValidTrace less (Buffer.ofList entries scratchLength).project
      (RustMergeReplay.trace less scratchLength mid entries) := by
    rw [Buffer.project_ofList]
    exact RustMergeReplay.trace_valid less scratchLength mid entries
  obtain ⟨result, hrun, hproject, hi, hs, hp⟩ := valid_replay_contract less
    (Buffer.ofList entries scratchLength)
    (RustMergeReplay.trace less scratchLength mid entries) hv
  refine ⟨result, hrun, ?_, ?_, ?_, ?_⟩
  · have hexact : result.project =
        RustMergeReplay.execute less scratchLength mid entries := by
      unfold RustMergeReplay.execute
      rw [Buffer.project_ofList] at hproject
      exact hproject
    exact hexact.trans (RustMergeReplay.execute_eq less scratchLength mid entries)
  · simpa only [Buffer.ofList, List.length_map] using hi
  · simpa only [Buffer.ofList, List.length_replicate] using hs
  · simpa only [Buffer.owned, Buffer.project_ofList,
      RustMergeSlots.Buffer.ofList_owned] using hp

theorem execute_refused (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T)
    (hguard : mid = 0 ∨ entries.length ≤ mid ∨
      scratchLength < min mid (entries.length - mid)) :
    execute less scratchLength mid entries = some (Buffer.ofList entries scratchLength) := by
  unfold execute
  rw [RustMergeReplay.trace_refused less scratchLength mid entries hguard]
  rfl

/-- Every generated prefix passes the checked interpreter, including prefixes
ending after save or before final restoration. -/
theorem prefix_contract (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) (count : Nat) :
    ∃ result, replay less (Buffer.ofList entries scratchLength)
        ((RustMergeReplay.trace less scratchLength mid entries).take count) = some result ∧
      result.project = RustMergeReplay.replay
        (RustMergeSlots.Buffer.ofList entries scratchLength)
        ((RustMergeReplay.trace less scratchLength mid entries).take count) ∧
      result.input.length = entries.length ∧
      result.scratch.length = scratchLength ∧
      result.owned.Perm entries := by
  have hv : RustMergeReplay.ValidTrace less (Buffer.ofList entries scratchLength).project
      ((RustMergeReplay.trace less scratchLength mid entries).take count) := by
    rw [Buffer.project_ofList]
    exact RustMergeReplay.validTrace_take less
      (RustMergeSlots.Buffer.ofList entries scratchLength)
      (RustMergeReplay.trace less scratchLength mid entries)
      (RustMergeReplay.trace_valid less scratchLength mid entries) count
  obtain ⟨result, hrun, hproject, hi, hs, hp⟩ := valid_replay_contract less
    (Buffer.ofList entries scratchLength)
    ((RustMergeReplay.trace less scratchLength mid entries).take count) hv
  refine ⟨result, hrun, ?_, ?_, ?_, ?_⟩
  · simpa only [Buffer.project_ofList] using hproject
  · simpa only [Buffer.ofList, List.length_map] using hi
  · simpa only [Buffer.ofList, List.length_replicate] using hs
  · simpa only [Buffer.owned, Buffer.project_ofList,
      RustMergeSlots.Buffer.ofList_owned] using hp

open RustAstAdapter (Expr)
open RustDebugFullNormalize (Ordered)

/-- Ordered halves and adequate scratch give the exact canonical full-Debug
input as live cells.  Scratch has no ownership, even if payload remains. -/
theorem execute_eq_sort (scratchLength mid : Nat) (entries : List Expr)
    (hl : (entries.take mid).Pairwise Ordered)
    (hr : (entries.drop mid).Pairwise Ordered)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    ∃ result, execute RustInsertionSortNormalize.less scratchLength mid entries = some result ∧
      result.input = (RustDebugFullNormalize.sort entries).map Cell.live ∧
      projectSlots result.scratch = List.replicate scratchLength none := by
  obtain ⟨result, hrun, hproject⟩ :=
    execute_success RustInsertionSortNormalize.less scratchLength mid entries
  have hsort : result.project = RustMergeSlots.Buffer.ofList
      (RustDebugFullNormalize.sort entries) scratchLength :=
    hproject.trans
      (RustMergeReplayNormalize.execute_eq_sort scratchLength mid entries hl hr hspace)
  have hi : projectSlots result.input =
      (RustDebugFullNormalize.sort entries).map some :=
    congrArg (fun b : RustMergeSlots.Buffer Expr => b.input) hsort
  have hs : projectSlots result.scratch = List.replicate scratchLength none :=
    congrArg (fun b : RustMergeSlots.Buffer Expr => b.scratch) hsort
  exact ⟨result, hrun,
    RustOwnedBulk.projectSlots_eq_map_live result.input (RustDebugFullNormalize.sort entries) hi,
    hs⟩

end RegexRel.RustOwnedMergeReplay
