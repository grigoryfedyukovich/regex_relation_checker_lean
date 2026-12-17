module

public import RegexRel.RustMergeSlots

@[expose] public section

/-!
# Retained payload and live ownership in numeric sorting storage

A vacant cell may retain the payload of an earlier owner.  Reading ownership
observes only live cells; releasing a live cell retains its payload.  Checked
input/input and scratch/input transfers require an existing live source and an
existing vacant destination.  Their ownership projections simulate the
accepted numeric merge operations, so occurrence conservation transfers.

This is an explicit value-storage refinement.  Payload is an optional value,
not a byte representation.  Rust allocation, pointer provenance, aliasing,
destructor execution, and panic restoration remain separate obligations.
-/

namespace RegexRel.RustOwnedStorage

universe u
variable {T : Type u}

/-- Vacant storage can retain stale data without granting ownership of it. -/
inductive Cell (T : Type u) where
  | vacant (stale : Option T)
  | live (value : T)

namespace Cell

def payload : Cell T → Option T
  | .vacant stale => stale
  | .live value => some value

def owned : Cell T → Option T
  | .vacant _ => none
  | .live value => some value

/-- Relinquish ownership without clearing the retained payload. -/
def release (cell : Cell T) : Cell T := .vacant cell.payload

@[simp] theorem release_payload (cell : Cell T) :
    cell.release.payload = cell.payload := rfl

@[simp] theorem release_owned (cell : Cell T) :
    cell.release.owned = none := rfl

@[simp] theorem release_live (value : T) :
    (Cell.live value).release = .vacant (some value) := rfl

theorem vacant_payload_unobservable (left right : Option T) :
    (Cell.vacant left).owned = (Cell.vacant right).owned := rfl

end Cell

def projectSlots (slots : List (Cell T)) : List (Option T) := slots.map Cell.owned

@[simp] theorem projectSlots_length (slots : List (Cell T)) :
    (projectSlots slots).length = slots.length := by simp [projectSlots]

theorem projectSlots_get (slots : List (Cell T)) (index : Nat) :
    (projectSlots slots)[index]? = (slots[index]?).map Cell.owned := by
  simp only [projectSlots, List.getElem?_map]

/-- A concrete cell write projects to the corresponding ownership-slot write,
including the unchanged out-of-bounds behavior of `List.set`. -/
theorem projectSlots_set (slots : List (Cell T)) (index : Nat) (cell : Cell T) :
    projectSlots (slots.set index cell) = (projectSlots slots).set index cell.owned := by
  induction slots generalizing index with
  | nil => cases index <;> rfl
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index => exact congrArg (List.cons head.owned) (ih index)

structure Buffer (T : Type u) where
  input : List (Cell T)
  scratch : List (Cell T)

namespace Buffer

def project (buffer : Buffer T) : RustMergeSlots.Buffer T :=
  ⟨projectSlots buffer.input, projectSlots buffer.scratch⟩

def owned (buffer : Buffer T) : List T := buffer.project.owned

def ofList (entries : List T) (capacity : Nat) : Buffer T :=
  ⟨entries.map Cell.live, List.replicate capacity (.vacant none)⟩

theorem project_ofList (entries : List T) (capacity : Nat) :
    (ofList entries capacity).project = RustMergeSlots.Buffer.ofList entries capacity := by
  simp [project, ofList, projectSlots, RustMergeSlots.Buffer.ofList,
    List.map_map, Function.comp_def, Cell.owned]

/-- The update selected after successful input-transfer admission. -/
def inputTransfer (buffer : Buffer T) (source destination : Nat) (value : T) : Buffer T :=
  ⟨(buffer.input.set source (.vacant (some value))).set destination (.live value),
    buffer.scratch⟩

/-- The update selected after successful scratch-transfer admission. -/
def scratchTransfer (buffer : Buffer T) (source destination : Nat) (value : T) : Buffer T :=
  ⟨buffer.input.set destination (.live value),
    buffer.scratch.set source (.vacant (some value))⟩

/-- Missing/vacant sources and missing/live destinations are rejected. -/
def moveInput (buffer : Buffer T) (source destination : Nat) : Option (Buffer T) :=
  match buffer.input[source]?, buffer.input[destination]? with
  | some (.live value), some (.vacant _) =>
      some (buffer.inputTransfer source destination value)
  | _, _ => none

/-- A scratch owner can be transferred only into an existing input hole. -/
def moveScratch (buffer : Buffer T) (source destination : Nat) : Option (Buffer T) :=
  match buffer.scratch[source]?, buffer.input[destination]? with
  | some (.live value), some (.vacant _) =>
      some (buffer.scratchTransfer source destination value)
  | _, _ => none

theorem moveInput_success_iff (buffer result : Buffer T) (source destination : Nat) :
    buffer.moveInput source destination = some result ↔
      ∃ value stale,
        buffer.input[source]? = some (.live value) ∧
        buffer.input[destination]? = some (.vacant stale) ∧
        result = buffer.inputTransfer source destination value := by
  cases hs : buffer.input[source]? with
  | none => simp [moveInput, hs]
  | some sourceCell =>
      cases sourceCell with
      | vacant stale => simp [moveInput, hs]
      | live value =>
          cases hd : buffer.input[destination]? with
          | none => simp [moveInput, hs, hd]
          | some destinationCell =>
              cases destinationCell with
              | live other => simp [moveInput, hs, hd]
              | vacant stale => simp [moveInput, hs, hd, eq_comm]

theorem moveScratch_success_iff (buffer result : Buffer T) (source destination : Nat) :
    buffer.moveScratch source destination = some result ↔
      ∃ value stale,
        buffer.scratch[source]? = some (.live value) ∧
        buffer.input[destination]? = some (.vacant stale) ∧
        result = buffer.scratchTransfer source destination value := by
  cases hs : buffer.scratch[source]? with
  | none => simp [moveScratch, hs]
  | some sourceCell =>
      cases sourceCell with
      | vacant stale => simp [moveScratch, hs]
      | live value =>
          cases hd : buffer.input[destination]? with
          | none => simp [moveScratch, hs, hd]
          | some destinationCell =>
              cases destinationCell with
              | live other => simp [moveScratch, hs, hd]
              | vacant stale => simp [moveScratch, hs, hd, eq_comm]

theorem project_inputTransfer (buffer : Buffer T) (source destination : Nat) (value : T)
    (hsource : buffer.input[source]? = some (.live value)) :
    (buffer.inputTransfer source destination value).project =
      buffer.project.moveInput source destination := by
  simp [project, inputTransfer, projectSlots_set, RustMergeSlots.Buffer.moveInput,
    projectSlots_get, hsource, Cell.owned]

theorem project_scratchTransfer (buffer : Buffer T) (source destination : Nat) (value : T)
    (hsource : buffer.scratch[source]? = some (.live value)) :
    (buffer.scratchTransfer source destination value).project =
      buffer.project.moveScratch source destination := by
  simp [project, scratchTransfer, projectSlots_set, RustMergeSlots.Buffer.moveScratch,
    projectSlots_get, hsource, Cell.owned]

theorem inputTransfer_capacity (buffer : Buffer T) (source destination : Nat) (value : T) :
    (buffer.inputTransfer source destination value).input.length = buffer.input.length ∧
      (buffer.inputTransfer source destination value).scratch.length = buffer.scratch.length := by
  simp [inputTransfer]

theorem scratchTransfer_capacity (buffer : Buffer T) (source destination : Nat) (value : T) :
    (buffer.scratchTransfer source destination value).input.length = buffer.input.length ∧
      (buffer.scratchTransfer source destination value).scratch.length = buffer.scratch.length := by
  simp [scratchTransfer]

theorem inputTransfer_frames (buffer : Buffer T) (source destination index : Nat) (value : T)
    (hsource : index ≠ source) (hdestination : index ≠ destination) :
    (buffer.inputTransfer source destination value).input[index]? = buffer.input[index]? ∧
      (buffer.inputTransfer source destination value).scratch = buffer.scratch := by
  constructor
  · change ((buffer.input.set source (.vacant (some value))).set destination (.live value))[index]? = _
    rw [List.getElem?_set_ne (Ne.symm hdestination), List.getElem?_set_ne (Ne.symm hsource)]
  · rfl

theorem scratchTransfer_frames (buffer : Buffer T) (source destination inputIndex scratchIndex : Nat)
    (value : T) (hi : inputIndex ≠ destination) (hs : scratchIndex ≠ source) :
    (buffer.scratchTransfer source destination value).input[inputIndex]? = buffer.input[inputIndex]? ∧
      (buffer.scratchTransfer source destination value).scratch[scratchIndex]? = buffer.scratch[scratchIndex]? := by
  exact ⟨List.getElem?_set_ne (Ne.symm hi), List.getElem?_set_ne (Ne.symm hs)⟩

/-- A successful transfer leaves the old source payload present but unowned. -/
theorem inputTransfer_cells (buffer : Buffer T) (source destination : Nat) (value : T)
    (stale : Option T) (hs : buffer.input[source]? = some (.live value))
    (hd : buffer.input[destination]? = some (.vacant stale)) :
    (buffer.inputTransfer source destination value).input[source]? = some (.vacant (some value)) ∧
      (buffer.inputTransfer source destination value).input[destination]? = some (.live value) := by
  have distinct : source ≠ destination := by
    intro equal
    subst destination
    rw [hs] at hd
    cases hd
  have sourceBound := (List.getElem?_eq_some_iff.mp hs).choose
  have destinationBound := (List.getElem?_eq_some_iff.mp hd).choose
  constructor
  · change ((buffer.input.set source (.vacant (some value))).set destination (.live value))[source]? = _
    rw [List.getElem?_set_ne (Ne.symm distinct), List.getElem?_set_self sourceBound]
  · change ((buffer.input.set source (.vacant (some value))).set destination (.live value))[destination]? = _
    exact List.getElem?_set_self (by simpa using destinationBound)

theorem scratchTransfer_cells (buffer : Buffer T) (source destination : Nat) (value : T)
    (stale : Option T) (hs : buffer.scratch[source]? = some (.live value))
    (hd : buffer.input[destination]? = some (.vacant stale)) :
    (buffer.scratchTransfer source destination value).scratch[source]? = some (.vacant (some value)) ∧
      (buffer.scratchTransfer source destination value).input[destination]? = some (.live value) := by
  exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hs).choose,
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hd).choose⟩

theorem inputTransfer_owned_perm (buffer : Buffer T) (source destination : Nat) (value : T)
    (stale : Option T) (hs : buffer.input[source]? = some (.live value))
    (hd : buffer.input[destination]? = some (.vacant stale)) :
    (buffer.inputTransfer source destination value).owned.Perm buffer.owned := by
  unfold owned
  rw [project_inputTransfer buffer source destination value hs]
  apply RustMergeSlots.Buffer.moveInput_owned_perm buffer.project source destination value
  · simp [project, projectSlots_get, hs, Cell.owned]
  · simp [project, projectSlots_get, hd, Cell.owned]

theorem scratchTransfer_owned_perm (buffer : Buffer T) (source destination : Nat) (value : T)
    (stale : Option T) (hs : buffer.scratch[source]? = some (.live value))
    (hd : buffer.input[destination]? = some (.vacant stale)) :
    (buffer.scratchTransfer source destination value).owned.Perm buffer.owned := by
  unfold owned
  rw [project_scratchTransfer buffer source destination value hs]
  apply RustMergeSlots.Buffer.moveScratch_owned_perm buffer.project source destination value
  · simp [project, projectSlots_get, hs, Cell.owned]
  · simp [project, projectSlots_get, hd, Cell.owned]

/-- Every accepted input transfer refines the numeric merge operation, keeps
both capacities, preserves owned occurrences, and supplies both access bounds. -/
theorem moveInput_contract (buffer result : Buffer T) (source destination : Nat)
    (step : buffer.moveInput source destination = some result) :
    result.project = buffer.project.moveInput source destination ∧
      result.input.length = buffer.input.length ∧
      result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned ∧
      source < buffer.input.length ∧ destination < buffer.input.length := by
  obtain ⟨value, stale, hs, hd, rfl⟩ :=
    (moveInput_success_iff buffer result source destination).mp step
  have capacity := inputTransfer_capacity buffer source destination value
  exact ⟨project_inputTransfer buffer source destination value hs, capacity.1, capacity.2,
    inputTransfer_owned_perm buffer source destination value stale hs hd,
    (List.getElem?_eq_some_iff.mp hs).choose, (List.getElem?_eq_some_iff.mp hd).choose⟩

/-- Every accepted scratch transfer has the same ownership and bounds contract. -/
theorem moveScratch_contract (buffer result : Buffer T) (source destination : Nat)
    (step : buffer.moveScratch source destination = some result) :
    result.project = buffer.project.moveScratch source destination ∧
      result.input.length = buffer.input.length ∧
      result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned ∧
      source < buffer.scratch.length ∧ destination < buffer.input.length := by
  obtain ⟨value, stale, hs, hd, rfl⟩ :=
    (moveScratch_success_iff buffer result source destination).mp step
  have capacity := scratchTransfer_capacity buffer source destination value
  exact ⟨project_scratchTransfer buffer source destination value hs, capacity.1, capacity.2,
    scratchTransfer_owned_perm buffer source destination value stale hs hd,
    (List.getElem?_eq_some_iff.mp hs).choose, (List.getElem?_eq_some_iff.mp hd).choose⟩

end Buffer
end RegexRel.RustOwnedStorage
