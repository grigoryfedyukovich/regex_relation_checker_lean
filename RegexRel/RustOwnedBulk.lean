module

public import RegexRel.RustOwnedStorage
public import RegexRel.RustMergeReplay

@[expose] public section

/-!
# Checked bulk transfers with retained source payload

Saving and restoration read their source cells from the current buffer.  The
destination receives that slice, while the source cells release ownership and
retain their payload.  Admission checks only numeric bounds and live/vacant
constructors, so no equality test on stored values is required.

The projection lemmas relate these executable cell operations to the accepted
numeric merge operations.  Their converse admission lemmas make an already
valid numeric operation executable on every cell buffer with that projection.
This is a value-storage model; raw bytes, pointers and unwinding are separate.
-/

namespace RegexRel.RustOwnedBulk

open RustOwnedStorage

universe u
variable {T : Type u}

/-- Constructor checks do not inspect or compare the stored values. -/
def allLive : List (Cell T) → Bool
  | [] => true
  | .live _ :: rest => allLive rest
  | .vacant _ :: _ => false

def allVacant : List (Cell T) → Bool
  | [] => true
  | .vacant _ :: rest => allVacant rest
  | .live _ :: _ => false

theorem allLive_map_live (values : List T) :
    allLive (values.map Cell.live) = true := by
  induction values with
  | nil => rfl
  | cons value values ih => exact ih

theorem allLive_values (slots : List (Cell T)) :
    allLive slots = true → ∃ values : List T, slots = values.map Cell.live := by
  induction slots with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons cell rest ih =>
      cases cell with
      | vacant stale => intro h; simp [allLive] at h
      | live value =>
          intro h
          obtain ⟨values, hvalues⟩ := ih h
          exact ⟨value :: values, congrArg (List.cons (Cell.live value)) hvalues⟩

theorem projectSlots_append (first second : List (Cell T)) :
    projectSlots (first ++ second) = projectSlots first ++ projectSlots second := by
  simp only [projectSlots, List.map_append]

theorem projectSlots_take (slots : List (Cell T)) (count : Nat) :
    projectSlots (slots.take count) = (projectSlots slots).take count := by
  simp only [projectSlots, List.map_take]

theorem projectSlots_drop (slots : List (Cell T)) (count : Nat) :
    projectSlots (slots.drop count) = (projectSlots slots).drop count := by
  simp only [projectSlots, List.map_drop]

theorem projectSlots_map_live (values : List T) :
    projectSlots (values.map Cell.live) = values.map some := by
  simp only [projectSlots, List.map_map, Function.comp_def, Cell.owned]

/-- A fully owned projection uniquely determines all its concrete live cells. -/
theorem projectSlots_eq_map_live (slots : List (Cell T)) (values : List T)
    (h : projectSlots slots = values.map some) :
    slots = values.map Cell.live := by
  induction slots generalizing values with
  | nil =>
      cases values with
      | nil => rfl
      | cons value values => simp [projectSlots] at h
  | cons cell rest ih =>
      cases values with
      | nil => simp [projectSlots] at h
      | cons value values =>
          cases cell with
          | vacant stale => simp [projectSlots, Cell.owned] at h
          | live current =>
              have hp : current = value ∧ projectSlots rest = values.map some := by
                simpa [projectSlots, Cell.owned] using h
              simp only [List.map_cons, hp.1, ih values hp.2]

theorem projectSlots_get_live (slots : List (Cell T)) (index : Nat) (value : T)
    (h : (projectSlots slots)[index]? = some (some value)) :
    slots[index]? = some (.live value) := by
  rw [projectSlots_get] at h
  cases hs : slots[index]? with
  | none => simp [hs] at h
  | some cell =>
      cases cell with
      | vacant stale => simp [hs, Cell.owned] at h
      | live current =>
          have hv : current = value := by simpa [hs, Cell.owned] using h
          simp [hs, hv]

theorem projectSlots_get_vacant (slots : List (Cell T)) (index : Nat)
    (h : (projectSlots slots)[index]? = some none) :
    ∃ stale, slots[index]? = some (.vacant stale) := by
  rw [projectSlots_get] at h
  cases hs : slots[index]? with
  | none => simp [hs] at h
  | some cell =>
      cases cell with
      | vacant stale => exact ⟨stale, by simp [hs]⟩
      | live value => simp [hs, Cell.owned] at h

theorem allVacant_iff (slots : List (Cell T)) :
    allVacant slots = true ↔ projectSlots slots = List.replicate slots.length none := by
  induction slots with
  | nil => simp [allVacant, projectSlots]
  | cons cell rest ih =>
      cases cell with
      | vacant stale =>
          simpa [allVacant, projectSlots, Cell.owned, List.replicate_succ] using ih
      | live value =>
          simp [allVacant, projectSlots, Cell.owned, List.replicate_succ]

theorem projectSlots_release (slots : List (Cell T)) :
    projectSlots (slots.map Cell.release) = List.replicate slots.length none := by
  induction slots with
  | nil => rfl
  | cons cell rest ih =>
      change none :: projectSlots (rest.map Cell.release) =
        none :: List.replicate rest.length none
      rw [ih]

/-- Relinquishing an entire slice preserves every retained payload in order. -/
theorem release_payloads (slots : List (Cell T)) :
    (slots.map Cell.release).map Cell.payload = slots.map Cell.payload := by
  simp only [List.map_map, Function.comp_def, Cell.release_payload]

theorem ownedRange_iff (slots : List (Cell T)) (start count : Nat) :
    RustMergeReplay.OwnedRange (projectSlots slots) start count ↔
      start + count ≤ slots.length ∧ allLive ((slots.drop start).take count) = true := by
  constructor
  · rintro ⟨hbound, values, hlength, hsegment⟩
    have hc : (slots.drop start).take count = values.map Cell.live :=
      projectSlots_eq_map_live _ values
        (by simpa only [projectSlots_take, projectSlots_drop] using hsegment)
    refine ⟨by simpa only [projectSlots_length] using hbound, ?_⟩
    rw [hc]
    exact allLive_map_live values
  · rintro ⟨hbound, hlive⟩
    obtain ⟨values, hvalues⟩ := allLive_values _ hlive
    have hlength : ((slots.drop start).take count).length = count := by
      simp only [List.length_take, List.length_drop]
      omega
    refine ⟨by simpa only [projectSlots_length] using hbound, values, ?_, ?_⟩
    · have hv := congrArg List.length hvalues
      simp only [List.length_map] at hv
      exact hv.symm.trans hlength
    · have hp := congrArg projectSlots hvalues
      simpa only [projectSlots_take, projectSlots_drop, projectSlots_map_live] using hp

theorem holeRange_iff (slots : List (Cell T)) (start count : Nat) :
    RustMergeReplay.HoleRange (projectSlots slots) start count ↔
      start + count ≤ slots.length ∧ allVacant ((slots.drop start).take count) = true := by
  constructor
  · rintro ⟨hbound, hsegment⟩
    have hb : start + count ≤ slots.length := by
      simpa only [projectSlots_length] using hbound
    have hlength : ((slots.drop start).take count).length = count := by
      simp only [List.length_take, List.length_drop]
      omega
    refine ⟨hb, (allVacant_iff _).mpr ?_⟩
    simpa only [projectSlots_take, projectSlots_drop, hlength] using hsegment
  · rintro ⟨hbound, hvacant⟩
    have hlength : ((slots.drop start).take count).length = count := by
      simp only [List.length_take, List.length_drop]
      omega
    refine ⟨by simpa only [projectSlots_length] using hbound, ?_⟩
    simpa only [projectSlots_take, projectSlots_drop, hlength] using
      (allVacant_iff _).mp hvacant

/-- Save the current input slice; the old input payload remains present. -/
def saveTransfer (buffer : RustOwnedStorage.Buffer T) (source count : Nat) :
    RustOwnedStorage.Buffer T :=
  let moved := (buffer.input.drop source).take count
  ⟨buffer.input.take source ++ moved.map Cell.release ++ buffer.input.drop (source + count),
    moved ++ buffer.scratch.drop count⟩

/-- Restore the current scratch slice; its old scratch payload remains present. -/
def restoreTransfer (buffer : RustOwnedStorage.Buffer T) (source destination count : Nat) :
    RustOwnedStorage.Buffer T :=
  let moved := (buffer.scratch.drop source).take count
  ⟨buffer.input.take destination ++ moved ++ buffer.input.drop (destination + count),
    buffer.scratch.take source ++ moved.map Cell.release ++ buffer.scratch.drop (source + count)⟩

def save (buffer : RustOwnedStorage.Buffer T) (source count : Nat) :
    Option (RustOwnedStorage.Buffer T) :=
  if source + count ≤ buffer.input.length ∧ count ≤ buffer.scratch.length ∧
      allLive ((buffer.input.drop source).take count) = true ∧
      allVacant (buffer.scratch.take count) = true then
    some (saveTransfer buffer source count)
  else none

def restore (buffer : RustOwnedStorage.Buffer T) (source destination count : Nat) :
    Option (RustOwnedStorage.Buffer T) :=
  if source + count ≤ buffer.scratch.length ∧ destination + count ≤ buffer.input.length ∧
      allLive ((buffer.scratch.drop source).take count) = true ∧
      allVacant ((buffer.input.drop destination).take count) = true then
    some (restoreTransfer buffer source destination count)
  else none

theorem save_success_iff (buffer result : RustOwnedStorage.Buffer T) (source count : Nat) :
    save buffer source count = some result ↔
      source + count ≤ buffer.input.length ∧ count ≤ buffer.scratch.length ∧
      allLive ((buffer.input.drop source).take count) = true ∧
      allVacant (buffer.scratch.take count) = true ∧
      result = saveTransfer buffer source count := by
  unfold save
  split <;> rename_i h
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, heq.symm⟩
    · intro hg
      exact hg.2.2.2.2.symm
  · constructor
    · intro heq; cases heq
    · intro hg
      exact (h ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩).elim

theorem restore_success_iff (buffer result : RustOwnedStorage.Buffer T)
    (source destination count : Nat) :
    restore buffer source destination count = some result ↔
      source + count ≤ buffer.scratch.length ∧ destination + count ≤ buffer.input.length ∧
      allLive ((buffer.scratch.drop source).take count) = true ∧
      allVacant ((buffer.input.drop destination).take count) = true ∧
      result = restoreTransfer buffer source destination count := by
  unfold restore
  split <;> rename_i h
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, heq.symm⟩
    · intro hg
      exact hg.2.2.2.2.symm
  · constructor
    · intro heq; cases heq
    · intro hg
      exact (h ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩).elim

theorem project_saveTransfer (buffer : RustOwnedStorage.Buffer T) (source count : Nat)
    (hsource : source + count ≤ buffer.input.length) :
    (saveTransfer buffer source count).project = buffer.project.save source count := by
  have hlength : ((buffer.input.drop source).take count).length = count := by
    simp only [List.length_take, List.length_drop]
    omega
  simp only [saveTransfer, RustOwnedStorage.Buffer.project, RustMergeSlots.Buffer.save,
    projectSlots_append, projectSlots_release, projectSlots_take, projectSlots_drop, hlength]

theorem project_restoreTransfer (buffer : RustOwnedStorage.Buffer T)
    (source destination count : Nat) (hsource : source + count ≤ buffer.scratch.length) :
    (restoreTransfer buffer source destination count).project =
      buffer.project.restore source destination count := by
  have hlength : ((buffer.scratch.drop source).take count).length = count := by
    simp only [List.length_take, List.length_drop]
    omega
  simp only [restoreTransfer, RustOwnedStorage.Buffer.project, RustMergeSlots.Buffer.restore,
    projectSlots_append, projectSlots_release, projectSlots_take, projectSlots_drop, hlength]

theorem saveTransfer_capacity (buffer : RustOwnedStorage.Buffer T) (source count : Nat)
    (hsource : source + count ≤ buffer.input.length) (hdestination : count ≤ buffer.scratch.length) :
    (saveTransfer buffer source count).input.length = buffer.input.length ∧
      (saveTransfer buffer source count).scratch.length = buffer.scratch.length := by
  constructor <;>
    simp only [saveTransfer, List.length_append, List.length_map, List.length_take, List.length_drop] <;>
    omega

theorem restoreTransfer_capacity (buffer : RustOwnedStorage.Buffer T)
    (source destination count : Nat) (hsource : source + count ≤ buffer.scratch.length)
    (hdestination : destination + count ≤ buffer.input.length) :
    (restoreTransfer buffer source destination count).input.length = buffer.input.length ∧
      (restoreTransfer buffer source destination count).scratch.length = buffer.scratch.length := by
  constructor <;>
    simp only [restoreTransfer, List.length_append, List.length_map, List.length_take, List.length_drop] <;>
    omega

theorem saveTransfer_source_payload (buffer : RustOwnedStorage.Buffer T) (source count : Nat) :
    (saveTransfer buffer source count).input.map Cell.payload = buffer.input.map Cell.payload := by
  have hparts : buffer.input.take source ++ ((buffer.input.drop source).take count ++
      buffer.input.drop (source + count)) = buffer.input := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  calc
    (saveTransfer buffer source count).input.map Cell.payload =
        (buffer.input.take source ++ (buffer.input.drop source).take count ++
          buffer.input.drop (source + count)).map Cell.payload := by
      simp only [saveTransfer, List.map_append, release_payloads]
    _ = buffer.input.map Cell.payload := by
      simpa only [List.map_append, List.append_assoc] using
        congrArg (fun cells : List (Cell T) => cells.map Cell.payload) hparts

theorem restoreTransfer_source_payload (buffer : RustOwnedStorage.Buffer T)
    (source destination count : Nat) :
    (restoreTransfer buffer source destination count).scratch.map Cell.payload =
      buffer.scratch.map Cell.payload := by
  have hparts : buffer.scratch.take source ++ ((buffer.scratch.drop source).take count ++
      buffer.scratch.drop (source + count)) = buffer.scratch := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  calc
    (restoreTransfer buffer source destination count).scratch.map Cell.payload =
        (buffer.scratch.take source ++ (buffer.scratch.drop source).take count ++
          buffer.scratch.drop (source + count)).map Cell.payload := by
      simp only [restoreTransfer, List.map_append, release_payloads]
    _ = buffer.scratch.map Cell.payload := by
      simpa only [List.map_append, List.append_assoc] using
        congrArg (fun cells : List (Cell T) => cells.map Cell.payload) hparts

theorem saveTransfer_owned_perm (buffer : RustOwnedStorage.Buffer T) (source count : Nat)
    (hsource : RustMergeReplay.OwnedRange buffer.project.input source count)
    (hdestination : RustMergeReplay.HoleRange buffer.project.scratch 0 count) :
    (saveTransfer buffer source count).owned.Perm buffer.owned := by
  obtain ⟨hs, values, hlength, hsegment⟩ := hsource
  obtain ⟨hd, hholes⟩ := hdestination
  unfold RustOwnedStorage.Buffer.owned
  rw [project_saveTransfer buffer source count
    (by simpa only [RustOwnedStorage.Buffer.project, projectSlots_length] using hs)]
  exact RustMergeSlots.Buffer.save_owned_perm buffer.project source count values hs hlength
    hsegment (by simpa using hd) (by simpa using hholes)

theorem restoreTransfer_owned_perm (buffer : RustOwnedStorage.Buffer T)
    (source destination count : Nat)
    (hsource : RustMergeReplay.OwnedRange buffer.project.scratch source count)
    (hdestination : RustMergeReplay.HoleRange buffer.project.input destination count) :
    (restoreTransfer buffer source destination count).owned.Perm buffer.owned := by
  obtain ⟨hs, values, hlength, hsegment⟩ := hsource
  obtain ⟨hd, hholes⟩ := hdestination
  unfold RustOwnedStorage.Buffer.owned
  rw [project_restoreTransfer buffer source destination count
    (by simpa only [RustOwnedStorage.Buffer.project, projectSlots_length] using hs)]
  exact RustMergeSlots.Buffer.restore_owned_perm buffer.project source destination count values
    hs hlength hsegment hd hholes

theorem save_contract (buffer result : RustOwnedStorage.Buffer T) (source count : Nat)
    (step : save buffer source count = some result) :
    result.project = buffer.project.save source count ∧
      result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned ∧ result.input.map Cell.payload = buffer.input.map Cell.payload := by
  obtain ⟨hs, hd, hlive, hvacant, rfl⟩ := (save_success_iff buffer result source count).mp step
  have capacity := saveTransfer_capacity buffer source count hs hd
  have hsource := (ownedRange_iff buffer.input source count).mpr ⟨hs, hlive⟩
  have hdestination : RustMergeReplay.HoleRange buffer.project.scratch 0 count :=
    (holeRange_iff buffer.scratch 0 count).mpr (by simpa using And.intro hd hvacant)
  exact ⟨project_saveTransfer buffer source count hs, capacity.1, capacity.2,
    saveTransfer_owned_perm buffer source count hsource hdestination,
    saveTransfer_source_payload buffer source count⟩

theorem restore_contract (buffer result : RustOwnedStorage.Buffer T)
    (source destination count : Nat) (step : restore buffer source destination count = some result) :
    result.project = buffer.project.restore source destination count ∧
      result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned ∧ result.scratch.map Cell.payload = buffer.scratch.map Cell.payload := by
  obtain ⟨hs, hd, hlive, hvacant, rfl⟩ :=
    (restore_success_iff buffer result source destination count).mp step
  have capacity := restoreTransfer_capacity buffer source destination count hs hd
  have hsource := (ownedRange_iff buffer.scratch source count).mpr ⟨hs, hlive⟩
  have hdestination := (holeRange_iff buffer.input destination count).mpr ⟨hd, hvacant⟩
  exact ⟨project_restoreTransfer buffer source destination count hs, capacity.1, capacity.2,
    restoreTransfer_owned_perm buffer source destination count hsource hdestination,
    restoreTransfer_source_payload buffer source destination count⟩

/-- Numeric admission suffices for execution; callers need not assume success. -/
theorem valid_save (buffer : RustOwnedStorage.Buffer T) (source count : Nat)
    (hsource : RustMergeReplay.OwnedRange buffer.project.input source count)
    (hdestination : RustMergeReplay.HoleRange buffer.project.scratch 0 count) :
    ∃ result, save buffer source count = some result ∧
      result.project = buffer.project.save source count := by
  have hs := (ownedRange_iff buffer.input source count).mp hsource
  have hd : count ≤ buffer.scratch.length ∧ allVacant (buffer.scratch.take count) = true := by
    simpa using (holeRange_iff buffer.scratch 0 count).mp hdestination
  refine ⟨saveTransfer buffer source count, ?_, project_saveTransfer buffer source count hs.1⟩
  simp [save, hs.1, hs.2, hd.1, hd.2]

theorem valid_restore (buffer : RustOwnedStorage.Buffer T) (source destination count : Nat)
    (hsource : RustMergeReplay.OwnedRange buffer.project.scratch source count)
    (hdestination : RustMergeReplay.HoleRange buffer.project.input destination count) :
    ∃ result, restore buffer source destination count = some result ∧
      result.project = buffer.project.restore source destination count := by
  have hs := (ownedRange_iff buffer.scratch source count).mp hsource
  have hd := (holeRange_iff buffer.input destination count).mp hdestination
  refine ⟨restoreTransfer buffer source destination count, ?_,
    project_restoreTransfer buffer source destination count hs.1⟩
  simp [restore, hs.1, hs.2, hd.1, hd.2]

theorem valid_moveInput (buffer : RustOwnedStorage.Buffer T) (source destination : Nat)
    (h : (∃ value, buffer.project.input[source]? = some (some value)) ∧
      buffer.project.input[destination]? = some none) :
    ∃ result, buffer.moveInput source destination = some result ∧
      result.project = buffer.project.moveInput source destination := by
  obtain ⟨⟨value, hv⟩, hh⟩ := h
  have hs := projectSlots_get_live buffer.input source value hv
  obtain ⟨stale, hd⟩ := projectSlots_get_vacant buffer.input destination hh
  refine ⟨buffer.inputTransfer source destination value, ?_,
    RustOwnedStorage.Buffer.project_inputTransfer buffer source destination value hs⟩
  simp [RustOwnedStorage.Buffer.moveInput, hs, hd]

theorem valid_moveScratch (buffer : RustOwnedStorage.Buffer T) (source destination : Nat)
    (h : (∃ value, buffer.project.scratch[source]? = some (some value)) ∧
      buffer.project.input[destination]? = some none) :
    ∃ result, buffer.moveScratch source destination = some result ∧
      result.project = buffer.project.moveScratch source destination := by
  obtain ⟨⟨value, hv⟩, hh⟩ := h
  have hs := projectSlots_get_live buffer.scratch source value hv
  obtain ⟨stale, hd⟩ := projectSlots_get_vacant buffer.input destination hh
  refine ⟨buffer.scratchTransfer source destination value, ?_,
    RustOwnedStorage.Buffer.project_scratchTransfer buffer source destination value hs⟩
  simp [RustOwnedStorage.Buffer.moveScratch, hs, hd]

end RegexRel.RustOwnedBulk
