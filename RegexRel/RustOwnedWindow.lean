module

public import RegexRel.RustOwnedPartitionReuse

@[expose] public section

namespace RegexRel.RustOwnedWindow

open RustOwnedStorage

universe u
variable {T : Type u}

structure Window where
  base : Nat
  width : Nat

def Window.Fits (window : Window) (slots : List (Cell T)) : Prop :=
  window.base + window.width ≤ slots.length

def Window.slice (window : Window) (slots : List (Cell T)) : List (Cell T) :=
  (slots.drop window.base).take window.width

def Window.read (window : Window) (slots : List (Cell T)) (index : Nat) : Option (Cell T) :=
  if index < window.width then slots[window.base + index]? else none

theorem read_translate (window : Window) (slots : List (Cell T)) (index : Nat)
    (inside : index < window.width) :
    (window.slice slots)[index]? = slots[window.base + index]? := by
  rw [Window.slice, List.getElem?_take_of_lt inside]
  simp [Nat.add_comm]

theorem Window.slice_length (window : Window) (slots : List (Cell T)) (fits : window.Fits slots) :
    (window.slice slots).length = window.width := by
  unfold Window.Fits at fits
  simp only [Window.slice, List.length_take, List.length_drop]
  omega

theorem Window.read_eq_slice (window : Window) (slots : List (Cell T)) (index : Nat)
    (fits : window.Fits slots) :
    window.read slots index = (window.slice slots)[index]? := by
  by_cases inside : index < window.width
  · rw [Window.read, ite_eq_left inside, read_translate window slots index inside]
  · rw [Window.read, ite_eq_right inside, List.getElem?_eq_none]
    rw [window.slice_length slots fits]
    omega

private theorem slice_set (window : Window) (slots : List (Cell T))
    (index : Nat) (cell : Cell T) :
    window.slice (slots.set (window.base + index) cell) =
      (window.slice slots).set index cell := by
  unfold Window.slice
  rw [List.drop_set, ite_eq_right (by omega : ¬ window.base + index < window.base)]
  simp only [Nat.add_sub_cancel_left, List.take_set]

structure Pair where
  input : Window
  scratch : Window

def Pair.slice (window : Pair) (buffer : Buffer T) : Buffer T :=
  ⟨window.input.slice buffer.input, window.scratch.slice buffer.scratch⟩

def Pair.Fits (window : Pair) (buffer : Buffer T) : Prop :=
  window.input.Fits buffer.input ∧ window.scratch.Fits buffer.scratch

def Window.Exterior (window : Window) (first second : List (Cell T)) : Prop :=
  ∀ index, index < window.base ∨ window.base + window.width ≤ index →
    second[index]? = first[index]?

def Frames (window : Pair) (first second : Buffer T) : Prop :=
  window.input.Exterior first.input second.input ∧ window.scratch.Exterior first.scratch second.scratch

theorem compose_frames {window : Pair} {first middle last : Buffer T}
    (firstStep : Frames window first middle) (secondStep : Frames window middle last) :
    Frames window first last :=
  ⟨fun index outside => (secondStep.1 index outside).trans (firstStep.1 index outside),
   fun index outside => (secondStep.2 index outside).trans (firstStep.2 index outside)⟩

def moveInput (window : Pair) (buffer : Buffer T) (source destination : Nat) : Option (Buffer T) :=
  if source < window.input.width ∧ destination < window.input.width then
    buffer.moveInput (window.input.base + source) (window.input.base + destination)
  else none

def moveToScratch (window : Pair) (buffer : Buffer T) (source destination : Nat) :
    Option (Buffer T) :=
  if source < window.input.width ∧ destination < window.scratch.width then
    RustOwnedPartition.moveToScratch buffer (window.input.base + source)
      (window.scratch.base + destination)
  else none

def moveScratch (window : Pair) (buffer : Buffer T) (source destination : Nat) : Option (Buffer T) :=
  if source < window.scratch.width ∧ destination < window.input.width then
    buffer.moveScratch (window.scratch.base + source) (window.input.base + destination)
  else none

theorem moveInput_translate (window : Pair) (buffer : Buffer T) (source destination : Nat)
    (sourceInside : source < window.input.width) (destinationInside : destination < window.input.width) :
    (moveInput window buffer source destination).map window.slice =
      (window.slice buffer).moveInput source destination := by
  rw [moveInput, ite_eq_left ⟨sourceInside, destinationInside⟩]
  simp only [Buffer.moveInput, Pair.slice, read_translate window.input buffer.input source sourceInside,
    read_translate window.input buffer.input destination destinationInside]
  cases sourceCell : buffer.input[window.input.base + source]? with
  | none => rfl
  | some cell =>
      cases cell with
      | vacant payload => rfl
      | live value =>
          cases destCell : buffer.input[window.input.base + destination]? with
          | none => rfl
          | some cell =>
              cases cell with
              | live value => rfl
              | vacant payload =>
                  simp only [Option.map_some, Buffer.inputTransfer, Pair.slice,
                    slice_set]

theorem moveScratch_translate (window : Pair) (buffer : Buffer T) (source destination : Nat)
    (sourceInside : source < window.scratch.width) (destinationInside : destination < window.input.width) :
    (moveScratch window buffer source destination).map window.slice =
      (window.slice buffer).moveScratch source destination := by
  rw [moveScratch, ite_eq_left ⟨sourceInside, destinationInside⟩]
  simp only [Buffer.moveScratch, Pair.slice, read_translate window.scratch buffer.scratch source sourceInside,
    read_translate window.input buffer.input destination destinationInside]
  cases sourceCell : buffer.scratch[window.scratch.base + source]? with
  | none => rfl
  | some cell =>
      cases cell with
      | vacant payload => rfl
      | live value =>
          cases destCell : buffer.input[window.input.base + destination]? with
          | none => rfl
          | some cell =>
              cases cell with
              | live value => rfl
              | vacant payload =>
                  simp only [Option.map_some, Buffer.scratchTransfer, Pair.slice,
                    slice_set]



theorem moveToScratch_translate (window : Pair) (buffer : Buffer T) (source destination : Nat)
    (sourceInside : source < window.input.width) (destinationInside : destination < window.scratch.width) :
    (moveToScratch window buffer source destination).map window.slice =
      RustOwnedPartition.moveToScratch (window.slice buffer) source destination := by
  let swapped : Pair := ⟨window.scratch, window.input⟩
  have translated := moveScratch_translate swapped (RustOwnedPartition.swapBuffer buffer)
    source destination sourceInside destinationInside
  have bounds : source < window.input.width ∧ destination < window.scratch.width :=
    ⟨sourceInside, destinationInside⟩
  have swappedLocal := congrArg (Option.map RustOwnedPartition.swapBuffer) translated
  simp only [moveToScratch, ite_eq_left bounds, RustOwnedPartition.moveToScratch, Option.map_map]
  simpa only [moveScratch, swapped, ite_eq_left bounds, Option.map_map, Function.comp_def,
    Pair.slice, RustOwnedPartition.swapBuffer] using swappedLocal

private theorem exterior_unequal (window : Window) {index offset : Nat}
    (outside : index < window.base ∨ window.base + window.width ≤ index)
    (inside : offset < window.width) : index ≠ window.base + offset := by
  omega

theorem moveInput_frames (window : Pair) (buffer result : Buffer T)
    (source destination : Nat) (moved : moveInput window buffer source destination = some result) :
    Frames window buffer result := by
  unfold moveInput at moved
  split at moved
  · rename_i inside
    obtain ⟨value, _, _, _, rfl⟩ :=
      (Buffer.moveInput_success_iff _ _ _ _).mp moved
    exact ⟨fun i outside => (Buffer.inputTransfer_frames buffer _ _ i value
      (exterior_unequal window.input outside inside.1)
      (exterior_unequal window.input outside inside.2)).1, fun _ _ => rfl⟩
  · cases moved

theorem moveScratch_frames (window : Pair) (buffer result : Buffer T)
    (source destination : Nat) (moved : moveScratch window buffer source destination = some result) :
    Frames window buffer result := by
  unfold moveScratch at moved
  split at moved
  · rename_i inside
    obtain ⟨value, _, _, _, rfl⟩ :=
      (Buffer.moveScratch_success_iff _ _ _ _).mp moved
    refine ⟨?_, ?_⟩
    · intro i outside
      exact List.getElem?_set_ne (Ne.symm (exterior_unequal window.input outside inside.2))
    · intro i outside
      exact List.getElem?_set_ne (Ne.symm (exterior_unequal window.scratch outside inside.1))
  · cases moved

theorem moveToScratch_frames (window : Pair) (buffer result : Buffer T)
    (source destination : Nat) (moved : moveToScratch window buffer source destination = some result) :
    Frames window buffer result := by
  unfold moveToScratch at moved
  split at moved
  · rename_i inside
    exact ⟨fun i outside => (RustOwnedPartition.moveToScratch_frames buffer result _ _ i
      (window.scratch.base + destination + 1) moved (exterior_unequal window.input outside inside.1)
      (by omega)).1,
      fun i outside => (RustOwnedPartition.moveToScratch_frames buffer result _ _
        (window.input.base + source + 1) i moved (by omega)
        (exterior_unequal window.scratch outside inside.2)).2⟩
  · cases moved

private theorem range_translate (window : Window) (slots : List (Cell T)) (offset count : Nat)
    (inside : offset + count ≤ window.width) :
    ((window.slice slots).drop offset).take count =
      (slots.drop (window.base + offset)).take count := by
  rw [Window.slice, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

def restore (window : Pair) (buffer : Buffer T) (source destination count : Nat) :
    Option (Buffer T) :=
  if source + count ≤ window.scratch.width ∧ destination + count ≤ window.input.width then
    RustOwnedBulk.restore buffer (window.scratch.base + source) (window.input.base + destination) count
  else none

def save (window : Pair) (buffer : Buffer T) (source destination count : Nat) :
    Option (Buffer T) :=
  (restore ⟨window.scratch, window.input⟩ (RustOwnedPartition.swapBuffer buffer)
    source destination count).map RustOwnedPartition.swapBuffer

theorem restore_admission (window : Pair) (buffer : Buffer T) (source destination count : Nat)
    (fits : window.Fits buffer) (sourceInside : source + count ≤ window.scratch.width)
    (destinationInside : destination + count ≤ window.input.width)
    (live : RustOwnedBulk.allLive (((window.slice buffer).scratch.drop source).take count) = true)
    (vacant : RustOwnedBulk.allVacant (((window.slice buffer).input.drop destination).take count) = true) :
    ∃ next, restore window buffer source destination count = some next := by
  have localInput := range_translate window.input buffer.input destination count destinationInside
  have localScratch := range_translate window.scratch buffer.scratch source count sourceInside
  have fitInput := fits.1
  have fitScratch := fits.2
  unfold Window.Fits at fitInput fitScratch
  change RustOwnedBulk.allLive (((window.scratch.slice buffer.scratch).drop source).take count) =
    true at live
  change RustOwnedBulk.allVacant (((window.input.slice buffer.input).drop destination).take count) =
    true at vacant
  rw [localScratch] at live
  rw [localInput] at vacant
  rw [restore, ite_eq_left ⟨sourceInside, destinationInside⟩, RustOwnedBulk.restore,
    ite_eq_left ⟨by omega, by omega, live, vacant⟩]
  exact ⟨_, rfl⟩



private theorem slice_splice (window : Window) (slots values : List (Cell T)) (offset count : Nat)
    (inside : offset + count ≤ window.width) (fits : window.Fits slots)
    (valueLength : values.length = count) :
    window.slice (slots.take (window.base + offset) ++ values ++
      slots.drop (window.base + offset + count)) =
      (window.slice slots).take offset ++ values ++ (window.slice slots).drop (offset + count) := by
  unfold Window.Fits at fits
  have headLength : (slots.take (window.base + offset)).length = window.base + offset := by
    simp only [List.length_take]
    omega
  have localHead : ((slots.drop window.base).take offset).length = offset := by
    simp only [List.length_take, List.length_drop]
    omega
  simp only [Window.slice]
  conv_lhs =>
    rw [List.append_assoc, List.drop_append_of_le_length (by omega :
      window.base ≤ (slots.take (window.base + offset)).length),
      List.drop_take, Nat.add_sub_cancel_left]
  rw [List.take_take, Nat.min_eq_left (by omega : offset ≤ window.width),
    List.drop_take, List.drop_drop, ← Nat.add_assoc]
  let head := (slots.drop window.base).take offset
  let tail := slots.drop (window.base + offset + count)
  have width : window.width = (head ++ values).length + (window.width - (offset + count)) := by
    simp only [head, List.length_append, localHead, valueLength]
    omega
  change (head ++ (values ++ tail)).take window.width =
    head ++ values ++ tail.take (window.width - (offset + count))
  rw [← List.append_assoc head values tail]
  conv_lhs => rw [width]
  exact List.take_length_add_append _

theorem restore_translate (window : Pair) (buffer : Buffer T) (source destination count : Nat)
    (fits : window.Fits buffer)
    (sourceInside : source + count ≤ window.scratch.width)
    (destinationInside : destination + count ≤ window.input.width) :
    (restore window buffer source destination count).map window.slice =
      RustOwnedBulk.restore (window.slice buffer) source destination count := by
  have localInput := range_translate window.input buffer.input destination count destinationInside
  have localScratch := range_translate window.scratch buffer.scratch source count sourceInside
  have fitInput := fits.1
  have fitScratch := fits.2
  unfold Window.Fits at fitInput fitScratch
  have gInput : window.input.base + destination + count ≤ buffer.input.length := by omega
  have gScratch : window.scratch.base + source + count ≤ buffer.scratch.length := by omega
  rw [restore, ite_eq_left (And.intro sourceInside destinationInside)]
  simp only [RustOwnedBulk.restore, Pair.slice, localInput, localScratch,
    window.input.slice_length buffer.input fits.1, window.scratch.slice_length buffer.scratch fits.2,
    sourceInside, destinationInside, gInput, gScratch, true_and]
  split
  · let moved := (buffer.scratch.drop (window.scratch.base + source)).take count
    have movedLength : moved.length = count := by
      simp only [moved, List.length_take, List.length_drop]
      omega
    have releasedLength : (moved.map Cell.release).length = count := by
      rw [List.length_map, movedLength]
    simp only [Option.map_some, RustOwnedBulk.restoreTransfer, Pair.slice, localScratch]
    rw [slice_splice window.input buffer.input moved destination count destinationInside fits.1 movedLength,
      slice_splice window.scratch buffer.scratch (moved.map Cell.release) source count sourceInside
        fits.2 releasedLength]
  · rfl

theorem restore_contract (window : Pair) (buffer result : Buffer T)
    (source destination count : Nat)
    (accepted : restore window buffer source destination count = some result) :
    result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned := by
  unfold restore at accepted
  split at accepted
  · obtain ⟨_, inputLength, scratchLength, permuted, _⟩ :=
      RustOwnedBulk.restore_contract _ _ _ _ _ accepted
    exact ⟨inputLength, scratchLength, permuted⟩
  · cases accepted



theorem save_translate (window : Pair) (buffer : Buffer T) (source destination count : Nat)
    (fits : window.Fits buffer) (sourceInside : source + count ≤ window.input.width)
    (destinationInside : destination + count ≤ window.scratch.width) :
    (save window buffer source destination count).map window.slice =
      (RustOwnedBulk.restore (RustOwnedPartition.swapBuffer (window.slice buffer))
        source destination count).map RustOwnedPartition.swapBuffer := by
  let swapped : Pair := ⟨window.scratch, window.input⟩
  have moved := restore_translate swapped (RustOwnedPartition.swapBuffer buffer)
    source destination count ⟨fits.2, fits.1⟩ sourceInside destinationInside
  have unswapped := congrArg (Option.map RustOwnedPartition.swapBuffer) moved
  simpa only [save, Option.map_map, Function.comp_def, swapped, Pair.slice,
    RustOwnedPartition.swapBuffer] using unswapped

private theorem exterior_splice (window : Window) (slots values : List (Cell T))
    (offset count : Nat) (inside : offset + count ≤ window.width)
    (fits : window.Fits slots) (valueLength : values.length = count) :
    window.Exterior slots (slots.take (window.base + offset) ++ values ++
      slots.drop (window.base + offset + count)) := by
  have beginning : (slots.take (window.base + offset)).length = window.base + offset := by
    unfold Window.Fits at fits
    simp only [List.length_take]
    omega
  intro index outside
  rcases outside with left | right
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt]
    omega
  · have prefixLength : (slots.take (window.base + offset) ++ values).length =
        window.base + offset + count := by
      rw [List.length_append, beginning, valueLength]
    rw [List.getElem?_append_right (by omega), prefixLength, List.getElem?_drop,
      Nat.add_sub_of_le (by omega)]

theorem restore_frames (window : Pair) (buffer result : Buffer T)
    (fits : window.Fits buffer) (source destination count : Nat)
    (accepted : restore window buffer source destination count = some result) :
    Frames window buffer result := by
  unfold restore at accepted
  split at accepted
  · rename_i inside
    obtain ⟨sourceFits, _, _, _, rfl⟩ := (RustOwnedBulk.restore_success_iff _ _ _ _ _).mp accepted
    let moved := (buffer.scratch.drop (window.scratch.base + source)).take count
    have movedLength : moved.length = count := by
      simp only [moved, List.length_take, List.length_drop]
      omega
    exact ⟨exterior_splice window.input buffer.input moved destination count inside.2 fits.1 movedLength,
      exterior_splice window.scratch buffer.scratch (moved.map Cell.release) source count inside.1
        fits.2 (by rw [List.length_map, movedLength])⟩
  · cases accepted

theorem save_frames (window : Pair) (buffer result : Buffer T)
    (fits : window.Fits buffer) (source destination count : Nat)
    (accepted : save window buffer source destination count = some result) :
    Frames window buffer result := by
  unfold save at accepted
  cases observed : restore ⟨window.scratch, window.input⟩
      (RustOwnedPartition.swapBuffer buffer) source destination count with
  | none => simp only [observed, Option.map_none] at accepted; cases accepted
  | some swappedResult =>
      simp only [observed, Option.map_some, Option.some.injEq] at accepted
      subst result
      have frame := restore_frames ⟨window.scratch, window.input⟩
        (RustOwnedPartition.swapBuffer buffer) swappedResult ⟨fits.2, fits.1⟩
        source destination count observed
      exact ⟨frame.2, frame.1⟩

theorem save_contract (window : Pair) (buffer result : Buffer T)
    (source destination count : Nat)
    (accepted : save window buffer source destination count = some result) :
    result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned := by
  unfold save at accepted
  cases observed : restore ⟨window.scratch, window.input⟩
      (RustOwnedPartition.swapBuffer buffer) source destination count with
  | none => simp only [observed, Option.map_none] at accepted; cases accepted
  | some swappedResult =>
      simp only [observed, Option.map_some, Option.some.injEq] at accepted
      subst result
      obtain ⟨inLen, scratchLen, permuted⟩ := restore_contract _ _ _ _ _ _ observed
      exact ⟨scratchLen, inLen, (RustOwnedPartition.swapBuffer_owned_perm swappedResult).trans
        (permuted.trans (RustOwnedPartition.swapBuffer_owned_perm buffer))⟩

theorem moveInput_contract (window : Pair) (buffer result : Buffer T)
    (source destination : Nat)
    (accepted : moveInput window buffer source destination = some result) :
    result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned := by
  unfold moveInput at accepted
  split at accepted
  · obtain ⟨_, inputLength, scratchLength, permuted, _, _⟩ :=
      Buffer.moveInput_contract _ _ _ _ accepted
    exact ⟨inputLength, scratchLength, permuted⟩
  · cases accepted

theorem moveToScratch_contract (window : Pair) (buffer result : Buffer T)
    (source destination : Nat)
    (accepted : moveToScratch window buffer source destination = some result) :
    result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned := by
  unfold moveToScratch at accepted
  split at accepted
  · obtain ⟨inputLength, scratchLength, permuted, _, _⟩ :=
      RustOwnedPartition.moveToScratch_contract _ _ _ _ accepted
    exact ⟨inputLength, scratchLength, permuted⟩
  · cases accepted

theorem moveScratch_contract (window : Pair) (buffer result : Buffer T)
    (source destination : Nat)
    (accepted : moveScratch window buffer source destination = some result) :
    result.input.length = buffer.input.length ∧ result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned := by
  unfold moveScratch at accepted
  split at accepted
  · obtain ⟨_, inputLength, scratchLength, permuted, _, _⟩ :=
      Buffer.moveScratch_contract _ _ _ _ accepted
    exact ⟨inputLength, scratchLength, permuted⟩
  · cases accepted

namespace Controls

def sampleBuffer : Buffer Nat := ⟨[.live 7, .vacant (some 8)], [.live 9, .vacant none]⟩

theorem empty_restore_at_end :
    restore ⟨⟨1, 1⟩, ⟨1, 1⟩⟩ sampleBuffer 1 1 0 = some sampleBuffer := rfl

theorem out_of_range_input_rejects :
    moveInput ⟨⟨0, 1⟩, ⟨0, 2⟩⟩ sampleBuffer 0 1 = none := rfl

theorem last_input_index_accepts :
    moveInput ⟨⟨0, 2⟩, ⟨0, 2⟩⟩ sampleBuffer 0 1 =
      some ⟨[.vacant (some 7), .live 7], [.live 9, .vacant none]⟩ := rfl

theorem distinct_scratch_base_preserves_owner :
    save ⟨⟨0, 1⟩, ⟨1, 1⟩⟩ sampleBuffer 0 0 1 =
      some ⟨[.vacant (some 7), .vacant (some 8)], [.live 9, .live 7]⟩ := rfl

end Controls

end RegexRel.RustOwnedWindow
