module

public import RegexRel.RustOwnedWindow

@[expose] public section

namespace RegexRel.RustOwnedPartitionWindow

open RustOwnedStorage RustOwnedPartition
open RustOwnedWindow (Pair Frames)

universe u
variable {T : Type u}

def projectState (window : Pair) (state : State T) : State T :=
  { state with buffer := window.slice state.buffer }

def stepWindow (window : Pair) (towardsLeft : Bool) (state : State T) : Option (State T) :=
  let destination :=
    if towardsLeft then state.numLeft else window.input.width - 1 - state.scanned + state.numLeft
  (RustOwnedWindow.moveToScratch window state.buffer state.scanned destination).map fun buffer =>
    ⟨buffer, state.scanned + 1, state.numLeft + (if towardsLeft then 1 else 0), state.compared⟩

def scanWindow (window : Pair) (decide : T → Bool) : Nat → State T → Option (State T)
  | 0, state => some state
  | fuel + 1, state =>
      match window.input.read state.buffer.input state.scanned with
      | some (.live value) => do
          let next ← stepWindow window (decide value) state
          scanWindow window decide fuel { next with compared := state.compared ++ [value] }
      | _ => none

def restoreRightWindow (window : Pair) : Nat → Nat → Nat → Buffer T → Option (Buffer T)
  | 0, _, _, buffer => some buffer
  | count + 1, sourceEnd, destination, buffer => do
      let next ← RustOwnedWindow.moveScratch window buffer (sourceEnd - 1) destination
      restoreRightWindow window count (sourceEnd - 1) (destination + 1) next

def finishWindow (window : Pair) (state : State T) : Option (State T) := do
  let left ← RustOwnedWindow.restore window state.buffer 0 0 state.numLeft
  let buffer ← restoreRightWindow window (state.scanned - state.numLeft)
    (state.numLeft + (state.scanned - state.numLeft)) state.numLeft left
  pure { state with buffer }

def runWindow (window : Pair) (less : T → T → Bool) (pivotPos : Nat)
    (pivotGoesLeft : Bool) (buffer : Buffer T) : Option (State T) :=
  if window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length ∧
      window.input.width ≤ window.scratch.width then
    match window.input.read buffer.input pivotPos with
    | some (.live pivot) => do
        let before ← scanWindow window (fun value => less value pivot) pivotPos ⟨buffer, 0, 0, []⟩
        let selected ← stepWindow window pivotGoesLeft before
        let scanned ← scanWindow window (fun value => less value pivot)
          (window.input.width - pivotPos - 1) selected
        finishWindow window scanned
    | _ => none
  else none

private theorem point_bounds {window : Pair} {buffer : Buffer T} (fits : window.Fits buffer) :
    (window.slice buffer).input.length = window.input.width ∧
    (window.slice buffer).scratch.length = window.scratch.width :=
  ⟨window.input.slice_length _ fits.1, window.scratch.slice_length _ fits.2⟩

theorem stepWindow_translate (window : Pair) (towardsLeft : Bool) (state : State T)
    (fits : window.Fits state.buffer) :
    (stepWindow window towardsLeft state).map (projectState window) =
      step window.input.width towardsLeft (projectState window state) := by
  let destination :=
    if towardsLeft then state.numLeft else window.input.width - 1 - state.scanned + state.numLeft
  have projected :
      (RustOwnedWindow.moveToScratch window state.buffer state.scanned destination).map window.slice =
        RustOwnedPartition.moveToScratch (window.slice state.buffer) state.scanned destination := by
    by_cases inside : state.scanned < window.input.width ∧ destination < window.scratch.width
    · exact RustOwnedWindow.moveToScratch_translate _ _ _ _ inside.1 inside.2
    · rw [RustOwnedWindow.moveToScratch, ite_eq_right inside]
      cases observed : RustOwnedPartition.moveToScratch (window.slice state.buffer)
          state.scanned destination with
      | none => rfl
      | some result =>
          obtain ⟨_, _, _, sourceInside, destinationInside⟩ :=
            moveToScratch_contract _ _ _ _ observed
          rw [(point_bounds fits).1] at sourceInside
          rw [(point_bounds fits).2] at destinationInside
          exact (inside ⟨sourceInside, destinationInside⟩).elim
  unfold stepWindow step
  simp only [projectState]
  change (Option.map _ (RustOwnedWindow.moveToScratch window state.buffer state.scanned destination)).map _ =
    (match RustOwnedPartition.moveToScratch (window.slice state.buffer) state.scanned destination with
    | none => none
    | some buffer => some (⟨buffer, state.scanned + 1,
        state.numLeft + (if towardsLeft then 1 else 0), state.compared⟩ : State T))
  rw [← projected]
  cases RustOwnedWindow.moveToScratch window state.buffer state.scanned destination <;> rfl

theorem stepWindow_frames {window : Pair} {direction : Bool} {before after : State T}
    (observed : stepWindow window direction before = some after) :
    Frames window before.buffer after.buffer ∧
      after.buffer.input.length = before.buffer.input.length ∧
      after.buffer.scratch.length = before.buffer.scratch.length ∧
      after.buffer.owned.Perm before.buffer.owned := by
  unfold stepWindow at observed
  dsimp only at observed
  cases moved : RustOwnedWindow.moveToScratch window before.buffer before.scanned
      (if direction then before.numLeft else window.input.width - 1 - before.scanned + before.numLeft) with
  | none => simp only [moved, Option.map_none] at observed; cases observed
  | some result =>
      simp only [moved, Option.map_some, Option.some.injEq] at observed
      subst after
      exact ⟨RustOwnedWindow.moveToScratch_frames _ _ _ _ _ moved,
        RustOwnedWindow.moveToScratch_contract _ _ _ _ _ moved⟩



structure Framed (window : Pair) (before after : Buffer T) : Prop where
  exterior : Frames window before after
  inputLength : after.input.length = before.input.length
  scratchLength : after.scratch.length = before.scratch.length
  owned : after.owned.Perm before.owned

theorem Framed.refl (window : Pair) (buffer : Buffer T) : Framed window buffer buffer :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl, rfl, List.Perm.refl _⟩

theorem Framed.trans {window : Pair} {before middle after : Buffer T}
    (first : Framed window before middle) (second : Framed window middle after) :
    Framed window before after :=
  ⟨RustOwnedWindow.compose_frames first.exterior second.exterior,
    second.inputLength.trans first.inputLength, second.scratchLength.trans first.scratchLength,
    second.owned.trans first.owned⟩

theorem Framed.fits {window : Pair} {before after : Buffer T}
    (frame : Framed window before after) (fits : window.Fits before) : window.Fits after := by
  change window.input.base + window.input.width ≤ after.input.length ∧
    window.scratch.base + window.scratch.width ≤ after.scratch.length
  rw [frame.inputLength, frame.scratchLength]
  exact fits

private theorem stepFramed {window : Pair} {direction : Bool} {before after : State T}
    (observed : stepWindow window direction before = some after) :
    Framed window before.buffer after.buffer := by
  obtain ⟨frame, inputLength, scratchLength, owned⟩ := stepWindow_frames observed
  exact ⟨frame, inputLength, scratchLength, owned⟩

private theorem scratchFramed {window : Pair} {before after : Buffer T} {source destination : Nat}
    (observed : RustOwnedWindow.moveScratch window before source destination = some after) :
    Framed window before after := by
  obtain ⟨inputLength, scratchLength, owned⟩ := RustOwnedWindow.moveScratch_contract _ _ _ _ _ observed
  exact ⟨RustOwnedWindow.moveScratch_frames _ _ _ _ _ observed, inputLength, scratchLength, owned⟩

theorem scanWindow_translate (window : Pair) (decide : T → Bool) (fuel : Nat)
    (state : State T) (fits : window.Fits state.buffer) :
    (scanWindow window decide fuel state).map (projectState window) =
      scan decide window.input.width fuel (projectState window state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      have read := window.input.read_eq_slice state.buffer.input state.scanned fits.1
      have localRead : (projectState window state).buffer.input[state.scanned]? =
          window.input.read state.buffer.input state.scanned := read.symm
      simp only [scanWindow, scan]
      change (Option.map _ (match window.input.read state.buffer.input state.scanned with
        | some (.live value) => (stepWindow window (decide value) state).bind fun next =>
            scanWindow window decide fuel { next with compared := state.compared ++ [value] }
        | _ => none)) = _
      change (Option.map _ _) = (match (projectState window state).buffer.input[state.scanned]? with
        | some (.live value) =>
          match step window.input.width (decide value) (projectState window state) with
          | none => none
          | some next => scan decide window.input.width fuel
              { next with compared := state.compared ++ [value] }
        | _ => none)
      rw [localRead]
      cases reading : window.input.read state.buffer.input state.scanned with
      | none => rfl
      | some cell =>
          cases cell with
          | vacant payload => rfl
          | live value =>
              change (Option.map (projectState window)
                ((stepWindow window (decide value) state).bind fun next =>
                  scanWindow window decide fuel {next with compared := state.compared ++ [value]})) =
                (match step window.input.width (decide value) (projectState window state) with
                | none => none
                | some next => scan decide window.input.width fuel
                    {next with compared := state.compared ++ [value]})
              rw [← stepWindow_translate window (decide value) state fits]
              cases observed : stepWindow window (decide value) state with
              | none => rfl
              | some next =>
                  exact ih _ ((stepFramed observed).fits fits)

theorem scanWindow_frames (window : Pair) (decide : T → Bool) (fuel : Nat)
    (before after : State T)
    (observed : scanWindow window decide fuel before = some after) :
    Framed window before.buffer after.buffer := by
  induction fuel generalizing before after with
  | zero =>
      change some before = some after at observed
      cases observed
      exact Framed.refl window _
  | succ fuel ih =>
      unfold scanWindow at observed
      split at observed
      · rename_i value _
        cases moved : stepWindow window (decide value) before with
        | none => simp only [moved] at observed; cases observed
        | some next =>
            simp only [moved] at observed
            exact (stepFramed moved).trans (ih {next with compared := before.compared ++ [value]} _ observed)
      · cases observed

private theorem moveScratch_translate_total (window : Pair) (buffer : Buffer T)
    (source destination : Nat) (fits : window.Fits buffer) :
    (RustOwnedWindow.moveScratch window buffer source destination).map window.slice =
      (window.slice buffer).moveScratch source destination := by
  by_cases inside : source < window.scratch.width ∧ destination < window.input.width
  · exact RustOwnedWindow.moveScratch_translate _ _ _ _ inside.1 inside.2
  · rw [RustOwnedWindow.moveScratch, ite_eq_right inside]
    cases observed : (window.slice buffer).moveScratch source destination with
    | none => rfl
    | some result =>
        obtain ⟨_, _, _, _, sourceInside, destinationInside⟩ :=
          Buffer.moveScratch_contract _ _ _ _ observed
        rw [(point_bounds fits).2] at sourceInside
        rw [(point_bounds fits).1] at destinationInside
        exact (inside ⟨sourceInside, destinationInside⟩).elim

private theorem restore_translate_total (window : Pair) (buffer : Buffer T)
    (source destination count : Nat) (fits : window.Fits buffer) :
    (RustOwnedWindow.restore window buffer source destination count).map window.slice =
      RustOwnedBulk.restore (window.slice buffer) source destination count := by
  by_cases inside : source + count ≤ window.scratch.width ∧ destination + count ≤ window.input.width
  · exact RustOwnedWindow.restore_translate _ _ _ _ _ fits inside.1 inside.2
  · rw [RustOwnedWindow.restore, ite_eq_right inside]
    cases observed : RustOwnedBulk.restore (window.slice buffer) source destination count with
    | none => rfl
    | some result =>
        obtain ⟨sourceInside, destinationInside, _⟩ :=
          (RustOwnedBulk.restore_success_iff _ _ _ _ _).mp observed
        rw [(point_bounds fits).2] at sourceInside
        rw [(point_bounds fits).1] at destinationInside
        exact (inside ⟨sourceInside, destinationInside⟩).elim

theorem restoreRightWindow_translate (window : Pair) (count sourceEnd destination : Nat)
    (buffer : Buffer T) (fits : window.Fits buffer) :
    (restoreRightWindow window count sourceEnd destination buffer).map window.slice =
      restoreRight count sourceEnd destination (window.slice buffer) := by
  induction count generalizing sourceEnd destination buffer with
  | zero => rfl
  | succ count ih =>
      simp only [restoreRightWindow, restoreRight, ← moveScratch_translate_total _ _ _ _ fits]
      cases moved : RustOwnedWindow.moveScratch window buffer (sourceEnd - 1) destination with
      | none => rfl
      | some next => exact ih _ _ _ ((scratchFramed moved).fits fits)

theorem restoreRightWindow_frames (window : Pair) (count sourceEnd destination : Nat)
    (before after : Buffer T)
    (observed : restoreRightWindow window count sourceEnd destination before = some after) :
    Framed window before after := by
  induction count generalizing sourceEnd destination before after with
  | zero =>
      change some before = some after at observed
      cases observed
      exact Framed.refl window _
  | succ count ih =>
      unfold restoreRightWindow at observed
      cases moved : RustOwnedWindow.moveScratch window before (sourceEnd - 1) destination with
      | none => simp only [moved] at observed; cases observed
      | some next =>
          simp only [moved] at observed
          exact (scratchFramed moved).trans (ih _ _ _ _ observed)



private theorem restoreFramed {window : Pair} {before after : Buffer T}
    {source destination count : Nat} (fits : window.Fits before)
    (observed : RustOwnedWindow.restore window before source destination count = some after) :
    Framed window before after := by
  obtain ⟨inputLength, scratchLength, owned⟩ := RustOwnedWindow.restore_contract _ _ _ _ _ _ observed
  exact ⟨RustOwnedWindow.restore_frames _ _ _ fits _ _ _ observed, inputLength, scratchLength, owned⟩

theorem finishWindow_translate (window : Pair) (state : State T) (fits : window.Fits state.buffer) :
    (finishWindow window state).map (projectState window) = finish (projectState window state) := by
  let numRight := state.scanned - state.numLeft
  have translated := restore_translate_total window state.buffer 0 0 state.numLeft fits
  unfold finishWindow finish restorePartition
  change _ = (match
    (match RustOwnedBulk.restore (window.slice state.buffer) 0 0 state.numLeft with
     | none => none
     | some next => restoreRight numRight (state.numLeft + numRight) state.numLeft next) with
    | none => none
    | some buffer => some ({state with buffer} : State T))
  rw [← translated]
  cases leftBuffer : RustOwnedWindow.restore window state.buffer 0 0 state.numLeft with
  | none => rfl
  | some next =>
      simp only [Option.map_some]
      change (Option.map (projectState window)
        ((restoreRightWindow window numRight (state.numLeft + numRight) state.numLeft next).bind
          fun buffer => some ({state with buffer} : State T))) = _
      rw [← restoreRightWindow_translate window numRight (state.numLeft + numRight)
        state.numLeft next ((restoreFramed fits leftBuffer).fits fits)]
      cases restoreRightWindow window numRight (state.numLeft + numRight) state.numLeft next <;> rfl

theorem finishWindow_frames (window : Pair) (before after : State T)
    (fits : window.Fits before.buffer)
    (observed : finishWindow window before = some after) :
    Framed window before.buffer after.buffer := by
  unfold finishWindow at observed
  cases left : RustOwnedWindow.restore window before.buffer 0 0 before.numLeft with
  | none => simp only [left] at observed; cases observed
  | some next =>
      rw [left] at observed
      cases right : restoreRightWindow window (before.scanned - before.numLeft)
          (before.numLeft + (before.scanned - before.numLeft)) before.numLeft next with
      | none =>
          change (Option.bind (restoreRightWindow window _ _ _ next) _) = _ at observed
          rw [right] at observed
          cases observed
      | some final =>
          change (Option.bind (restoreRightWindow window _ _ _ next) _) = _ at observed
          rw [right] at observed
          cases observed
          exact (restoreFramed fits left).trans (restoreRightWindow_frames _ _ _ _ _ _ right)



theorem runWindow_translate (window : Pair) (less : T → T → Bool) (pivotPos : Nat)
    (direction : Bool) (buffer : Buffer T) (fits : window.Fits buffer)
    (capacity : window.input.width ≤ window.scratch.width) :
    (runWindow window less pivotPos direction buffer).map (projectState window) =
      runOn less pivotPos direction (window.slice buffer) := by
  have bounds : window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length ∧
      window.input.width ≤ window.scratch.width := ⟨fits.1, fits.2, capacity⟩
  have read : (window.slice buffer).input[pivotPos]? = window.input.read buffer.input pivotPos :=
    (window.input.read_eq_slice buffer.input pivotPos fits.1).symm
  simp only [runWindow, ite_eq_left bounds, runOn, (point_bounds fits).1,
    (point_bounds fits).2, ite_eq_left capacity]
  rw [read]
  cases reading : window.input.read buffer.input pivotPos with
  | none => rfl
  | some cell =>
      cases cell with
      | vacant payload => rfl
      | live pivot =>
          let choose := fun value => less value pivot
          let initial : State T := ⟨buffer, 0, 0, []⟩
          let tail := window.input.width - pivotPos - 1
          change (Option.map (projectState window)
            ((scanWindow window choose pivotPos initial).bind fun before =>
             (stepWindow window direction before).bind fun selected =>
             (scanWindow window choose tail selected).bind (finishWindow window))) =
            (match scan choose window.input.width pivotPos (projectState window initial) with
              | none => none
              | some before =>
                match step window.input.width direction before with
                | none => none
                | some selected =>
                  match scan choose window.input.width tail selected with
                  | none => none
                  | some scanned => finish scanned)
          rw [← scanWindow_translate window choose pivotPos initial fits]
          cases scannedFront : scanWindow window choose pivotPos initial with
          | none => rfl
          | some before =>
              have fitBefore := (scanWindow_frames _ _ _ _ _ scannedFront).fits fits
              change (Option.map (projectState window)
                ((stepWindow window direction before).bind fun selected =>
                 (scanWindow window choose tail selected).bind (finishWindow window))) =
                (match step window.input.width direction (projectState window before) with
                 | none => none
                 | some selected =>
                   match scan choose window.input.width tail selected with
                   | none => none
                   | some scanned => finish scanned)
              rw [← stepWindow_translate window direction before fitBefore]
              cases selectedStep : stepWindow window direction before with
              | none => rfl
              | some selected =>
                  have fitSelected := (stepFramed selectedStep).fits fitBefore
                  change (Option.map (projectState window)
                    ((scanWindow window choose tail selected).bind (finishWindow window))) =
                    (match scan choose window.input.width tail (projectState window selected) with
                     | none => none
                     | some scanned => finish scanned)
                  rw [← scanWindow_translate window choose tail selected fitSelected]
                  cases scannedBack : scanWindow window choose tail selected with
                  | none => rfl
                  | some scanned =>
                      exact finishWindow_translate _ _
                        ((scanWindow_frames _ _ _ _ _ scannedBack).fits fitSelected)

theorem runWindow_frames (window : Pair) (less : T → T → Bool) (pivotPos : Nat)
    (direction : Bool) (buffer : Buffer T) (result : State T)
    (observed : runWindow window less pivotPos direction buffer = some result) :
    Framed window buffer result.buffer := by
  unfold runWindow at observed
  split at observed
  · rename_i bounds
    split at observed
    · rename_i pivot read
      obtain ⟨front, scannedFront, following⟩ := Option.bind_eq_some_iff.mp observed
      obtain ⟨selected, selectedStep, remaining⟩ := Option.bind_eq_some_iff.mp following
      obtain ⟨scanned, scannedBack, copied⟩ := Option.bind_eq_some_iff.mp remaining
      have first : Framed window buffer front.buffer := scanWindow_frames _ _ _ _ _ scannedFront
      have middle := first.trans (stepFramed selectedStep)
      have last := middle.trans (scanWindow_frames _ _ _ _ _ scannedBack)
      exact last.trans (finishWindow_frames _ _ _ (last.fits ⟨bounds.1, bounds.2.1⟩) copied)
    · cases observed
  · cases observed

private theorem rebuild_window (window : RustOwnedWindow.Window) (left active right after : List (Cell T))
    (base : window.base = left.length) (width : window.width = active.length)
    (frame : window.Exterior (left ++ active ++ right) after) :
    after = left ++ window.slice after ++ right := by
  have prefixExact : after.take window.base = left := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < window.base
    · rw [List.getElem?_take_of_lt inside, frame i (Or.inl inside), List.append_assoc,
        List.getElem?_append_left (by omega)]
    · have afterBound : (after.take window.base).length ≤ i := by
        simp only [List.length_take]
        omega
      rw [List.getElem?_eq_none afterBound]
      exact (List.getElem?_eq_none (by omega)).symm
  have suffix : after.drop (window.base + window.width) = right := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, frame _ (Or.inr (by omega)),
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp only [List.length_append, base, width, Nat.add_sub_cancel_left]
  calc
    after = after.take (window.base + window.width) ++ after.drop (window.base + window.width) :=
      (List.take_append_drop _ _).symm
    _ = _ := by rw [List.take_add, prefixExact, suffix]; rfl

private theorem slice_appends (left active right : List (Cell T)) :
    (RustOwnedWindow.Window.mk left.length active.length).slice (left ++ active ++ right) = active := by
  simp only [RustOwnedWindow.Window.slice, List.append_assoc, List.drop_append_length,
    List.take_append_length]

theorem runWindow_contract (less : T → T → Bool) (pivot : T) (direction : Bool)
    (front back : List T) (holes : List (Option T))
    (inputBefore inputAfter scratchBefore scratchAfter : List (Cell T))
    (holesLength : holes.length = (front ++ pivot :: back).length) :
    let entries := front ++ pivot :: back
    let window : Pair := ⟨⟨inputBefore.length, entries.length⟩, ⟨scratchBefore.length, entries.length⟩⟩
    let buffer : Buffer T :=
      ⟨inputBefore ++ liveSlots entries ++ inputAfter,
       scratchBefore ++ holes.map Cell.vacant ++ scratchAfter⟩
    let semantic := RustStablePartition.partition less pivot direction front back
    ∃ result, runWindow window less front.length direction buffer = some result ∧
      projectState window result = resultView semantic [] ∧ Framed window buffer result.buffer ∧
      result.buffer.input = inputBefore ++ liveSlots semantic.output ++ inputAfter ∧
      result.buffer.scratch =
        scratchBefore ++ releasedSlots (semantic.left ++ semantic.rightScratchRev) ++ scratchAfter := by
  dsimp only
  let entries := front ++ pivot :: back
  let window : Pair := ⟨⟨inputBefore.length, entries.length⟩, ⟨scratchBefore.length, entries.length⟩⟩
  let buffer : Buffer T :=
    ⟨inputBefore ++ liveSlots entries ++ inputAfter,
     scratchBefore ++ holes.map Cell.vacant ++ scratchAfter⟩
  let semantic := RustStablePartition.partition less pivot direction front back
  have holeWidth : (holes.map Cell.vacant).length = entries.length := by
    simpa only [List.length_map] using holesLength
  have fits : window.Fits buffer := by
    change inputBefore.length + entries.length ≤ (inputBefore ++ liveSlots entries ++ inputAfter).length ∧
      scratchBefore.length + entries.length ≤ (scratchBefore ++ holes.map Cell.vacant ++ scratchAfter).length
    simp only [List.length_append, liveSlots_length, holeWidth]
    omega
  have slice : window.slice buffer = ⟨liveSlots entries, holes.map Cell.vacant⟩ := by
    have input := slice_appends inputBefore (liveSlots entries) inputAfter
    rw [liveSlots_length] at input
    have scratch := slice_appends scratchBefore (holes.map Cell.vacant) scratchAfter
    rw [holeWidth] at scratch
    change ⟨_, _⟩ = (⟨liveSlots entries, holes.map Cell.vacant⟩ : Buffer T)
    rw [input, scratch]
  have projected := runWindow_translate window less front.length direction buffer fits (by rfl)
  rw [slice] at projected
  have localResult := RustOwnedPartitionReuse.runOn_vacant_view less pivot direction front back holes [] holesLength
  simp only [List.append_nil] at localResult
  change runOn less front.length direction ⟨liveSlots entries, holes.map Cell.vacant⟩ =
    some (resultView semantic []) at localResult
  rw [localResult] at projected
  obtain ⟨result, observed, exactState⟩ := Option.map_eq_some_iff.mp projected
  have frame := runWindow_frames _ _ _ _ _ _ observed
  have inputSlice := congrArg (fun state : State T => state.buffer.input) exactState
  have scratchSlice := congrArg (fun state : State T => state.buffer.scratch) exactState
  change window.input.slice result.buffer.input = liveSlots semantic.output at inputSlice
  change window.scratch.slice result.buffer.scratch =
    releasedSlots (semantic.left ++ semantic.rightScratchRev) ++ [] at scratchSlice
  have inputExact := rebuild_window window.input inputBefore (liveSlots entries) inputAfter
    result.buffer.input rfl (liveSlots_length entries).symm frame.exterior.1
  have scratchExact := rebuild_window window.scratch scratchBefore (holes.map Cell.vacant) scratchAfter
    result.buffer.scratch rfl holeWidth.symm frame.exterior.2
  rw [inputSlice] at inputExact
  rw [scratchSlice, List.append_nil] at scratchExact
  exact ⟨result, observed, exactState, frame, inputExact, scratchExact⟩

namespace Controls

theorem singleton_at_end (direction : Bool) :
    (runWindow (T := Nat) ⟨⟨1, 1⟩, ⟨1, 1⟩⟩ (fun _ _ => false) 0 direction
      ⟨[.live 9, .live 7], [.live 8, .vacant (some 6)]⟩).map State.buffer =
      some ⟨[.live 9, .live 7], [.live 8, .vacant (some 7)]⟩ := by
  cases direction <;> rfl

theorem empty_window_rejects :
    runWindow (T := Nat) ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ (fun _ _ => true) 0 true
      ⟨[.live 9, .live 7], [.live 8, .vacant none]⟩ = none := rfl

theorem out_of_window_pivot_rejects :
    runWindow (T := Nat) ⟨⟨0, 1⟩, ⟨1, 1⟩⟩ (fun _ _ => true) 1 true
      ⟨[.live 9, .live 7], [.live 8, .vacant none]⟩ = none := rfl

end Controls

end RegexRel.RustOwnedPartitionWindow
