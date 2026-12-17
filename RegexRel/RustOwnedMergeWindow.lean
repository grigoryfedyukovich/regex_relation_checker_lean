module

public import RegexRel.RustOwnedMergeUp

@[expose] public section

namespace RegexRel.RustOwnedMergeWindow

open RustOwnedStorage
open RustOwnedWindow (Pair)
open RustOwnedPivotSelection (readLive)
open RustOwnedMergeUp (Result readLive_local checkedMoveInput checkedMoveScratch checkedRestore
  checkedSave live_of_project)
open RustOwnedPartitionWindow (Framed)
open RustMergeReplay (Valid ValidTrace)

universe u v
variable {T : Type u}

/-- Walk from the high end. A larger or equal right head moves from scratch;
selecting the right owner on ties preserves the left-before-right order. -/
def scanDown (window : Pair) (less : T → T → Bool) (mid rightLength : Nat) :
    Nat → Nat → Nat → Buffer T → Option (Result T)
  | fuel, consumedRight, consumedLeft, buffer =>
    let remainingLeft := mid - consumedLeft
    let remainingRight := rightLength - consumedRight
    let leftIndex := mid - 1 - consumedLeft
    let rightIndex := rightLength - 1 - consumedRight
    let destination := mid + rightLength - 1 - (consumedRight + consumedLeft)
    if consumedRight < rightLength ∧ consumedLeft < mid then
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match readLive window.input buffer.input leftIndex,
            readLive window.scratch buffer.scratch rightIndex with
        | some left, some right =>
          let moveLeft := less right left
          let moved := if moveLeft then
            RustOwnedWindow.moveInput window buffer leftIndex destination
          else RustOwnedWindow.moveScratch window buffer rightIndex destination
          match moved with
          | none => none
          | some next =>
            let nextRight := if moveLeft then consumedRight else consumedRight + 1
            let nextLeft := if moveLeft then consumedLeft + 1 else consumedLeft
            (scanDown window less mid rightLength fuel nextRight nextLeft next).map fun result =>
              ⟨result.buffer, ⟨leftIndex, rightIndex, destination, left, right,
                moveLeft⟩ :: result.events⟩
        | _, _ => none
    else
      (RustOwnedWindow.restore window buffer 0 remainingLeft remainingRight).map
        (fun restored => ⟨restored, []⟩)

def runDown (window : Pair) (less : T → T → Bool) (mid : Nat) (buffer : Buffer T) :
    Option (Result T) :=
  let rightLength := window.input.width - mid
  if 0 < rightLength ∧ rightLength < mid ∧ rightLength ≤ window.scratch.width ∧
      window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length then
    (RustOwnedWindow.save window buffer mid 0 rightLength).bind
      (scanDown window less mid rightLength window.input.width 0 0)
  else none

structure Dispatched (T : Type u) where
  buffer : Buffer T
  direction : Option RustMergeRuns.Direction
  events : List (RustMergeRuns.Event T)

def runWindow (window : Pair) (less : T → T → Bool) (mid : Nat) (buffer : Buffer T) :
    Option (Dispatched T) :=
  let rightLength := window.input.width - mid
  let shorter := min mid rightLength
  if window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length then
    if mid = 0 ∨ window.input.width ≤ mid ∨ window.scratch.width < shorter then
      some ⟨buffer, none, []⟩
    else
      let active : Pair := ⟨window.input, ⟨window.scratch.base, shorter⟩⟩
      if mid ≤ rightLength then
        (RustOwnedMergeUp.runWindow active less mid buffer).map fun result =>
          ⟨result.buffer, some .up, result.events⟩
      else
        (runDown active less mid buffer).map fun result =>
          ⟨result.buffer, some .down, result.events⟩
  else none

def downEvents (less : T → T → Bool) (mid rightLength li ri : Nat) (left right : List T) :
    List (RustMergeRuns.Event T) :=
  (RustMergeRuns.scan (fun a b => less b a) li ri (li + ri) left right).events.map
    (RustMergeRuns.downEvent mid rightLength)

private theorem scanDown_finished (window : Pair) (less : T → T → Bool) (mid rightLength : Nat)
    (fuel li ri : Nat) (buffer : Buffer T) (left right : List T)
    (fit : window.Fits buffer) (midExact : mid = ri + right.length)
    (rightExact : rightLength = li + left.length)
    (done : ¬ (li < rightLength ∧ ri < mid)) (noComparison : left = [] ∨ right = [])
    (valid : ValidTrace less (window.slice buffer).project
      (RustMergeReplay.downOps less mid rightLength li ri (li + ri) left right)) :
    ∃ result, scanDown window less mid rightLength fuel li ri buffer = some result ∧
      result.events = downEvents less mid rightLength li ri left right ∧
      (window.slice result.buffer).project = RustMergeReplay.replay (window.slice buffer).project
        (RustMergeReplay.downOps less mid rightLength li ri (li + ri) left right) ∧
      Framed window buffer result.buffer := by
  have leftCount : rightLength - li = left.length := by omega
  have rightCount : mid - ri = right.length := by omega
  have ops : RustMergeReplay.downOps less mid rightLength li ri (li + ri) left right =
      [.restore 0 right.length left.length] := by
    rcases noComparison with rfl | rfl
    · exact RustMergeReplay.downOps_nil_left _ _ _ _ _ _ _
    · exact RustMergeReplay.downOps_nil_right _ _ _ _ _ _ _
  have events : downEvents less mid rightLength li ri left right = [] := by
    rcases noComparison with rfl | rfl
    · simp only [downEvents, RustMergeRuns.scan, List.map_nil]
    · cases left <;> simp only [downEvents, RustMergeRuns.scan, List.map_nil]
  rw [ops] at valid
  obtain ⟨next, restored, projected, frame⟩ :=
    checkedRestore window buffer 0 right.length left.length less fit valid.1
  refine ⟨⟨next, []⟩, ?_, events.symm, ?_, frame⟩
  · cases fuel <;> rw [scanDown, ite_eq_right done, leftCount, rightCount, restored] <;> rfl
  · rw [ops, RustMergeReplay.replay_cons, RustMergeReplay.replay_nil]
    exact projected

private theorem scanDown_refines (window : Pair) (less : T → T → Bool) (mid rightLength : Nat)
    (fuel li ri : Nat) (buffer : Buffer T) (left right : List T)
    (fit : window.Fits buffer) (midExact : mid = ri + right.length)
    (rightExact : rightLength = li + left.length) (enough : left.length + right.length ≤ fuel)
    (valid : ValidTrace less (window.slice buffer).project
      (RustMergeReplay.downOps less mid rightLength li ri (li + ri) left right)) :
    ∃ result, scanDown window less mid rightLength fuel li ri buffer = some result ∧
      result.events = downEvents less mid rightLength li ri left right ∧
      (window.slice result.buffer).project = RustMergeReplay.replay (window.slice buffer).project
        (RustMergeReplay.downOps less mid rightLength li ri (li + ri) left right) ∧
      Framed window buffer result.buffer := by
  induction fuel generalizing li ri buffer left right with
  | zero =>
    have empty : left = [] := List.length_eq_zero_iff.mp (by omega)
    exact scanDown_finished _ _ _ _ _ _ _ _ _ _ fit midExact rightExact
      (by simp [empty] at rightExact; omega) (Or.inl empty) valid
  | succ fuel ih =>
    cases left with
    | nil =>
      exact scanDown_finished _ _ _ _ _ _ _ _ _ _ fit midExact rightExact
        (by simp at rightExact; omega) (Or.inl rfl) valid
    | cons a left =>
      cases right with
      | nil =>
        exact scanDown_finished _ _ _ _ _ _ _ _ _ _ fit midExact rightExact
          (by simp at midExact; omega) (Or.inr rfl) valid
      | cons b right =>
        let l := mid - 1 - ri
        let r := rightLength - 1 - li
        let d := mid + rightLength - 1 - (li + ri)
        have active : li < rightLength ∧ ri < mid := by simp only [List.length_cons] at *; omega
        have ops := RustMergeReplay.downOps_cons less mid rightLength li ri (li + ri) a b left right
        have compared : Valid less (window.slice buffer).project (.compare true r false l a b (less a b)) := by
          rw [ops] at valid
          exact valid.1
        have readRight : readLive window.scratch buffer.scratch r = some a :=
          (readLive_local _ _ _ fit.2).trans compared.1
        have readLeft : readLive window.input buffer.input l = some b :=
          (readLive_local _ _ _ fit.1).trans compared.2.1
        cases answer : less a b
        · have activeOps : RustMergeReplay.downOps less mid rightLength li ri (li + ri) (a :: left) (b :: right) =
              .compare true r false l a b false :: .moveScratch r d ::
                RustMergeReplay.downOps less mid rightLength (li + 1) ri ((li + 1) + ri) left (b :: right) := by
            rw [ops, answer]
            simp only [Bool.false_eq_true, ite_false, Nat.add_right_comm, l, r, d]
          rw [activeOps] at valid
          obtain ⟨next, moved, projected, firstFrame⟩ :=
            checkedMoveScratch window buffer r d less fit valid.2.1
          have remaining : ValidTrace less (window.slice next).project
              (RustMergeReplay.downOps less mid rightLength (li + 1) ri ((li + 1) + ri) left (b :: right)) := by
            rw [projected]
            exact valid.2.2
          obtain ⟨result, executed, events, exactly, lastFrame⟩ :=
            ih (li + 1) ri next left (b :: right) (firstFrame.fits fit) midExact
              (by simp only [List.length_cons] at rightExact; omega)
              (by simp only [List.length_cons] at *; omega) remaining
          refine ⟨⟨result.buffer, ⟨l, r, d, b, a, false⟩ :: result.events⟩,
            ?_, ?_, ?_, firstFrame.trans lastFrame⟩
          · rw [scanDown, ite_eq_left active]
            dsimp only [l, r, d] at readLeft readRight moved ⊢
            simp [readLeft, readRight, answer, moved, executed]
          · simp only [downEvents, RustMergeRuns.scan, answer, Bool.false_eq_true, ite_false,
              List.map_cons, events, RustMergeRuns.downEvent, Nat.add_right_comm, l, r, d]
          · rw [activeOps, RustMergeReplay.replay_cons, RustMergeReplay.replay_cons, exactly, projected]
            rfl
        · have activeOps : RustMergeReplay.downOps less mid rightLength li ri (li + ri) (a :: left) (b :: right) =
              .compare true r false l a b true :: .moveInput l d ::
                RustMergeReplay.downOps less mid rightLength li (ri + 1) (li + (ri + 1)) (a :: left) right := by
            rw [ops, answer]
            simp only [ite_true, Nat.add_assoc, l, r, d]
          rw [activeOps] at valid
          obtain ⟨next, moved, projected, firstFrame⟩ :=
            checkedMoveInput window buffer l d less fit valid.2.1
          have remaining : ValidTrace less (window.slice next).project
              (RustMergeReplay.downOps less mid rightLength li (ri + 1) (li + (ri + 1)) (a :: left) right) := by
            rw [projected]
            exact valid.2.2
          obtain ⟨result, executed, events, exactly, lastFrame⟩ :=
            ih li (ri + 1) next (a :: left) right (firstFrame.fits fit)
              (by simp only [List.length_cons] at midExact; omega) rightExact
              (by simp only [List.length_cons] at *; omega) remaining
          refine ⟨⟨result.buffer, ⟨l, r, d, b, a, true⟩ :: result.events⟩,
            ?_, ?_, ?_, firstFrame.trans lastFrame⟩
          · rw [scanDown, ite_eq_left active]
            dsimp only [l, r, d] at readLeft readRight moved ⊢
            simp [readLeft, readRight, answer, moved, executed]
          · simp only [downEvents, RustMergeRuns.scan, answer, ite_true, List.map_cons, events,
              RustMergeRuns.downEvent, Nat.add_assoc, l, r, d]
          · rw [activeOps, RustMergeReplay.replay_cons, RustMergeReplay.replay_cons, exactly, projected]
            rfl

/-- A validated backward call saves only the shorter right half and returns
the exact source output and high-to-low comparison sequence. -/
theorem runDown_contract (window : Pair) (less : T → T → Bool)
    (left right : List T) (buffer : Buffer T) (fits : window.Fits buffer)
    (rightNonempty : 0 < right.length) (direction : right.length < left.length)
    (scratch : right.length ≤ window.scratch.width)
    (inputWidth : window.input.width = left.length + right.length)
    (representation : (window.slice buffer).project =
      RustMergeSlots.Buffer.ofList (left ++ right) window.scratch.width) :
    ∃ result, runDown window less left.length buffer = some result ∧
      result.events = (RustMergeRuns.executeDown less left right).events ∧
      window.input.slice result.buffer.input =
        RustOwnedPartition.liveSlots (RustMergeRuns.executeDown less left right).output ∧
      projectSlots (window.scratch.slice result.buffer.scratch) =
        List.replicate window.scratch.width none ∧
      Framed window buffer result.buffer := by
  let mid := left.length
  let count := right.length
  let capacity := window.scratch.width
  have canSave : Valid less (window.slice buffer).project (.save mid count) := by
    rw [representation]
    exact RustMergeReplay.valid_save_down less left right capacity scratch
  obtain ⟨saved, ranSave, savedProject, saveFrame⟩ := checkedSave window buffer mid count less fits canSave
  have snapshot : (window.slice saved).project =
      (RustMergeSlots.DownState.mk left right [] 0 (capacity - count)).buffer := by
    rw [savedProject, representation]
    exact RustMergeSlots.DownState.save_initial_capacity left right capacity scratch
  have trace : ValidTrace less (window.slice saved).project
      (RustMergeReplay.downOps less mid count 0 0 (0 + 0) right.reverse left.reverse) := by
    rw [snapshot]
    have check := RustMergeReplay.valid_downOps less mid count [] 0 0 (capacity - count)
      right.reverse left.reverse (by simp [mid]) (by simp [count]) rfl
    simpa only [List.reverse_reverse, List.length_nil, Nat.zero_add] using check
  obtain ⟨result, ranScan, events, projection, scanFrame⟩ :=
    scanDown_refines window less mid count window.input.width 0 0 saved right.reverse left.reverse
      (saveFrame.fits fits) (by simp [mid]) (by simp [count])
      (by simp [inputWidth, Nat.add_comm]) trace
  have final : (window.slice result.buffer).project = RustMergeSlots.Buffer.ofList
      (RustMergeRuns.executeDown less left right).output capacity := by
    rw [projection, snapshot]
    have replayed := RustMergeReplay.replay_downOps less mid count [] 0 0 (capacity - count)
      right.reverse left.reverse (by simp [mid]) (by simp [count]) rfl
    simp only [List.reverse_reverse, List.length_nil, List.append_nil, List.length_reverse, Nat.add_zero]
      at replayed
    change RustMergeReplay.replay (RustMergeSlots.DownState.mk left right [] 0 (capacity - count)).buffer
      (RustMergeReplay.downOps less mid count 0 0 0 right.reverse left.reverse) = _
    rw [replayed, RustMergeRuns.executeDown_output]
    change RustMergeSlots.Buffer.ofList (RustStableMerge.backward less left right)
      (right.length + (capacity - count)) = _
    congr 1
    dsimp only [count, capacity]
    omega
  have remaining : window.input.width - mid = count := by
    dsimp only [mid, count]
    omega
  have ready : 0 < count ∧ count < mid ∧ count ≤ window.scratch.width ∧
      window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length :=
    ⟨rightNonempty, direction, scratch, fits.1, fits.2⟩
  refine ⟨result, ?_, events, live_of_project _ _ (congrArg RustMergeSlots.Buffer.input final),
    congrArg RustMergeSlots.Buffer.scratch final, saveFrame.trans scanFrame⟩
  unfold runDown
  change (if 0 < window.input.width - mid ∧ window.input.width - mid < mid ∧
    window.input.width - mid ≤ window.scratch.width ∧
    window.input.base + window.input.width ≤ buffer.input.length ∧
    window.scratch.base + window.scratch.width ≤ buffer.scratch.length then
      (RustOwnedWindow.save window buffer mid 0 (window.input.width - mid)).bind
        (scanDown window less mid (window.input.width - mid) window.input.width 0 0) else none) = _
  rw [remaining, ite_eq_left ready, ranSave]
  exact ranScan

def scratchPrefix (window : Pair) (width : Nat) : Pair :=
  ⟨window.input, ⟨window.scratch.base, width⟩⟩

private theorem widen_frame (window : Pair) (width : Nat) (before after : Buffer T)
    (bound : width ≤ window.scratch.width)
    (frame : Framed (scratchPrefix window width) before after) : Framed window before after := by
  refine ⟨⟨frame.exterior.1, ?_⟩, frame.inputLength, frame.scratchLength, frame.owned⟩
  intro index outside
  apply frame.exterior.2
  change index < window.scratch.base ∨ window.scratch.base + width ≤ index
  rcases outside with beforeBase | afterEnd
  · exact Or.inl beforeBase
  · exact Or.inr (by omega)

def refuses (window : Pair) (mid : Nat) : Prop :=
  mid = 0 ∨ window.input.width ≤ mid ∨ window.scratch.width < min mid (window.input.width - mid)

/-- The idle branch preserves the complete buffer, even if its scratch
window contains owners. Ill-formed windows reject before dispatch. -/
theorem runWindow_idle (window : Pair) (less : T → T → Bool) (mid : Nat)
    (buffer : Buffer T) (fits : window.Fits buffer) (idle : refuses window mid) :
    runWindow window less mid buffer = some ⟨buffer, none, []⟩ := by
  have bounds : window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length := fits
  unfold runWindow
  unfold refuses at idle
  dsimp only
  rw [ite_eq_left bounds, ite_eq_left idle]

theorem runWindow_malformed (window : Pair) (less : T → T → Bool) (mid : Nat)
    (buffer : Buffer T) (outside : ¬ window.Fits buffer) :
    runWindow window less mid buffer = none := by
  have bounds : ¬ (window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length) := outside
  unfold runWindow
  dsimp only
  rw [ite_eq_right bounds]

theorem runWindow_contract (window : Pair) (less : T → T → Bool) (mid : Nat)
    (entries : List T) (buffer : Buffer T) (fits : window.Fits buffer)
    (width : window.input.width = entries.length)
    (live : projectSlots (window.input.slice buffer.input) = entries.map some)
    (vacant : ¬ refuses window mid →
      ((projectSlots (window.scratch.slice buffer.scratch)).take
        (min mid (window.input.width - mid))) = List.replicate (min mid (window.input.width - mid)) none) :
    let semantic := RustMergeRuns.run less window.scratch.width mid entries
    ∃ result, runWindow window less mid buffer = some result ∧ result.direction = semantic.direction ∧
      result.events = semantic.events ∧
      window.input.slice result.buffer.input = RustOwnedPartition.liveSlots semantic.output ∧
      Framed window buffer result.buffer ∧
      (¬ refuses window mid →
        projectSlots ((scratchPrefix window (min mid (window.input.width - mid))).scratch.slice
          result.buffer.scratch) = List.replicate (min mid (window.input.width - mid)) none) := by
  dsimp only
  by_cases idle : refuses window mid
  · have refused : RustMergeRuns.run less window.scratch.width mid entries = RustMergeRuns.idle entries := by
      apply RustMergeRuns.run_refused
      simpa only [refuses, width] using idle
    refine ⟨⟨buffer, none, []⟩, runWindow_idle _ _ _ _ fits idle, ?_, ?_, ?_,
      Framed.refl window buffer, fun notIdle => (notIdle idle).elim⟩
    · rw [refused]; rfl
    · rw [refused]; rfl
    · rw [refused]
      exact live_of_project _ _ live
  · let left := entries.take mid
    let right := entries.drop mid
    let shorter := min mid (window.input.width - mid)
    let active := scratchPrefix window shorter
    have eligible : ¬ (mid = 0 ∨ entries.length ≤ mid ∨
        window.scratch.width < min mid (entries.length - mid)) := by
      simpa only [refuses, width] using idle
    have activeGuard : ¬ (mid = 0 ∨ window.input.width ≤ mid ∨
        window.scratch.width < min mid (window.input.width - mid)) := idle
    have positive : 0 < mid := by omega
    have middle : mid < entries.length := by omega
    have admitted : shorter ≤ window.scratch.width := by change ¬ _ at eligible; dsimp only [shorter]; omega
    have leftLength : left.length = mid := List.length_take_of_le middle.le
    have rightLength : right.length = window.input.width - mid := by
      rw [width]
      exact List.length_drop
    have inputWidth : active.input.width = left.length + right.length := by
      change window.input.width = left.length + right.length
      rw [leftLength, rightLength]
      omega
    have bounds : window.input.base + window.input.width ≤ buffer.input.length ∧
        window.scratch.base + window.scratch.width ≤ buffer.scratch.length := fits
    have fitActive : active.Fits buffer := ⟨fits.1, by
      change window.scratch.base + shorter ≤ buffer.scratch.length
      omega⟩
    have scratch : projectSlots (active.scratch.slice buffer.scratch) = List.replicate shorter none := by
      have slicePrefix : active.scratch.slice buffer.scratch = (window.scratch.slice buffer.scratch).take shorter := by
        simp only [active, scratchPrefix, RustOwnedWindow.Window.slice, List.take_take,
          Nat.min_eq_left admitted]
      rw [slicePrefix]
      simpa only [projectSlots, List.map_take] using vacant idle
    have represented : (active.slice buffer).project =
        RustMergeSlots.Buffer.ofList (left ++ right) active.scratch.width := by
      change RustMergeSlots.Buffer.mk (projectSlots (window.input.slice buffer.input))
        (projectSlots (active.scratch.slice buffer.scratch)) = _
      rw [live, scratch]
      simp only [RustMergeSlots.Buffer.ofList, left, right, List.take_append_drop]
      rfl
    by_cases forward : mid ≤ window.input.width - mid
    · have chosen : RustMergeRuns.run less window.scratch.width mid entries =
          RustMergeRuns.executeUp less left right :=
        RustMergeRuns.run_up less _ _ _ positive middle (by omega) (by omega)
      have space : left.length ≤ active.scratch.width := by
        change left.length ≤ shorter
        rw [leftLength]
        exact (Nat.min_eq_left forward).ge
      obtain ⟨result, executed, compared, values, released, frames⟩ :=
        RustOwnedMergeUp.runWindow_contract active less left right buffer fitActive
          (by omega) (by omega) space inputWidth represented
      have ran : runWindow window less mid buffer = some ⟨result.buffer, some .up, result.events⟩ := by
        unfold runWindow
        dsimp only
        rw [ite_eq_left bounds, ite_eq_right activeGuard, ite_eq_left forward]
        rw [leftLength] at executed
        change (RustOwnedMergeUp.runWindow active less mid buffer).map _ = _
        rw [executed]
        rfl
      rw [chosen]
      exact ⟨⟨result.buffer, some .up, result.events⟩, ran, rfl, compared, values,
        widen_frame window shorter buffer _ admitted frames, fun _ => released⟩
    · have chosen : RustMergeRuns.run less window.scratch.width mid entries =
          RustMergeRuns.executeDown less left right :=
        RustMergeRuns.run_down less _ _ _ positive middle (by omega) (by omega)
      have space : right.length ≤ active.scratch.width := by
        change right.length ≤ shorter
        rw [rightLength]
        exact (Nat.min_eq_right (by omega)).ge
      obtain ⟨result, executed, compared, values, released, frames⟩ :=
        runDown_contract active less left right buffer fitActive (by omega) (by omega)
          space inputWidth represented
      have ran : runWindow window less mid buffer = some ⟨result.buffer, some .down, result.events⟩ := by
        unfold runWindow
        dsimp only
        rw [ite_eq_left bounds, ite_eq_right activeGuard, ite_eq_right forward]
        rw [leftLength] at executed
        change (runDown active less mid buffer).map _ = _
        rw [executed]
        rfl
      rw [chosen]
      exact ⟨⟨result.buffer, some .down, result.events⟩, ran, rfl, compared, values,
        widen_frame window shorter buffer _ admitted frames, fun _ => released⟩

theorem runWindow_ordered {K : Type v} [LinearOrder K] (key : T → K) (window : Pair) (mid : Nat)
    (entries : List T) (buffer : Buffer T) (fits : window.Fits buffer)
    (width : window.input.width = entries.length)
    (live : projectSlots (window.input.slice buffer.input) = entries.map some)
    (vacant : ¬ refuses window mid →
      (projectSlots (window.scratch.slice buffer.scratch)).take (min mid (window.input.width - mid)) =
        List.replicate (min mid (window.input.width - mid)) none)
    (space : min mid (entries.length - mid) ≤ window.scratch.width)
    (left : (entries.take mid).Pairwise (fun a b => key a ≤ key b))
    (right : (entries.drop mid).Pairwise (fun a b => key a ≤ key b)) :
    ∃ result output, runWindow window (RustInsertionSort.keyLess key) mid buffer = some result ∧
      window.input.slice result.buffer.input = RustOwnedPartition.liveSlots output ∧
      output.Pairwise (fun a b => key a ≤ key b) ∧
      ∀ wanted, output.filter (fun x => decide (key x = wanted)) =
        entries.filter (fun x => decide (key x = wanted)) := by
  obtain ⟨result, executed, _, _, values, _, _⟩ :=
    runWindow_contract window (RustInsertionSort.keyLess key) mid entries buffer fits width live vacant
  exact ⟨result, _, executed, values,
    RustMergeRuns.run_sorted key window.scratch.width mid entries left right space,
    fun wanted => RustMergeRuns.run_filter_key key wanted window.scratch.width mid entries left right⟩

namespace Controls

def observe (less : T → T → Bool) (entries : List T) (mid : Nat)
    (scratch : List (Cell T)) (sentinel : T) :
    Option (Option RustMergeRuns.Direction × List (Option T) × List Bool × List (Option T)) :=
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨1, scratch.length⟩⟩
  let buffer : Buffer T := ⟨.live sentinel :: RustOwnedPartition.liveSlots entries, .live sentinel :: scratch⟩
  (runWindow window less mid buffer).map fun result =>
    (result.direction, result.buffer.project.input, result.events.map (·.answer), result.buffer.project.scratch)

def lessNat (a b : Nat) : Bool := decide (a < b)

theorem backward_restores_saved_right :
    observe lessNat [3, 4, 5, 1, 2] 3 [.vacant (some 70), .vacant none, .live 77] 99 =
      some (some .down, [some 99, some 1, some 2, some 3, some 4, some 5],
        [true, true, true], [some 99, none, none, some 77]) := by rfl

theorem backward_equal_key_preserves_order :
    observe (fun a b : Nat × Nat => decide (a.1 < b.1))
      [(1, 10), (2, 20), (3, 30), (3, 40)] 3 [.vacant (some (7, 8))] (99, 0) =
      some (some .down, [some (99, 0), some (1, 10), some (2, 20), some (3, 30), some (3, 40)],
        [false], [some (99, 0), none]) := by rfl

theorem equal_lengths_use_forward :
    observe lessNat [2, 1] 1 [.vacant none] 99 =
      some (some .up, [some 99, some 1, some 2], [true], [some 99, none]) := by rfl

theorem insufficient_scratch_is_read_only :
    observe lessNat [3, 4, 1, 2] 2 [.live 77] 99 =
      some (none, [some 99, some 3, some 4, some 1, some 2], [], [some 99, some 77]) := by rfl

theorem invalid_split_is_read_only :
    observe lessNat [3, 1] 0 [.live 77] 99 =
      some (none, [some 99, some 3, some 1], [], [some 99, some 77]) := by rfl

theorem accessed_live_scratch_rejects :
    observe lessNat [2, 1] 1 [.live 77] 99 = none := by rfl

end Controls

end RegexRel.RustOwnedMergeWindow
