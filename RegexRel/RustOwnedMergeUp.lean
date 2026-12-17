module

public import RegexRel.RustOwnedQuickSortStep
public import RegexRel.RustOwnedMergeReplay

@[expose] public section

namespace RegexRel.RustOwnedMergeUp

open RustOwnedStorage
open RustOwnedWindow (Pair Window)
open RustOwnedPivotSelection (readLive)
open RustOwnedPartitionWindow (Framed)
open RustMergeReplay (Op Valid ValidTrace)

universe u
variable {T : Type u}

structure Result (T : Type u) where
  buffer : Buffer T
  events : List (RustMergeRuns.Event T)

/-- Read the two current owners. A strict win moves the live input head;
otherwise the buffered left head wins, including on an equal key. -/
def scan (window : Pair) (less : T → T → Bool) (mid rightLength : Nat) :
    Nat → Nat → Nat → Buffer T → Option (Result T)
  | fuel, li, ri, buffer =>
    let destination := li + ri
    if li < mid ∧ ri < rightLength then
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match readLive window.input buffer.input (mid + ri), readLive window.scratch buffer.scratch li with
        | some right, some left =>
          let moveRight := less right left
          let moved := if moveRight then RustOwnedWindow.moveInput window buffer (mid + ri) destination
            else RustOwnedWindow.moveScratch window buffer li destination
          match moved with
          | none => none
          | some next =>
            let nextLeft := if moveRight then li else li + 1
            let nextRight := if moveRight then ri + 1 else ri
            (scan window less mid rightLength fuel nextLeft nextRight next).map fun result =>
              ⟨result.buffer, ⟨li, ri, destination, left, right, moveRight⟩ :: result.events⟩
        | _, _ => none
    else
      (RustOwnedWindow.restore window buffer li destination (mid - li)).map
        (fun following => ⟨following, []⟩)

/-- Execute the forward branch on independently based windows. The initial
fuel is the total unconsumed length and every comparison consumes one head. -/
def runWindow (window : Pair) (less : T → T → Bool) (mid : Nat) (buffer : Buffer T) :
    Option (Result T) :=
  let rightLength := window.input.width - mid
  if 0 < mid ∧ mid ≤ rightLength ∧ mid ≤ window.scratch.width ∧
      window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length then
    (RustOwnedWindow.save window buffer 0 0 mid).bind
      (scan window less mid rightLength window.input.width 0 0)
  else none

theorem readLive_local (window : Window) (slots : List (Cell T)) (index : Nat)
    (fits : window.Fits slots) :
    readLive window slots index = (projectSlots (window.slice slots))[index]?.join := by
  unfold readLive
  rw [window.read_eq_slice slots index fits, projectSlots_get]
  cases (window.slice slots)[index]? with
  | none => rfl
  | some cell => cases cell <;> rfl

private theorem slice_capacity (window : Pair) (buffer : Buffer T) (fit : window.Fits buffer) :
    (window.slice buffer).project.input.length = window.input.width ∧
      (window.slice buffer).project.scratch.length = window.scratch.width := by
  simp only [Buffer.project, Pair.slice, projectSlots_length,
    window.input.slice_length buffer.input fit.1, window.scratch.slice_length buffer.scratch fit.2, and_self]

private theorem index_inside {α : Type u} (slots : List α) (i : Nat) (value : α)
    (get : slots[i]? = some value) : i < slots.length := by
  by_contra outside
  rw [List.getElem?_eq_none (by omega)] at get
  cases get

theorem checkedMoveInput (window : Pair) (buffer : Buffer T) (source destination : Nat)
    (less : T → T → Bool) (fit : window.Fits buffer)
    (valid : Valid less (window.slice buffer).project (.moveInput source destination)) :
    ∃ next, RustOwnedWindow.moveInput window buffer source destination = some next ∧
      (window.slice next).project =
        RustMergeReplay.apply (window.slice buffer).project (.moveInput source destination) ∧
      Framed window buffer next := by
  obtain ⟨⟨value, donor⟩, hole⟩ := valid
  have length := (slice_capacity window buffer fit).1
  have src := (index_inside _ _ _ donor).trans_le length.le
  have dst := (index_inside _ _ _ hole).trans_le length.le
  obtain ⟨localResult, movedLocal, projected⟩ :=
    RustOwnedBulk.valid_moveInput (window.slice buffer) source destination ⟨⟨value, donor⟩, hole⟩
  have translates := RustOwnedWindow.moveInput_translate window buffer source destination src dst
  rw [movedLocal] at translates
  obtain ⟨next, run, exactSlice⟩ := Option.map_eq_some_iff.mp translates
  obtain ⟨inputLength, scratchLength, owned⟩ := RustOwnedWindow.moveInput_contract _ _ _ _ _ run
  exact ⟨next, run, by rw [exactSlice]; exact projected,
    ⟨RustOwnedWindow.moveInput_frames _ _ _ _ _ run, inputLength, scratchLength, owned⟩⟩

theorem checkedMoveScratch (window : Pair) (buffer : Buffer T) (source destination : Nat)
    (less : T → T → Bool) (fit : window.Fits buffer)
    (valid : Valid less (window.slice buffer).project (.moveScratch source destination)) :
    ∃ next, RustOwnedWindow.moveScratch window buffer source destination = some next ∧
      (window.slice next).project =
        RustMergeReplay.apply (window.slice buffer).project (.moveScratch source destination) ∧
      Framed window buffer next := by
  obtain ⟨⟨value, donor⟩, hole⟩ := valid
  have length := slice_capacity window buffer fit
  have src := (index_inside _ _ _ donor).trans_le length.2.le
  have dst := (index_inside _ _ _ hole).trans_le length.1.le
  obtain ⟨localResult, movedLocal, projected⟩ :=
    RustOwnedBulk.valid_moveScratch (window.slice buffer) source destination ⟨⟨value, donor⟩, hole⟩
  have translates := RustOwnedWindow.moveScratch_translate window buffer source destination src dst
  rw [movedLocal] at translates
  obtain ⟨next, run, exactSlice⟩ := Option.map_eq_some_iff.mp translates
  obtain ⟨inputLength, scratchLength, owned⟩ := RustOwnedWindow.moveScratch_contract _ _ _ _ _ run
  exact ⟨next, run, by rw [exactSlice]; exact projected,
    ⟨RustOwnedWindow.moveScratch_frames _ _ _ _ _ run, inputLength, scratchLength, owned⟩⟩

theorem checkedRestore (window : Pair) (buffer : Buffer T) (source destination count : Nat)
    (less : T → T → Bool) (fit : window.Fits buffer)
    (valid : Valid less (window.slice buffer).project (.restore source destination count)) :
    ∃ next, RustOwnedWindow.restore window buffer source destination count = some next ∧
      (window.slice next).project =
        RustMergeReplay.apply (window.slice buffer).project (.restore source destination count) ∧
      Framed window buffer next := by
  have length := slice_capacity window buffer fit
  have src := valid.1.1.trans length.2.le
  have dst := valid.2.1.trans length.1.le
  obtain ⟨localResult, movedLocal, projected⟩ :=
    RustOwnedBulk.valid_restore (window.slice buffer) source destination count valid.1 valid.2
  have translates := RustOwnedWindow.restore_translate window buffer source destination count fit src dst
  rw [movedLocal] at translates
  obtain ⟨next, run, exactSlice⟩ := Option.map_eq_some_iff.mp translates
  obtain ⟨inputLength, scratchLength, owned⟩ := RustOwnedWindow.restore_contract _ _ _ _ _ _ run
  exact ⟨next, run, by rw [exactSlice]; exact projected,
    ⟨RustOwnedWindow.restore_frames _ _ _ fit _ _ _ run, inputLength, scratchLength, owned⟩⟩

private theorem scan_finished (window : Pair) (less : T → T → Bool) (mid rightLength : Nat)
    (fuel li ri : Nat) (buffer : Buffer T) (left right : List T)
    (fit : window.Fits buffer) (leftBound : mid = li + left.length)
    (done : ¬ (li < mid ∧ ri < rightLength))
    (noComparison : left = [] ∨ right = [])
    (valid : ValidTrace less (window.slice buffer).project
      (RustMergeReplay.upOps less mid li ri (li + ri) left right)) :
    ∃ result, scan window less mid rightLength fuel li ri buffer = some result ∧
      result.events = (RustMergeRuns.scan less li ri (li + ri) left right).events ∧
      (window.slice result.buffer).project = RustMergeReplay.replay (window.slice buffer).project
        (RustMergeReplay.upOps less mid li ri (li + ri) left right) ∧
      Framed window buffer result.buffer := by
  have residue : mid - li = left.length := by omega
  have ops : RustMergeReplay.upOps less mid li ri (li + ri) left right =
      [.restore li (li + ri) left.length] := by
    rcases noComparison with rfl | rfl
    · exact RustMergeReplay.upOps_nil_left _ _ _ _ _ _
    · exact RustMergeReplay.upOps_nil_right _ _ _ _ _ _
  have events : (RustMergeRuns.scan less li ri (li + ri) left right).events = [] := by
    rcases noComparison with rfl | rfl
    · simp only [RustMergeRuns.scan]
    · cases left <;> simp only [RustMergeRuns.scan]
  rw [ops] at valid
  obtain ⟨next, restored, projected, frame⟩ :=
    checkedRestore window buffer li (li + ri) left.length less fit valid.1
  refine ⟨⟨next, []⟩, ?_, events.symm, ?_, frame⟩
  · cases fuel <;> rw [scan, ite_eq_right done, residue, restored] <;> rfl
  · rw [ops, RustMergeReplay.replay_cons, RustMergeReplay.replay_nil]
    exact projected

private theorem scan_refines (window : Pair) (less : T → T → Bool) (mid rightLength : Nat)
    (fuel li ri : Nat) (buffer : Buffer T) (left right : List T)
    (fit : window.Fits buffer) (leftBound : mid = li + left.length)
    (rightBound : rightLength = ri + right.length) (enough : left.length + right.length ≤ fuel)
    (valid : ValidTrace less (window.slice buffer).project
      (RustMergeReplay.upOps less mid li ri (li + ri) left right)) :
    ∃ result, scan window less mid rightLength fuel li ri buffer = some result ∧
      result.events = (RustMergeRuns.scan less li ri (li + ri) left right).events ∧
      (window.slice result.buffer).project = RustMergeReplay.replay (window.slice buffer).project
        (RustMergeReplay.upOps less mid li ri (li + ri) left right) ∧
      Framed window buffer result.buffer := by
  induction fuel generalizing li ri buffer left right with
  | zero =>
    have empty : left = [] := List.length_eq_zero_iff.mp (by omega)
    exact scan_finished _ _ _ _ _ _ _ _ _ _ fit leftBound (by simp [empty] at leftBound; omega)
      (Or.inl empty) valid
  | succ fuel ih =>
    cases left with
    | nil =>
      exact scan_finished _ _ _ _ _ _ _ _ _ _ fit leftBound (by simp at leftBound; omega)
        (Or.inl rfl) valid
    | cons a left =>
      cases right with
      | nil =>
        exact scan_finished _ _ _ _ _ _ _ _ _ _ fit leftBound (by simp at rightBound; omega)
          (Or.inr rfl) valid
      | cons b right =>
        have active : li < mid ∧ ri < rightLength := by simp only [List.length_cons] at *; omega
        have ops := RustMergeReplay.upOps_cons less mid li ri (li + ri) a b left right
        have compared : Valid less (window.slice buffer).project
            (.compare false (mid + ri) true li b a (less b a)) := by
          rw [ops] at valid
          exact valid.1
        have readRight : readLive window.input buffer.input (mid + ri) = some b :=
          (readLive_local _ _ _ fit.1).trans compared.1
        have readLeft : readLive window.scratch buffer.scratch li = some a :=
          (readLive_local _ _ _ fit.2).trans compared.2.1
        cases answer : less b a
        · have activeOps : RustMergeReplay.upOps less mid li ri (li + ri) (a :: left) (b :: right) =
              .compare false (mid + ri) true li b a false :: .moveScratch li (li + ri) ::
                RustMergeReplay.upOps less mid (li + 1) ri ((li + 1) + ri) left (b :: right) := by
            rw [ops, answer]
            simp only [Bool.false_eq_true, ite_false, Nat.add_right_comm]
          rw [activeOps] at valid
          obtain ⟨next, moved, projected, firstFrame⟩ :=
            checkedMoveScratch window buffer li (li + ri) less fit valid.2.1
          have remaining : ValidTrace less (window.slice next).project
              (RustMergeReplay.upOps less mid (li + 1) ri ((li + 1) + ri) left (b :: right)) := by
            rw [projected]
            exact valid.2.2
          obtain ⟨result, executed, events, exactProjection, lastFrame⟩ :=
            ih (li + 1) ri next left (b :: right) (firstFrame.fits fit)
              (by simp only [List.length_cons] at leftBound; omega) rightBound
              (by simp only [List.length_cons] at *; omega) remaining
          refine ⟨⟨result.buffer, ⟨li, ri, li + ri, a, b, false⟩ :: result.events⟩,
            ?_, ?_, ?_, firstFrame.trans lastFrame⟩
          · rw [scan, ite_eq_left active]
            simp [readRight, readLeft, answer, moved, executed]
          · simp only [RustMergeRuns.scan, answer, Bool.false_eq_true, ite_false, events,
              Nat.add_right_comm]
          · rw [activeOps, RustMergeReplay.replay_cons, RustMergeReplay.replay_cons, exactProjection,
              projected]
            rfl
        · have activeOps : RustMergeReplay.upOps less mid li ri (li + ri) (a :: left) (b :: right) =
              .compare false (mid + ri) true li b a true :: .moveInput (mid + ri) (li + ri) ::
                RustMergeReplay.upOps less mid li (ri + 1) (li + (ri + 1)) (a :: left) right := by
            rw [ops, answer]
            simp only [ite_true, Nat.add_assoc]
          rw [activeOps] at valid
          obtain ⟨next, moved, projected, firstFrame⟩ :=
            checkedMoveInput window buffer (mid + ri) (li + ri) less fit valid.2.1
          have remaining : ValidTrace less (window.slice next).project
              (RustMergeReplay.upOps less mid li (ri + 1) (li + (ri + 1)) (a :: left) right) := by
            rw [projected]
            exact valid.2.2
          obtain ⟨result, executed, events, exactProjection, lastFrame⟩ :=
            ih li (ri + 1) next (a :: left) right (firstFrame.fits fit) leftBound
              (by simp only [List.length_cons] at rightBound; omega)
              (by simp only [List.length_cons] at *; omega) remaining
          refine ⟨⟨result.buffer, ⟨li, ri, li + ri, a, b, true⟩ :: result.events⟩,
            ?_, ?_, ?_, firstFrame.trans lastFrame⟩
          · rw [scan, ite_eq_left active]
            simp [readRight, readLeft, answer, moved, executed]
          · simp only [RustMergeRuns.scan, answer, ite_true, events, Nat.add_assoc]
          · rw [activeOps, RustMergeReplay.replay_cons, RustMergeReplay.replay_cons, exactProjection,
              projected]
            rfl

theorem checkedSave (window : Pair) (buffer : Buffer T) (source count : Nat)
    (less : T → T → Bool) (fit : window.Fits buffer)
    (valid : Valid less (window.slice buffer).project (.save source count)) :
    ∃ saved, RustOwnedWindow.save window buffer source 0 count = some saved ∧
      (window.slice saved).project =
        RustMergeReplay.apply (window.slice buffer).project (.save source count) ∧
      Framed window buffer saved := by
  let reversed : Pair := ⟨window.scratch, window.input⟩
  let swapped := RustOwnedPartition.swapBuffer buffer
  have canRestore : Valid less (reversed.slice swapped).project (.restore source 0 count) := valid
  obtain ⟨next, moved, projection, _⟩ :=
    checkedRestore reversed swapped source 0 count less ⟨fit.2, fit.1⟩ canRestore
  let saved := RustOwnedPartition.swapBuffer next
  have accepted : RustOwnedWindow.save window buffer source 0 count = some saved := by
    unfold RustOwnedWindow.save
    change (RustOwnedWindow.restore reversed swapped source 0 count).map _ = _
    rw [moved]
    rfl
  obtain ⟨inputLength, scratchLength, owned⟩ := RustOwnedWindow.save_contract _ _ _ _ _ _ accepted
  refine ⟨saved, accepted, ?_,
    ⟨RustOwnedWindow.save_frames _ _ _ fit _ _ _ accepted, inputLength, scratchLength, owned⟩⟩
  have flip := congrArg (fun values : RustMergeSlots.Buffer T =>
    RustMergeSlots.Buffer.mk values.scratch values.input) projection
  simpa only [reversed, swapped, saved, RustOwnedPartition.swapBuffer, Pair.slice, Buffer.project,
    RustMergeReplay.apply, RustMergeSlots.Buffer.save, RustMergeSlots.Buffer.restore,
    List.take_zero, List.nil_append, Nat.zero_add] using flip

theorem live_of_project (cells : List (Cell T)) (values : List T)
    (projection : projectSlots cells = values.map some) :
    cells = RustOwnedPartition.liveSlots values := by
  induction cells generalizing values with
  | nil => cases values <;> simp_all [projectSlots, RustOwnedPartition.liveSlots]
  | cons cell cells ih =>
    cases values with
    | nil => simp [projectSlots] at projection
    | cons value values =>
      have pair : cell.owned = some value ∧ projectSlots cells = values.map some := by
        simpa only [projectSlots, List.map_cons, List.cons.injEq] using projection
      cases cell with
      | vacant _ => simp [Cell.owned] at pair
      | live observed =>
        have equal : observed = value := Option.some.inj pair.1
        subst observed
        rw [ih values pair.2]
        rfl

/-- Whole-window execution returns the exact forward merge and observations.
The initial scratch window may contain stale payload in any vacant cell. -/
theorem runWindow_contract (window : Pair) (less : T → T → Bool)
    (left right : List T) (buffer : Buffer T) (fits : window.Fits buffer)
    (leftNonempty : 0 < left.length) (direction : left.length ≤ right.length)
    (scratch : left.length ≤ window.scratch.width)
    (inputWidth : window.input.width = left.length + right.length)
    (representation : (window.slice buffer).project =
      RustMergeSlots.Buffer.ofList (left ++ right) window.scratch.width) :
    ∃ result, runWindow window less left.length buffer = some result ∧
      result.events = (RustMergeRuns.executeUp less left right).events ∧
      window.input.slice result.buffer.input =
        RustOwnedPartition.liveSlots (RustMergeRuns.executeUp less left right).output ∧
      projectSlots (window.scratch.slice result.buffer.scratch) =
        List.replicate window.scratch.width none ∧
      Framed window buffer result.buffer := by
  let mid := left.length
  let capacity := window.scratch.width
  have canSave : Valid less (window.slice buffer).project (.save 0 mid) := by
    rw [representation]
    exact RustMergeReplay.valid_save_up less left right capacity scratch
  obtain ⟨saved, ranSave, savedProject, saveFrame⟩ := checkedSave window buffer 0 mid less fits canSave
  have snapshot : (window.slice saved).project =
      (RustMergeSlots.UpState.mk [] 0 left right (capacity - mid)).buffer := by
    rw [savedProject, representation]
    exact RustMergeSlots.UpState.save_initial_capacity left right capacity scratch
  have trace : ValidTrace less (window.slice saved).project
      (RustMergeReplay.upOps less mid 0 0 (0 + 0) left right) := by
    rw [snapshot]
    exact RustMergeReplay.valid_upOps less mid [] 0 0 (capacity - mid) left right (by simp [mid]) rfl
  obtain ⟨result, ranScan, events, projection, scanFrame⟩ :=
    scan_refines window less mid right.length window.input.width 0 0 saved left right
      (saveFrame.fits fits) (by simp [mid]) (by simp) (by rw [inputWidth]) trace
  have final : (window.slice result.buffer).project = RustMergeSlots.Buffer.ofList
      (RustMergeRuns.executeUp less left right).output capacity := by
    rw [projection, snapshot]
    change RustMergeReplay.replay (RustMergeSlots.UpState.mk [] 0 left right (capacity - mid)).buffer
      (RustMergeReplay.upOps less mid 0 0 0 left right) = _
    have replayed := RustMergeReplay.replay_upOps less mid [] 0 0 (capacity - mid) left right
      (by simp [mid]) rfl
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at replayed
    rw [replayed, RustMergeRuns.executeUp_output]
    congr 1
    dsimp only [capacity, mid]
    omega
  have remaining : window.input.width - mid = right.length := by
    dsimp only [mid]
    omega
  have leftFit : window.input.base + window.input.width ≤ buffer.input.length := fits.1
  have rightFit : window.scratch.base + window.scratch.width ≤ buffer.scratch.length := fits.2
  have ready : 0 < mid ∧ mid ≤ right.length ∧ mid ≤ window.scratch.width ∧
      window.input.base + window.input.width ≤ buffer.input.length ∧
      window.scratch.base + window.scratch.width ≤ buffer.scratch.length :=
    ⟨leftNonempty, direction, scratch, leftFit, rightFit⟩
  refine ⟨result, ?_, events, live_of_project _ _ (congrArg RustMergeSlots.Buffer.input final),
    congrArg RustMergeSlots.Buffer.scratch final, saveFrame.trans scanFrame⟩
  unfold runWindow
  change (if 0 < mid ∧ mid ≤ window.input.width - mid ∧ mid ≤ window.scratch.width ∧
    window.input.base + window.input.width ≤ buffer.input.length ∧
    window.scratch.base + window.scratch.width ≤ buffer.scratch.length then
      (RustOwnedWindow.save window buffer 0 0 mid).bind
        (scan window less mid (window.input.width - mid) window.input.width 0 0) else none) = _
  rw [remaining, ite_eq_left ready, ranSave]
  exact ranScan

namespace Controls

def observe (less : T → T → Bool) (left right : List T) (stale : T) :
    Option (List (Option T) × List Bool × List (Option T) × List (Option T)) :=
  let window : Pair := ⟨⟨1, left.length + right.length⟩, ⟨2, left.length⟩⟩
  let input := .live stale :: RustOwnedPartition.liveSlots (left ++ right) ++ [.live stale]
  let scratch := [.live stale, .vacant none] ++ List.replicate left.length (.vacant (some stale))
  (runWindow window less left.length ⟨input, scratch⟩).map fun result =>
    (result.buffer.project.input, result.events.map (·.answer), result.buffer.project.scratch,
      (window.scratch.slice result.buffer.scratch).map Cell.payload)

theorem left_exhausted_at_offset :
    observe (fun a b : Nat => decide (a < b)) [1, 2] [3, 4, 5] 99 =
      some ([some 99, some 1, some 2, some 3, some 4, some 5, some 99], [false, false],
        [some 99, none, none, none], [some 1, some 2]) := by decide +kernel

theorem right_exhausted_restores_gap :
    observe (fun a b : Nat => decide (a < b)) [5, 6] [1, 2, 3] 99 =
      some ([some 99, some 1, some 2, some 3, some 5, some 6, some 99], [true, true, true],
        [some 99, none, none, none], [some 5, some 6]) := by decide +kernel

theorem equal_key_keeps_left_owner_first :
    observe (fun a b : Nat × Nat => decide (a.1 < b.1)) [(2, 10)] [(2, 20)] (99, 0) =
      some ([some (99, 0), some (2, 10), some (2, 20), some (99, 0)], [false],
        [some (99, 0), none, none], [some (2, 10)]) := by rfl

end Controls

end RegexRel.RustOwnedMergeUp
