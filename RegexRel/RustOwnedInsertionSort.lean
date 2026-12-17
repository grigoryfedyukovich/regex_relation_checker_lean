module

public import RegexRel.RustOwnedWindow
public import RegexRel.RustInsertionSort

@[expose] public section

namespace RegexRel.RustOwnedInsertionSort

open RustOwnedStorage
open RustOwnedWindow (Window)
open RustInsertionSort (HoleState)

universe u v
variable {T : Type u}

/-- A saved element has one owner even while its old cell retains its payload. -/
structure Active (T : Type u) where
  cells : List (Cell T)
  temp : Option T

def Active.project (s : Active T) : RustInsertionSort.Buffer T :=
  ⟨projectSlots s.cells, s.temp⟩

def Active.read (s : Active T) (index : Nat) : Option T :=
  s.cells[index]?.bind Cell.owned

def Active.save (s : Active T) (index : Nat) : Option (Active T) :=
  match s.temp, s.cells[index]? with
  | none, some (.live value) => some ⟨s.cells.set index (.vacant (some value)), some value⟩
  | _, _ => none

def Active.move (s : Active T) (source dest : Nat) : Option (Active T) :=
  ((Buffer.mk s.cells []).moveInput source dest).map fun moved => ⟨moved.input, s.temp⟩

def Active.fill (s : Active T) (index : Nat) : Option (Active T) :=
  match s.temp, s.cells[index]? with
  | some value, some (.vacant _) => some ⟨s.cells.set index (.live value), none⟩
  | _, _ => none

def Active.owned (s : Active T) : List T :=
  s.temp.toList ++ (projectSlots s.cells).filterMap id

theorem Active.save_preserves (s next : Active T) (i : Nat) (ran : s.save i = some next) :
    next.owned.Perm s.owned := by
  unfold save at ran
  split at ran
  · rename_i value empty live
    cases ran
    have slot : (projectSlots s.cells)[i]? = some (some value) := by
      simp [projectSlots_get, live, Cell.owned]
    simpa [owned, empty, projectSlots_set, Cell.owned] using
      RustMergeSlots.Buffer.set_none_owned_perm (projectSlots s.cells) i value slot
  · cases ran

theorem Active.move_preserves (s next : Active T) (source dest : Nat)
    (ran : s.move source dest = some next) : next.owned.Perm s.owned := by
  unfold move at ran
  let base : Buffer T := ⟨s.cells, []⟩
  change (base.moveInput source dest).map (fun moved => Active.mk moved.input s.temp) = some next at ran
  cases executed : base.moveInput source dest with
  | none => simp [executed] at ran
  | some moved =>
    rw [executed] at ran
    simp only [Option.map_some, Option.some.injEq] at ran
    subst next
    obtain ⟨value, stale, live, vacant, rfl⟩ :=
      (Buffer.moveInput_success_iff base moved source dest).mp executed
    have owners := Buffer.inputTransfer_owned_perm base source dest value stale live vacant
    have localOwners :
        ((projectSlots (base.inputTransfer source dest value).input).filterMap id).Perm
          ((projectSlots base.input).filterMap id) := by
      simpa [Buffer.owned, Buffer.project, Buffer.inputTransfer, base, RustMergeSlots.Buffer.owned,
        projectSlots] using owners
    exact localOwners.append_left s.temp.toList

theorem Active.fill_preserves (s next : Active T) (i : Nat)
    (ran : s.fill i = some next) : next.owned.Perm s.owned := by
  unfold fill at ran
  split at ran
  · rename_i value stale held hole
    cases ran
    have vacant : (projectSlots s.cells)[i]? = some none := by
      simp [projectSlots_get, hole, Cell.owned]
    simpa [owned, held, projectSlots_set, Cell.owned] using
      RustMergeSlots.Buffer.set_some_owned_perm (projectSlots s.cells) i value vacant
  · cases ran

private theorem live_cell_of_project (s : Active T) (i : Nat) (x : T)
    (atSlot : s.project.slots[i]? = some (some x)) : s.cells[i]? = some (.live x) := by
  change (projectSlots s.cells)[i]? = some (some x) at atSlot
  rw [projectSlots_get] at atSlot
  cases hit : s.cells[i]? with
  | none => simp [hit] at atSlot
  | some cell =>
    cases cell with
    | vacant stale => simp [hit, Cell.owned] at atSlot
    | live value =>
      simp [hit, Cell.owned] at atSlot
      cases atSlot
      rfl

private theorem vacant_cell_of_project (s : Active T) (i : Nat)
    (atSlot : s.project.slots[i]? = some none) :
    ∃ stale, s.cells[i]? = some (.vacant stale) := by
  change (projectSlots s.cells)[i]? = some none at atSlot
  rw [projectSlots_get] at atSlot
  cases hit : s.cells[i]? with
  | none => simp [hit] at atSlot
  | some cell =>
    cases cell with
    | vacant stale => exact ⟨stale, rfl⟩
    | live value => simp [hit, Cell.owned] at atSlot

private theorem read_live (s : Active T) (i : Nat) (x : T)
    (atSlot : s.project.slots[i]? = some (some x)) : s.read i = some x := by
  simp [Active.read, live_cell_of_project s i x atSlot, Cell.owned]

theorem checkedSave (s : Active T) (i : Nat) (x : T)
    (slot : s.project.slots[i]? = some (some x)) (empty : s.project.temp = none) :
    ∃ next, s.save i = some next ∧ next.project = s.project.save i := by
  have live := live_cell_of_project s i x slot
  change s.temp = none at empty
  refine ⟨⟨s.cells.set i (.vacant (some x)), some x⟩, ?_, ?_⟩
  · simp [Active.save, empty, live]
  · simp [Active.project, RustInsertionSort.Buffer.save, projectSlots_set, projectSlots_get,
      live, Cell.owned]

theorem checkedMove (s : Active T) (source dest : Nat) (x : T)
    (live : s.project.slots[source]? = some (some x))
    (vacant : s.project.slots[dest]? = some none) :
    ∃ next, s.move source dest = some next ∧ next.project = s.project.move source dest := by
  have sourceCell := live_cell_of_project s source x live
  obtain ⟨stale, destCell⟩ := vacant_cell_of_project s dest vacant
  refine ⟨⟨(s.cells.set source (.vacant (some x))).set dest (.live x), s.temp⟩, ?_, ?_⟩
  · simp [Active.move, Buffer.moveInput, Buffer.inputTransfer, sourceCell, destCell]
  · simp [Active.project, RustInsertionSort.Buffer.move, projectSlots_set, projectSlots_get,
      sourceCell, Cell.owned]

theorem checkedFill (s : Active T) (i : Nat) (x : T)
    (slot : s.project.slots[i]? = some none) (kept : s.project.temp = some x) :
    ∃ next, s.fill i = some next ∧ next.project = s.project.fill i := by
  obtain ⟨stale, cell⟩ := vacant_cell_of_project s i slot
  change s.temp = some x at kept
  refine ⟨⟨s.cells.set i (.live x), none⟩, ?_, ?_⟩
  · simp [Active.fill, kept, cell]
  · simp [Active.project, RustInsertionSort.Buffer.fill, projectSlots_set, kept, Cell.owned]

/-- Score the live predecessor against the temporary after each move. -/
def sift (less : T → T → Bool) : Nat → Active T → Option (Active T)
  | 0, s => s.fill 0
  | hole + 1, s =>
    match s.temp, s.read hole with
    | some current, some previous =>
      if less current previous then
        (s.move hole (hole + 1)).bind (sift less hole)
      else s.fill (hole + 1)
    | _, _ => none

/-- In the false comparison branch neither the source nor the temporary is written. -/
def insertAt (less : T → T → Bool) (tail : Nat) (s : Active T) : Option (Active T) :=
  if tail = 0 then some s
  else match s.read tail, s.read (tail - 1) with
  | some current, some previous =>
    if less current previous then
      (s.save tail).bind fun saved =>
        (saved.move (tail - 1) tail).bind (sift less (tail - 1))
    else some s
  | _, _ => none

def runLocal (less : T → T → Bool) : Nat → Nat → Active T → Option (Active T)
  | 0, _, s => some s
  | remaining + 1, tail, s =>
    (insertAt less tail s).bind (runLocal less remaining (tail + 1))

def runWindow (window : Window) (less : T → T → Bool) (buffer : Buffer T)
    (temp : Option T) : Option (Buffer T × Option T) :=
  if window.base + window.width ≤ buffer.input.length then
    match temp with
    | some _ => none
    | none =>
      (runLocal less (window.width - 1) 1 ⟨window.slice buffer.input, none⟩).map
        fun done =>
          (⟨buffer.input.take window.base ++ done.cells ++
            buffer.input.drop (window.base + window.width), buffer.scratch⟩, done.temp)
  else none

private theorem fill_hole (s : Active T) (hole : HoleState T) (projected : s.project = hole.buffer) :
    ∃ done, s.fill hole.hole = some done ∧ done.project = RustInsertionSort.Buffer.ofList hole.values := by
  obtain ⟨done, filled, agreement⟩ := checkedFill s hole.hole hole.current
    (by rw [projected]; exact hole.slots_hole) (by rw [projected]; rfl)
  exact ⟨done, filled, agreement.trans (by rw [projected, hole.fill_buffer])⟩

private theorem move_hole (s : Active T) (hole : HoleState T) (previous : T) (rest : List T)
    (shape : hole.beforeRev = previous :: rest) (projected : s.project = hole.buffer) :
    ∃ next, s.move (hole.hole - 1) hole.hole = some next ∧
      next.project = (hole.move previous rest).buffer := by
  obtain ⟨next, moved, agreement⟩ := checkedMove s (hole.hole - 1) hole.hole previous
    (by rw [projected]; exact hole.slots_previous previous rest shape)
    (by rw [projected]; exact hole.slots_hole)
  exact ⟨next, moved, agreement.trans (by rw [projected, hole.move_buffer previous rest shape])⟩

private theorem sift_exact (less : T → T → Bool) (beforeRev : List T)
    (current : T) (after suffix : List T) (s : Active T)
    (projected : s.project = (HoleState.mk beforeRev current after suffix).buffer) :
    ∃ done, sift less beforeRev.length s = some done ∧
      done.project = RustInsertionSort.Buffer.ofList
        ((RustInsertionSort.sift less current beforeRev after).output ++ suffix) := by
  induction beforeRev generalizing after s with
  | nil =>
    obtain ⟨done, filled, owned⟩ := fill_hole s ⟨[], current, after, suffix⟩ projected
    exact ⟨done, filled, by simpa [HoleState.values, RustInsertionSort.sift, List.append_assoc] using owned⟩
  | cons previous rest ih =>
    let hole : HoleState T := ⟨previous :: rest, current, after, suffix⟩
    have temp : s.temp = some current := congrArg RustInsertionSort.Buffer.temp projected
    have read : s.read rest.length = some previous :=
      read_live s rest.length previous (by
        rw [projected]
        exact hole.slots_previous previous rest rfl)
    by_cases shouldMove : less current previous = true
    · obtain ⟨next, moved, owned⟩ := move_hole s hole previous rest rfl projected
      obtain ⟨done, completed, result⟩ := ih (previous :: after) next owned
      have movedExact : s.move rest.length (rest.length + 1) = some next := by
        simpa [hole, HoleState.hole] using moved
      refine ⟨done, ?_, ?_⟩
      · simpa [sift, temp, read, shouldMove, movedExact] using completed
      · simpa [RustInsertionSort.sift, RustInsertionSort.Result.prepend, shouldMove] using result
    · obtain ⟨done, filled, owned⟩ := fill_hole s hole projected
      refine ⟨done, ?_, ?_⟩
      · simpa [sift, temp, read, shouldMove, hole, HoleState.hole] using filled
      · simpa [hole, HoleState.values, RustInsertionSort.sift, shouldMove, List.append_assoc] using owned

private theorem insert_exact_rev (less : T → T → Bool) (beforeRev : List T) (current : T)
    (suffix : List T) (s : Active T)
    (projected : s.project = RustInsertionSort.Buffer.ofList (beforeRev.reverse ++ current :: suffix)) :
    ∃ done, insertAt less beforeRev.length s = some done ∧
      done.project = RustInsertionSort.Buffer.ofList
        ((RustInsertionSort.insertReversed less current beforeRev).output ++ suffix) := by
  cases beforeRev with
  | nil => exact ⟨s, rfl, projected⟩
  | cons previous rest =>
    let front := (previous :: rest).reverse
    have frontLength : front.length = rest.length + 1 := by simp [front]
    have frontText : front = rest.reverse ++ [previous] := by simp [front]
    have tailSlot : s.project.slots[rest.length + 1]? = some (some current) := by
      rw [projected, ← frontLength]
      change (List.map some (front ++ current :: suffix))[front.length]? = _
      rw [List.map_append, List.getElem?_append_right (by simp)]
      simp
    have previousSlot : s.project.slots[rest.length]? = some (some previous) := by
      rw [projected]
      change (List.map some (front ++ current :: suffix))[rest.length]? = _
      simp [frontText, List.map_append, List.append_assoc]
    have first := read_live s (rest.length + 1) current tailSlot
    have second := read_live s rest.length previous previousSlot
    by_cases shouldMove : less current previous = true
    · obtain ⟨saved, savedBy, savedProjected⟩ := checkedSave s (rest.length + 1) current
        tailSlot (by rw [projected]; rfl)
      have holeProject : saved.project = (HoleState.mk (previous :: rest) current [] suffix).buffer := by
        rw [savedProjected, projected, ← frontLength]
        simpa [front] using HoleState.save_initial front current suffix
      obtain ⟨shifted, moved, shiftedProject⟩ :=
        move_hole saved ⟨previous :: rest, current, [], suffix⟩ previous rest rfl holeProject
      obtain ⟨done, completed, result⟩ := sift_exact less rest current [previous] suffix shifted shiftedProject
      have shiftedBy : saved.move rest.length (rest.length + 1) = some shifted := by
        simpa [HoleState.hole] using moved
      refine ⟨done, ?_, ?_⟩
      · simpa [insertAt, first, second, shouldMove, savedBy, shiftedBy] using completed
      · simpa [RustInsertionSort.insertReversed, RustInsertionSort.Result.prepend, shouldMove] using result
    · refine ⟨s, by simp [insertAt, first, second, shouldMove], ?_⟩
      simpa [RustInsertionSort.insertReversed, shouldMove, List.append_assoc] using projected

theorem loop_exact (less : T → T → Bool) (front unread : List T) (s : Active T)
    (projected : s.project = RustInsertionSort.Buffer.ofList (front ++ unread)) :
    ∃ done, runLocal less unread.length front.length s = some done ∧
      done.project = RustInsertionSort.Buffer.ofList (RustInsertionSort.loop less front unread).output := by
  induction unread generalizing front s with
  | nil => exact ⟨s, rfl, by simpa [RustInsertionSort.loop] using projected⟩
  | cons current rest ih =>
    obtain ⟨inserted, ran, insertProject⟩ := insert_exact_rev less front.reverse current rest s
      (by simpa using projected)
    rw [List.length_reverse] at ran
    let next := (RustInsertionSort.insertTail less front current).output
    have len : next.length = front.length + 1 := by
      exact (RustInsertionSort.insertTail_perm less front current).length_eq.trans (by simp)
    obtain ⟨done, completed, result⟩ := ih next inserted insertProject
    exact ⟨done, by simpa [runLocal, ran, len] using completed,
      by simpa [RustInsertionSort.loop, RustInsertionSort.Result.prepend] using result⟩

theorem local_exact (less : T → T → Bool) (entries : List T) (s : Active T)
    (projected : s.project = RustInsertionSort.Buffer.ofList entries) :
    ∃ done, runLocal less (entries.length - 1) 1 s = some done ∧
      done.project = RustInsertionSort.Buffer.ofList (RustInsertionSort.run less entries) := by
  cases entries with
  | nil => exact ⟨s, rfl, projected⟩
  | cons first rest =>
    exact loop_exact less [first] rest s projected

/-- Checked live-window sorting, with exact physical frames and vacant temporary. -/
theorem runWindow_contract (window : Window) (less : T → T → Bool) (buffer : Buffer T)
    (entries : List T) (fits : window.Fits buffer.input)
    (projected : projectSlots (window.slice buffer.input) = entries.map some) :
    ∃ done, runWindow window less buffer none = some (done, none) ∧
      done.input.length = buffer.input.length ∧ done.scratch = buffer.scratch ∧
      done.input.take window.base = buffer.input.take window.base ∧
      done.input.drop (window.base + window.width) = buffer.input.drop (window.base + window.width) ∧
      projectSlots (window.slice done.input) = (RustInsertionSort.run less entries).map some := by
  let active : Active T := ⟨window.slice buffer.input, none⟩
  have count : entries.length = window.width := by
    have same := congrArg List.length projected
    simpa [window.slice_length _ fits] using same.symm
  obtain ⟨out, ran, final⟩ := local_exact less entries active
    (by simp [active, Active.project, RustInsertionSort.Buffer.ofList, projected])
  let done : Buffer T := ⟨buffer.input.take window.base ++ out.cells ++
    buffer.input.drop (window.base + window.width), buffer.scratch⟩
  have vacant : out.temp = none := congrArg RustInsertionSort.Buffer.temp final
  have owners : projectSlots out.cells = (RustInsertionSort.run less entries).map some :=
    congrArg RustInsertionSort.Buffer.slots final
  have outCount : out.cells.length = window.width := by
    have same := congrArg List.length owners
    simpa [count, (RustInsertionSort.run_perm less entries).length_eq] using same
  have prefixCount : (buffer.input.take window.base).length = window.base := by
    unfold Window.Fits at fits
    simp [List.length_take, Nat.min_eq_left (show window.base ≤ buffer.input.length by omega)]
  refine ⟨done, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · have ran' : runLocal less (window.width - 1) 1 active = some out := by rwa [← count]
    have bound : window.base + window.width ≤ buffer.input.length := fits
    simp [runWindow, bound, active, ran', vacant, done]
  · unfold Window.Fits at fits
    simp only [done, List.length_append, List.length_drop, prefixCount, outCount]
    omega
  · simp only [done, List.append_assoc]
    simpa only [prefixCount] using (List.take_append_length
      (l₁ := buffer.input.take window.base)
      (l₂ := out.cells ++ buffer.input.drop (window.base + window.width)))
  · change (buffer.input.take window.base ++ out.cells ++
      buffer.input.drop (window.base + window.width)).drop (window.base + window.width) = _
    have length : (buffer.input.take window.base ++ out.cells).length = window.base + window.width := by
      simp [prefixCount, outCount]
    rw [← length, List.drop_append_length]
  · simp only [done, Window.slice, List.append_assoc]
    have dropPrefix : (buffer.input.take window.base ++
        (out.cells ++ buffer.input.drop (window.base + window.width))).drop window.base =
          out.cells ++ buffer.input.drop (window.base + window.width) := by
      simpa only [prefixCount] using (List.drop_append_length
        (l₁ := buffer.input.take window.base)
        (l₂ := out.cells ++ buffer.input.drop (window.base + window.width)))
    have takeWindow : (out.cells ++ buffer.input.drop (window.base + window.width)).take
        window.width = out.cells := by
      simpa only [outCount] using (List.take_append_length
        (l₁ := out.cells) (l₂ := buffer.input.drop (window.base + window.width)))
    rw [dropPrefix, takeWindow, owners]

theorem runWindow_ordered {K : Type v} [LinearOrder K] (key : T → K) (window : Window)
    (buffer : Buffer T) (entries : List T) (fits : window.Fits buffer.input)
    (projected : projectSlots (window.slice buffer.input) = entries.map some) :
    ∃ (done : Buffer T) (result : List T),
      runWindow window (RustInsertionSort.keyLess key) buffer none = some (done, none) ∧
      projectSlots (window.slice done.input) = result.map some ∧
      result.Perm entries ∧ result.Pairwise (fun a b => key a ≤ key b) ∧
      ∀ k, result.filter (fun item => decide (key item = k)) =
        entries.filter (fun item => decide (key item = k)) := by
  obtain ⟨done, ran, _, _, _, _, slots⟩ := runWindow_contract window
    (RustInsertionSort.keyLess key) buffer entries fits projected
  exact ⟨done, _, ran, slots, RustInsertionSort.run_perm _ _, RustInsertionSort.run_sorted _ _,
    fun k => RustInsertionSort.run_filter_key key k entries⟩

namespace Controls

def less (x y : Nat) : Bool := decide (x < y)

def view (entries : List Nat) (base width : Nat) (temp : Option Nat) :=
  (runWindow ⟨base, width⟩ less (Buffer.ofList entries 1) temp).map
    (fun (output, finalTemp) => (projectSlots output.input, projectSlots output.scratch, finalTemp))

theorem empty_unchanged : view [9, 7] 1 0 none = some ([some 9, some 7], [none], none) := rfl

theorem singleton_unchanged : view [9, 7] 1 1 none = some ([some 9, some 7], [none], none) := rfl

theorem no_move : view [0, 1, 2, 3] 0 4 none = some ([some 0, some 1, some 2, some 3], [none], none) := rfl

theorem front_shift_offset :
    view [9, 4, 4, 1, 8] 1 3 none = some ([some 9, some 1, some 4, some 4, some 8], [none], none) := rfl

theorem occupied_temp_rejected : view [2, 1] 0 2 (some 3) = none := rfl

theorem live_destination_rejected :
    (Active.mk [Cell.live 3, Cell.live 4] none).move 0 1 = none := rfl

theorem stale_payload_is_not_read :
    (Active.mk [Cell.vacant (some 4)] none).read 0 = none := rfl

end Controls

end RegexRel.RustOwnedInsertionSort
