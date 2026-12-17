module

public import RegexRel.RustOwnedSmallSort
public import RegexRel.RustDriftCreateRun

@[expose] public section

namespace RegexRel.RustOwnedCreateRun

open RustOwnedStorage
open RustOwnedWindow (Window Pair)
open RustOwnedPivotSelection (readLive)
open RustOwnedMergeUp (readLive_local)

universe u v
variable {T : Type u}

/-- Walk the live input. The failed boundary comparison belongs to the
trace, while its current element stays outside the detected run. -/
def scan (window : Window) (cells : List (Cell T)) (less : T → T → Bool)
    (direction : Bool) : Nat → Nat → T → Option (RustRunDetection.Result T)
  | 0, next, _ => some ⟨next, direction, []⟩
  | fuel + 1, next, previous =>
      match readLive window cells next with
      | none => none
      | some current =>
        let answer := less current previous
        let event := RustRunDetection.Event.mk next (next - 1) current previous answer
        if answer = direction then
          (scan window cells less direction fuel (next + 1) current).map fun result =>
            { result with events := event :: result.events }
        else some ⟨next, direction, [event]⟩

def detectWindow (window : Window) (cells : List (Cell T)) (less : T → T → Bool) :
    Option (RustRunDetection.Result T) :=
  if window.base + window.width ≤ cells.length then
    if window.width < 2 then some ⟨window.width, false, []⟩
    else
      match readLive window cells 0, readLive window cells 1 with
      | some first, some second =>
        let direction := less second first
        (scan window cells less direction (window.width - 2) 2 second).map fun found =>
          { found with events := ⟨1, 0, second, first, direction⟩ :: found.events }
      | _, _ => none
  else none

private theorem read_entries (window : Window) (cells : List (Cell T)) (entries : List T)
    (fits : window.Fits cells) (live : projectSlots (window.slice cells) = entries.map some) (i : Nat) :
    readLive window cells i = entries[i]? := by
  rw [readLive_local window cells i fits, live, List.getElem?_map]
  cases entries[i]? <;> rfl

theorem scan_exact (window : Window) (cells : List (Cell T)) (entries : List T)
    (fits : window.Fits cells) (live : projectSlots (window.slice cells) = entries.map some)
    (less : T → T → Bool) (direction : Bool) (next : Nat) (previous : T) (rest : List T)
    (unread : entries.drop next = rest) :
    scan window cells less direction rest.length next previous =
      some (RustRunDetection.scan less direction next previous rest) := by
  induction rest generalizing next previous with
  | nil => rfl
  | cons current remaining ih =>
    have found : entries[next]? = some current := by
      have head := congrArg (fun l : List T => l[0]?) unread
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using head
    have read := (read_entries window cells entries fits live next).trans found
    have unreadTail : entries.drop (next + 1) = remaining := by
      have dropped := congrArg (List.drop 1) unread
      simpa [List.drop_drop, Nat.add_comm] using dropped
    by_cases same : less current previous = direction
    · have continued := ih (next + 1) current unreadTail
      simp [scan, RustRunDetection.scan, read, same, continued]
    · simp [scan, RustRunDetection.scan, read, same]

theorem detectWindow_exact (window : Window) (cells : List (Cell T)) (entries : List T)
    (less : T → T → Bool) (fits : window.Fits cells)
    (live : projectSlots (window.slice cells) = entries.map some) :
    detectWindow window cells less = some (RustRunDetection.detect less entries) := by
  have count : window.width = entries.length := by
    simpa [window.slice_length _ fits] using congrArg List.length live
  have inBounds : window.base + window.width ≤ cells.length := fits
  cases entries with
  | nil =>
    rw [detectWindow, ite_eq_left inBounds]
    simp [count, RustRunDetection.detect]
  | cons first rest =>
    cases rest with
    | nil =>
    rw [detectWindow, ite_eq_left inBounds]
    simp [count, RustRunDetection.detect]
    | cons second tail =>
      have firstRead : readLive window cells 0 = some first := by
        rw [read_entries window cells _ fits live]
        rfl
      have secondRead : readLive window cells 1 = some second := by
        rw [read_entries window cells _ fits live]
        rfl
      have countTail : window.width - 2 = tail.length := by simp [count]
      have scanned := scan_exact window cells (first :: second :: tail) fits live less
        (less second first) 2 second tail rfl
      have long : ¬window.width < 2 := by rw [count]; simp
      simp [detectWindow, RustRunDetection.detect, inBounds, long, firstRead, secondRead, countTail, scanned]

/-- The retained payload at a released endpoint does not grant a second
owner. Saving, shifting, and filling are separately checked. -/
def swap (left right : Nat) (state : RustOwnedInsertionSort.Active T) :
    Option (RustOwnedInsertionSort.Active T) := do
  let saved ← state.save left
  let shifted ← saved.move right left
  shifted.fill right

theorem swap_preserves (left right : Nat) (before after : RustOwnedInsertionSort.Active T)
    (ran : swap left right before = some after) : after.owned.Perm before.owned := by
  change (before.save left).bind (fun saved =>
    (saved.move right left).bind (fun shifted => shifted.fill right)) = some after at ran
  obtain ⟨saved, didSave, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨shifted, didMove, didFill⟩ := Option.bind_eq_some_iff.mp rest
  exact (shifted.fill_preserves after right didFill).trans
    ((saved.move_preserves shifted right left didMove).trans (before.save_preserves saved left didSave))

theorem swap_exact (left right : Nat) (state : RustOwnedInsertionSort.Active T)
    (x y : T) (empty : state.project.temp = none) (distinct : left ≠ right)
    (leftOwner : state.project.slots[left]? = some (some x))
    (rightOwner : state.project.slots[right]? = some (some y)) :
    ∃ after, swap left right state = some after ∧
      after.project = ⟨(state.project.slots.set left (some y)).set right (some x), none⟩ := by
  let slots := state.project.slots
  have leftBound : left < slots.length := (List.getElem?_eq_some_iff.mp leftOwner).choose
  have rightBound : right < slots.length := (List.getElem?_eq_some_iff.mp rightOwner).choose
  obtain ⟨saved, savedBy, savedModel⟩ :=
    RustOwnedInsertionSort.checkedSave state left x leftOwner empty
  have afterSave : saved.project = ⟨slots.set left none, some x⟩ := by
    rw [savedModel]
    simp [RustInsertionSort.Buffer.save, slots, leftOwner]
  have savedLeft : saved.project.slots[left]? = some none := by
    rw [afterSave]
    exact List.getElem?_set_self leftBound
  have savedRight : saved.project.slots[right]? = some (some y) := by
    rw [afterSave]
    exact (List.getElem?_set_ne distinct).trans rightOwner
  obtain ⟨shifted, movedBy, shiftedModel⟩ :=
    RustOwnedInsertionSort.checkedMove saved right left y savedRight savedLeft
  have afterMove : shifted.project =
      ⟨((slots.set left none).set right none).set left (some y), some x⟩ := by
    rw [shiftedModel]
    unfold RustInsertionSort.Buffer.move
    rw [savedRight, afterSave]
    rfl
  have hole : shifted.project.slots[right]? = some none := by
    rw [afterMove]
    change (((slots.set left none).set right none).set left (some y))[right]? = _
    rw [List.getElem?_set_ne distinct, List.getElem?_set_self (by simpa using rightBound)]
  have held : shifted.project.temp = some x := congrArg RustInsertionSort.Buffer.temp afterMove
  obtain ⟨finished, filledBy, finalModel⟩ :=
    RustOwnedInsertionSort.checkedFill shifted right x hole held
  refine ⟨finished, ?_, ?_⟩
  · change (state.save left).bind (fun saved =>
      (saved.move right left).bind (fun shifted => shifted.fill right)) = _
    rw [savedBy, Option.bind_some, movedBy, Option.bind_some, filledBy]
  · rw [finalModel, afterMove]
    change RustInsertionSort.Buffer.mk
      ((((slots.set left none).set right none).set left (some y)).set right (some x)) none = _
    rw [List.set_comm none none distinct, List.set_set, List.set_comm none (some y) distinct.symm,
      List.set_set]

def reverseRange (left right : Nat) : Nat → RustOwnedInsertionSort.Active T →
    Option (RustOwnedInsertionSort.Active T)
  | 0, state => some state
  | fuel + 1, state =>
    if left < right then
      (swap left right state).bind (reverseRange (left + 1) (right - 1) fuel)
    else some state

theorem reverseRange_preserves (left right fuel : Nat)
    (before after : RustOwnedInsertionSort.Active T)
    (ran : reverseRange left right fuel before = some after) : after.owned.Perm before.owned := by
  induction fuel generalizing left right before with
  | zero => cases ran; exact List.Perm.refl _
  | succ fuel ih =>
    unfold reverseRange at ran
    split at ran
    · obtain ⟨next, first, remaining⟩ := Option.bind_eq_some_iff.mp ran
      exact (ih _ _ _ remaining).trans (swap_preserves _ _ _ _ first)
    · cases ran
      exact List.Perm.refl _

private theorem get_middle {A : Type u} (front tail : List A) (value : A) :
    (front ++ value :: tail)[front.length]? = some value := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem set_middle {A : Type u} (front tail : List A) (first second : A) :
    (front ++ first :: tail).set front.length second = front ++ second :: tail := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem swap_endpoints (front middle tail : List T) (first last : T)
    (state : RustOwnedInsertionSort.Active T)
    (projection : state.project = RustInsertionSort.Buffer.ofList (front ++ first :: middle ++ last :: tail)) :
    ∃ swapped, swap front.length (front.length + 1 + middle.length) state = some swapped ∧
      swapped.project = RustInsertionSort.Buffer.ofList (front ++ last :: middle ++ first :: tail) := by
  let pre := front.map some
  let mid := middle.map some
  let post := tail.map some
  let i := front.length
  let j := front.length + 1 + middle.length
  have shape : state.project.slots = pre ++ some first :: (mid ++ some last :: post) := by
    simp [projection, RustInsertionSort.Buffer.ofList, pre, mid, post, List.map_append, List.append_assoc]
  have lenI : pre.length = i := by simp [pre, i]
  have lenJ : (pre ++ some first :: mid).length = j := by simp [pre, mid, j]; omega
  have lenJ' : (pre ++ some last :: mid).length = j := by simp [pre, mid, j]; omega
  have getFirst : state.project.slots[i]? = some (some first) := by
    simpa only [shape, lenI] using get_middle pre (mid ++ some last :: post) (some first)
  have getLast : state.project.slots[j]? = some (some last) := by
    simpa only [shape, lenJ, List.append_assoc, List.cons_append] using
      get_middle (pre ++ some first :: mid) post (some last)
  obtain ⟨swapped, ran, exact⟩ := swap_exact i j state first last
    (by rw [projection]; rfl) (by dsimp [i, j]; omega) getFirst getLast
  refine ⟨swapped, ran, ?_⟩
  have firstSet : (state.project.slots.set i (some last)) = pre ++ some last :: (mid ++ some last :: post) := by
    simpa only [shape, lenI] using set_middle pre (mid ++ some last :: post) (some first) (some last)
  have secondSet :
      (pre ++ some last :: (mid ++ some last :: post)).set j (some first) =
        pre ++ some last :: (mid ++ some first :: post) := by
    simpa only [lenJ', List.append_assoc, List.cons_append] using
      set_middle (pre ++ some last :: mid) post (some last) (some first)
  rw [exact, firstSet, secondSet]
  simp [RustInsertionSort.Buffer.ofList, pre, mid, post, List.map_append, List.append_assoc]

theorem reverseRange_exact (fuel : Nat) (front reversing tail : List T)
    (state : RustOwnedInsertionSort.Active T) (enough : reversing.length ≤ 2 * fuel + 1)
    (projection : state.project = RustInsertionSort.Buffer.ofList (front ++ reversing ++ tail)) :
    ∃ done, reverseRange front.length (front.length + reversing.length - 1) fuel state = some done ∧
      done.project = RustInsertionSort.Buffer.ofList (front ++ reversing.reverse ++ tail) := by
  induction fuel generalizing front reversing tail state with
  | zero =>
    have short : reversing.length ≤ 1 := by omega
    have same : reversing.reverse = reversing := by
      cases reversing with
      | nil => rfl
      | cons a rest => cases rest with
        | nil => rfl
        | cons b remaining => simp at short
    exact ⟨state, rfl, by rw [same]; exact projection⟩
  | succ fuel ih =>
    cases reversing with
    | nil =>
      exact ⟨state, by simp [reverseRange], projection⟩
    | cons first rest =>
      by_cases empty : rest = []
      · subst rest
        exact ⟨state, by simp [reverseRange], projection⟩
      · let middle := rest.dropLast
        let last := rest.getLast empty
        have parts : rest = middle ++ [last] := (List.dropLast_concat_getLast empty).symm
        have count : (first :: rest).length = middle.length + 2 := by
          rw [parts]
          simp
        have current : state.project = RustInsertionSort.Buffer.ofList
            (front ++ first :: middle ++ last :: tail) := by
          rw [projection, parts]
          simp [List.cons_append, List.append_assoc]
        obtain ⟨swapped, firstStep, afterSwap⟩ := swap_endpoints front middle tail first last state current
        let nextFront := front ++ [last]
        let nextTail := first :: tail
        have reordered : swapped.project =
            RustInsertionSort.Buffer.ofList (nextFront ++ middle ++ nextTail) := by
          simpa [nextFront, nextTail, List.append_assoc] using afterSwap
        have nextBound : middle.length ≤ 2 * fuel + 1 := by omega
        obtain ⟨done, completed, result⟩ := ih nextFront middle nextTail swapped nextBound reordered
        have firstBound : front.length < front.length + (first :: rest).length - 1 := by omega
        have high : front.length + (first :: rest).length - 1 = front.length + 1 + middle.length := by omega
        have nextLow : nextFront.length = front.length + 1 := by simp [nextFront]
        have nextHigh : nextFront.length + middle.length - 1 = front.length + 1 + middle.length - 1 := by
          rw [nextLow]
        refine ⟨done, ?_, ?_⟩
        · rw [reverseRange, ite_eq_left firstBound, high, firstStep]
          simpa only [Option.bind_some, nextLow, nextHigh] using completed
        · rw [parts, List.reverse_cons, List.reverse_append]
          simpa [nextFront, nextTail, List.append_assoc] using result

def reverseWindow (window : Window) (buffer : Buffer T) : Option (Buffer T) :=
  if window.base + window.width ≤ buffer.input.length then
    (reverseRange 0 (window.width - 1) (window.width / 2) ⟨window.slice buffer.input, none⟩).map
      (fun done => ⟨RustOwnedSmallSort.place window buffer.input done.cells, buffer.scratch⟩)
  else none

theorem reverseWindow_exact (window : Window) (buffer : Buffer T) (entries : List T)
    (fits : window.Fits buffer.input) (live : projectSlots (window.slice buffer.input) = entries.map some) :
    ∃ done, reverseWindow window buffer = some done ∧
      window.slice done.input = RustOwnedPartition.liveSlots entries.reverse ∧
      done.input.length = buffer.input.length ∧ done.scratch = buffer.scratch ∧
      window.Exterior buffer.input done.input := by
  let start : RustOwnedInsertionSort.Active T := ⟨window.slice buffer.input, none⟩
  have count : window.width = entries.length := by
    simpa [window.slice_length _ fits] using congrArg List.length live
  have valid : start.project = RustInsertionSort.Buffer.ofList ([] ++ entries ++ []) := by
    simp [start, RustOwnedInsertionSort.Active.project, RustInsertionSort.Buffer.ofList, live]
  obtain ⟨last, ran, owners⟩ := reverseRange_exact (window.width / 2) [] entries [] start
    (by omega) valid
  have ranExact : reverseRange 0 (window.width - 1) (window.width / 2) start = some last := by
    simpa only [List.length_nil, Nat.zero_add, count] using ran
  have slotOwners : projectSlots last.cells = entries.reverse.map some := by
    have fields := congrArg RustInsertionSort.Buffer.slots owners
    simpa only [RustOwnedInsertionSort.Active.project, RustInsertionSort.Buffer.ofList,
      List.nil_append, List.append_nil] using fields
  have length : last.cells.length = window.width := by
    simpa [count] using congrArg List.length slotOwners
  let result : Buffer T :=
    ⟨RustOwnedSmallSort.place window buffer.input last.cells, buffer.scratch⟩
  have ranWindow : reverseWindow window buffer = some result := by
    have inside : window.base + window.width ≤ buffer.input.length := fits
    unfold reverseWindow
    rw [ite_eq_left inside]
    change (reverseRange 0 (window.width - 1) (window.width / 2) start).map _ = _
    rw [ranExact]
    rfl
  have frame := RustOwnedSmallSort.place_frames window buffer.input last.cells fits length
  refine ⟨result, ranWindow, ?_, frame.1, rfl, frame.2⟩
  change window.slice (RustOwnedSmallSort.place window buffer.input last.cells) = _
  rw [RustOwnedSmallSort.place_slice _ _ _ fits length]
  exact RustOwnedMergeUp.live_of_project _ _ slotOwners

def inputPrefix (window : Pair) (count : Nat) : Pair :=
  ⟨⟨window.input.base, count⟩, window.scratch⟩

structure Created (T : Type u) where
  buffer : Buffer T
  length : Nat
  sorted : Bool
  events : List (RustRunDetection.Event T)
  action : Option RustDriftCreateRun.Action

def Created.descriptor (run : Created T) : RustDriftRunWord.Run :=
  RustDriftRunWord.encode run.length run.sorted

def fallback (window : Pair) (less : T → T → Bool) (smallElement : Bool)
    (minimum threshold : Nat) (eager : Bool) (buffer : Buffer T)
    (events : List (RustRunDetection.Event T)) : Option (Created T) :=
  if eager then
    let count := min threshold window.input.width
    (RustOwnedSmallSort.runWindow (inputPrefix window count) less smallElement buffer).map
      (fun result => ⟨result, count, true, events, some (.smallSort count)⟩)
  else some ⟨buffer, min minimum window.input.width, false, events, none⟩

def createWindow (window : Pair) (less : T → T → Bool) (smallElement : Bool)
    (minimum threshold : Nat) (eager : Bool) (buffer : Buffer T) : Option (Created T) :=
  if window.input.base + window.input.width ≤ buffer.input.length then
    if minimum ≤ window.input.width then
      (detectWindow window.input buffer.input less).bind fun found =>
        if minimum ≤ found.length then
          if found.reversed then
            (reverseWindow (inputPrefix window found.length).input buffer).map
              (fun result => ⟨result, found.length, true, found.events, some (.reversePrefix found.length)⟩)
          else some ⟨buffer, found.length, true, found.events, none⟩
        else fallback window less smallElement minimum threshold eager buffer found.events
    else fallback window less smallElement minimum threshold eager buffer []
  else none

private theorem prefix_fits (window : Pair) (count : Nat) (buffer : Buffer T)
    (fits : window.Fits buffer) (inside : count ≤ window.input.width) :
    (inputPrefix window count).Fits buffer := by
  have h : window.input.base + window.input.width ≤ buffer.input.length := fits.1
  refine ⟨?_, fits.2⟩
  change window.input.base + count ≤ buffer.input.length
  omega

private theorem prefix_slice (window : Window) (input : List (Cell T)) (count : Nat)
    (inside : count ≤ window.width) : (Window.mk window.base count).slice input =
      (window.slice input).take count := by
  simp only [Window.slice, List.take_take, Nat.min_eq_left inside]

private theorem splice_slice_exact (window : Window) (count : Nat) (before after : List (Cell T))
    (fits : window.Fits before) (capacity : after.length = before.length)
    (inside : count ≤ window.width) (frame : (Window.mk window.base count).Exterior before after) :
    window.slice after = (Window.mk window.base count).slice after ++ (window.slice before).drop count := by
  have afterFits : window.Fits after := by unfold Window.Fits at *; omega
  have sameTail : (window.slice after).drop count = (window.slice before).drop count := by
    apply List.ext_getElem?
    intro i
    by_cases present : count + i < window.width
    · rw [List.getElem?_drop, List.getElem?_drop,
        RustOwnedWindow.read_translate window after (count + i) present,
        RustOwnedWindow.read_translate window before (count + i) present]
      exact frame _ (Or.inr (by dsimp; omega))
    · have countAfter := window.slice_length after afterFits
      have countBefore := window.slice_length before fits
      rw [List.getElem?_eq_none (by simp only [List.length_drop, countAfter]; omega),
        List.getElem?_eq_none (by simp only [List.length_drop, countBefore]; omega)]
  calc
    window.slice after = (window.slice after).take count ++ (window.slice after).drop count :=
      (List.take_append_drop _ _).symm
    _ = (Window.mk window.base count).slice after ++ (window.slice before).drop count := by
      rw [sameTail, prefix_slice _ _ _ inside]

structure Matches (window : Pair) (before : Buffer T) (result : Created T)
    (semantic : RustDriftCreateRun.Result T) : Prop where
  length : result.length = semantic.length
  flag : result.sorted = semantic.sorted
  observations : result.events = semantic.events
  action : result.action = semantic.action
  exact : window.input.slice result.buffer.input = RustOwnedPartition.liveSlots semantic.output
  inputCapacity : result.buffer.input.length = before.input.length
  scratchCapacity : result.buffer.scratch.length = before.scratch.length
  inputFrame : (inputPrefix window result.length).input.Exterior before.input result.buffer.input
  scratchFrame : window.scratch.Exterior before.scratch result.buffer.scratch
  scratchReleased : projectSlots (window.scratch.slice result.buffer.scratch) =
    List.replicate window.scratch.width none

theorem Matches.descriptor_exact {window : Pair} {before : Buffer T} {found : Created T}
    {expected : RustDriftCreateRun.Result T} (agreement : Matches window before found expected) :
    found.descriptor = RustDriftCreateRun.descriptor expected := by
  simp only [Created.descriptor, RustDriftCreateRun.descriptor, agreement.length, agreement.flag]

private theorem live_prefix (window : Pair) (before : Buffer T) (entries : List T) (count : Nat)
    (inside : count ≤ window.input.width)
    (live : projectSlots (window.input.slice before.input) = entries.map some) :
    projectSlots ((inputPrefix window count).input.slice before.input) = (entries.take count).map some := by
  change projectSlots ((Window.mk window.input.base count).slice before.input) = _
  rw [prefix_slice _ _ _ inside]
  simpa only [projectSlots, List.map_take] using congrArg (List.take count) live

private theorem live_suffix_exact (window : Pair) (before after : Buffer T) (entries output : List T)
    (count : Nat) (room : count ≤ window.input.width) (fits : window.Fits before)
    (live : projectSlots (window.input.slice before.input) = entries.map some)
    (capacity : after.input.length = before.input.length)
    (unchanged : (inputPrefix window count).input.Exterior before.input after.input)
    (sorted : (inputPrefix window count).input.slice after.input = RustOwnedPartition.liveSlots output) :
    window.input.slice after.input = RustOwnedPartition.liveSlots (output ++ entries.drop count) := by
  have original := RustOwnedMergeUp.live_of_project _ _ live
  change (Window.mk window.input.base count).slice after.input =
    RustOwnedPartition.liveSlots output at sorted
  rw [splice_slice_exact window.input count before.input after.input fits.1 capacity room unchanged,
    sorted, original]
  simp [RustOwnedPartition.liveSlots, List.map_append, List.map_drop]

universe w
variable {K : Type w} [LinearOrder K]

private theorem fallback_exact (window : Pair) (key : T → K) (smallElement : Bool)
    (minimum threshold : Nat) (eager : Bool) (before : Buffer T) (entries : List T)
    (events : List (RustRunDetection.Event T)) (fits : window.Fits before)
    (count : window.input.width = entries.length)
    (live : projectSlots (window.input.slice before.input) = entries.map some)
    (space : min threshold window.input.width + 16 ≤ window.scratch.width)
    (vacant : projectSlots (window.scratch.slice before.scratch) = List.replicate window.scratch.width none) :
    let semantic := RustDriftCreateRun.fallback
      (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
      minimum threshold eager entries events
    ∃ result, fallback window (RustInsertionSort.keyLess key) smallElement minimum threshold eager before events
      = some result ∧ Matches window before result semantic := by
  cases eager with
  | false =>
    let result : Created T := ⟨before, min minimum window.input.width, false, events, none⟩
    refine ⟨result, rfl, ?_⟩
    refine ⟨?_, rfl, rfl, rfl, RustOwnedMergeUp.live_of_project _ _ live,
      rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, vacant⟩
    change min minimum window.input.width = min minimum entries.length
    rw [count]
  | true =>
    let k := min threshold window.input.width
    let region := inputPrefix window k
    let front := entries.take k
    have room : k ≤ window.input.width := Nat.min_le_right _ _
    obtain ⟨after, ran, exact, inputLength, scratchLength, frame, released⟩ :=
      RustOwnedSmallSort.runWindow_eq_generalModel key region smallElement front before
        (prefix_fits window k before fits room) (live_prefix window before entries k room live) space vacant
    let result : Created T := ⟨after, k, true, events, some (.smallSort k)⟩
    have resultReturned : fallback window (RustInsertionSort.keyLess key) smallElement minimum
        threshold true before events = some result := by
      change (RustOwnedSmallSort.runWindow region (RustInsertionSort.keyLess key) smallElement before).map _
        = _
      rw [ran]
      rfl
    refine ⟨result, resultReturned, ?_⟩
    have kExact : k = min threshold entries.length := by dsimp [k]; rw [count]
    refine ⟨kExact, rfl, rfl, congrArg (fun n => some (RustDriftCreateRun.Action.smallSort n)) kExact, ?_,
      inputLength, scratchLength, frame.1, frame.2, released⟩
    have contains := live_suffix_exact window before after entries _ k room fits live inputLength frame.1 exact
    simpa only [result, RustDriftCreateRun.fallback, ite_true, front, kExact] using contains

theorem createWindow_contract (window : Pair) (key : T → K) (smallElement : Bool)
    (minimum threshold : Nat) (eager : Bool) (before : Buffer T) (entries : List T)
    (fits : window.Fits before) (live : projectSlots (window.input.slice before.input) = entries.map some)
    (space : min threshold window.input.width + 16 ≤ window.scratch.width)
    (vacant : projectSlots (window.scratch.slice before.scratch) = List.replicate window.scratch.width none) :
    let semantic := RustDriftCreateRun.create (RustInsertionSort.keyLess key)
      (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
      minimum threshold eager entries
    ∃ result, createWindow window (RustInsertionSort.keyLess key) smallElement minimum threshold eager before
      = some result ∧ Matches window before result semantic := by
  dsimp only
  let less := RustInsertionSort.keyLess key
  let smallSort := RustStableSmallSort.generalModel less smallElement
  have count : window.input.width = entries.length := by
    simpa [window.input.slice_length _ fits.1] using congrArg List.length live
  have within : window.input.base + window.input.width ≤ before.input.length := fits.1
  by_cases scanStarted : minimum ≤ window.input.width
  · have startEntries : minimum ≤ entries.length := count ▸ scanStarted
    let detected := RustRunDetection.detect less entries
    have runDetect : detectWindow window.input before.input less = some detected :=
      detectWindow_exact _ _ _ _ fits.1 live
    have runRewriting : createWindow window less smallElement minimum threshold eager before =
        (if minimum ≤ detected.length then
          if detected.reversed then
            (reverseWindow (inputPrefix window detected.length).input before).map
              (fun result => ⟨result, detected.length, true, detected.events, some (.reversePrefix detected.length)⟩)
          else some ⟨before, detected.length, true, detected.events, none⟩
        else fallback window less smallElement minimum threshold eager before detected.events) := by
      simp [createWindow, within, scanStarted, runDetect]
    rw [runRewriting]
    by_cases accepts : minimum ≤ detected.length
    · rw [ite_eq_left accepts, RustDriftCreateRun.create_existing less smallSort
        minimum threshold eager entries startEntries accepts]
      have bound : detected.length ≤ window.input.width := by
        rw [count]
        exact RustRunDetection.detect_length_le less entries
      by_cases downward : detected.reversed = true
      · rw [ite_eq_left downward]
        obtain ⟨after, ran, exact, capacity, scratch, frame⟩ :=
          reverseWindow_exact (inputPrefix window detected.length).input before
            (entries.take detected.length) (prefix_fits _ _ _ fits bound).1
            (live_prefix _ _ _ _ bound live)
        rw [ran]
        refine ⟨⟨after, detected.length, true, detected.events, some (.reversePrefix detected.length)⟩,
          rfl, ?_⟩
        refine ⟨rfl, rfl, rfl, ?_, ?_, capacity, ?_, frame, ?_, ?_⟩
        · simp [detected] at downward ⊢
          simp [downward]
        · have complete := live_suffix_exact window before after entries _ detected.length bound fits live
            capacity frame exact
          change window.input.slice after.input = RustOwnedPartition.liveSlots
            (RustRunDetection.orientedPrefix less entries ++ entries.drop detected.length)
          unfold RustRunDetection.orientedPrefix
          change _ = RustOwnedPartition.liveSlots
            ((if detected.reversed then (entries.take detected.length).reverse else entries.take detected.length) ++
              entries.drop detected.length)
          rw [ite_eq_left downward]
          exact complete
        · rw [scratch]
        · simp [scratch, RustOwnedWindow.Window.Exterior]
        · rw [scratch]
          exact vacant
      · rw [ite_eq_right downward]
        refine ⟨⟨before, detected.length, true, detected.events, none⟩, rfl, ?_⟩
        refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, vacant⟩
        · simp [detected, downward]
        · change window.input.slice before.input = RustOwnedPartition.liveSlots
            (RustRunDetection.orientedPrefix less entries ++ entries.drop detected.length)
          unfold RustRunDetection.orientedPrefix
          change _ = RustOwnedPartition.liveSlots
            ((if detected.reversed then (entries.take detected.length).reverse else entries.take detected.length) ++
              entries.drop detected.length)
          rw [ite_eq_right downward, List.take_append_drop]
          exact RustOwnedMergeUp.live_of_project _ _ live
    · rw [ite_eq_right accepts,
        RustDriftCreateRun.create_scan_rejected less smallSort minimum threshold eager entries startEntries
          (Nat.lt_of_not_ge accepts)]
      exact fallback_exact window key smallElement minimum threshold eager before entries detected.events
        fits count live space vacant
  · have skips : entries.length < minimum := by omega
    rw [RustDriftCreateRun.create_scan_skipped less smallSort minimum threshold eager entries skips]
    have raw : createWindow window less smallElement minimum threshold eager before =
        fallback window less smallElement minimum threshold eager before [] := by
      simp [createWindow, within, scanStarted]
    rw [raw]
    exact fallback_exact window key smallElement minimum threshold eager before entries [] fits count live space vacant

theorem matched_positive_progress (window : Pair) (key : T → K) (smallElement : Bool)
    (minimum threshold : Nat) (eager : Bool) (before : Buffer T) (entries : List T)
    (result : Created T)
    (matched : Matches window before result
      (RustDriftCreateRun.create (RustInsertionSort.keyLess key)
        (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
        minimum threshold eager entries))
    (nonempty : 0 < entries.length) (thresholdPositive : 0 < threshold) :
    0 < result.length := by
  rw [matched.length]
  exact RustDriftCreateRun.create_length_pos _ _ _ _ _ _ nonempty thresholdPositive

theorem matched_sorted_prefix (window : Pair) (key : T → K) (smallElement : Bool)
    (minimum threshold : Nat) (eager : Bool) (before : Buffer T) (entries : List T)
    (result : Created T)
    (matched : Matches window before result
      (RustDriftCreateRun.create (RustInsertionSort.keyLess key)
        (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
        minimum threshold eager entries))
    (marked : result.sorted = true) :
    ∃ output, window.input.slice result.buffer.input = RustOwnedPartition.liveSlots output ∧
      (output.take result.length).Pairwise (fun a b => key a ≤ key b) := by
  refine ⟨_, matched.exact, ?_⟩
  rw [matched.length]
  exact RustDriftCreateRun.create_sorted _ _ _ _ _ _
    (fun xs _ => RustStableSmallSort.generalModel_perm _ _ xs)
    (fun xs _ => RustStableSmallSort.generalModel_sorted _ _ xs) (matched.flag.symm.trans marked)

namespace Controls

def observe (entries : List Nat) (minimum threshold : Nat) (eager : Bool) :
    Option (List (Option Nat) × Nat × Bool × Nat × Option RustDriftCreateRun.Action) :=
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨0, 48⟩⟩
  let buffer : Buffer Nat :=
    ⟨[.live 7] ++ entries.map Cell.live ++ [.live 99], List.replicate 48 (.vacant (some 44))⟩
  (createWindow window (fun a b => decide (a < b)) true minimum threshold eager buffer).map
    (fun result => (projectSlots result.buffer.input, result.length, result.sorted,
      result.events.length, result.action))

theorem increasing_prefix :
    observe [1, 2, 3, 0] 3 3 false =
      some ([some 7, some 1, some 2, some 3, some 0, some 99], 3, true, 3, none) := rfl

theorem descending_prefix :
    observe [4, 3, 2, 5] 3 3 false =
      some ([some 7, some 2, some 3, some 4, some 5, some 99], 3, true, 3, some (.reversePrefix 3)) := rfl

theorem equality_stops_reversal :
    observe [4, 3, 3, 6] 2 3 false =
      some ([some 7, some 3, some 4, some 3, some 6, some 99], 2, true, 2, some (.reversePrefix 2)) := rfl

theorem eager_checked_fallback :
    observe [2, 1, 4, 3, 0] 4 3 true =
      some ([some 7, some 1, some 2, some 4, some 3, some 0, some 99], 3, true, 2, some (.smallSort 3)) := rfl

theorem deferred_fallback :
    observe [2, 1, 4, 3, 0] 4 3 false =
      some ([some 7, some 2, some 1, some 4, some 3, some 0, some 99], 4, false, 2, none) := rfl

theorem vacant_boundary_rejects :
    detectWindow ⟨0, 2⟩
      [Cell.live (1 : Nat), Cell.vacant (some 2)] (fun a b => decide (a < b)) = none := rfl

end Controls

end RegexRel.RustOwnedCreateRun
