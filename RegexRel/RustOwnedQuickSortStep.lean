module

public import RegexRel.RustOwnedPivotSelection
public import RegexRel.RustQuickSortChildProgress

@[expose] public section

namespace RegexRel.RustOwnedQuickSortStep

open RustOwnedStorage
open RustOwnedWindow (Pair)
open RustOwnedPartition (liveSlots releasedSlots resultView)
open RustOwnedPartitionWindow (runWindow runWindow_contract projectState Framed)
open RustStablePartition (partition)
open RustQuickSortControl

universe u v
variable {T : Type u}

def rightWindow (window : Pair) (mid : Nat) : Pair :=
  ⟨⟨window.input.base + mid, window.input.width - mid⟩,
   ⟨window.scratch.base + mid, window.scratch.width - mid⟩⟩

def leftWindow (window : Pair) (mid : Nat) : Pair :=
  ⟨⟨window.input.base, mid⟩, ⟨window.scratch.base, mid⟩⟩

def childWindows (window : Pair) : Branch → List Pair
  | .equal mid => [rightWindow window mid]
  | .split mid => [rightWindow window mid, leftWindow window mid]

structure Result (T : Type u) where
  buffer : Buffer T
  branch : Branch
  children : List Pair
  /-- Each pass keeps its mode and comparison operands in execution order. -/
  passes : List (Bool × List T)

def finish (window : Pair) (state : RustOwnedPartition.State T)
    (branch : Branch) (passes : List (Bool × List T)) : Result T :=
  ⟨state.buffer, branch, childWindows window branch, passes⟩

/-- The pivot is a persistent pure value for comparison. The equal retry
reads the same relative pivot in the result of the ordinary pass. -/
def runBranch (window : Pair) (less : T → T → Bool) (ancestor : Option T)
    (position : Nat) (buffer : Buffer T) : Option (Result T) :=
  match RustOwnedPivotSelection.readLive window.input buffer.input position with
  | none => none
  | some pivot =>
    if ancestorRequestsEqual less ancestor pivot then
      match runWindow window (equalLess less) position true buffer with
      | none => none
      | some equal => some (finish window equal (.equal equal.numLeft) [(true, equal.compared)])
    else
      match runWindow window less position false buffer with
      | none => none
      | some ordinary =>
        if ordinary.numLeft = 0 then
          match runWindow window (equalLess less) position true ordinary.buffer with
          | none => none
          | some equal => some (finish window equal (.equal equal.numLeft)
            [(false, ordinary.compared), (true, equal.compared)])
        else
          some (finish window ordinary (.split ordinary.numLeft) [(false, ordinary.compared)])

private theorem reject_filter_is_identity (choose : T → Bool) (entries : List T)
    (empty : entries.filter choose = []) : entries.filter (fun value => !choose value) = entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    cases read : choose head
    · simp only [List.filter_cons, read, Bool.false_eq_true, ↓reduceIte] at empty
      simp only [List.filter_cons, read, Bool.not_false, ↓reduceIte, ih empty]
    · simp [read] at empty

theorem ordinary_zero_left_output (less : T → T → Bool) (pivot : T) (front back : List T)
    (zero : (partition less pivot false front back).numLeft = 0) :
    (partition less pivot false front back).output = represented front pivot back := by
  have counts := zero
  rw [RustStablePartition.partition_numLeft] at counts
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at counts
  have frontEmpty : front.filter (fun value => less value pivot) = [] :=
    List.length_eq_zero_iff.mp (by omega)
  have backEmpty : back.filter (fun value => less value pivot) = [] :=
    List.length_eq_zero_iff.mp (by omega)
  rw [RustStablePartition.partition_output, RustStablePartition.partition_left,
    RustStablePartition.partition_right, frontEmpty, backEmpty,
    reject_filter_is_identity _ _ frontEmpty, reject_filter_is_identity _ _ backEmpty]
  simp [represented, List.append_assoc]

def mode (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T) :
    Bool :=
  match chooseBranch less ancestor pivot front back with
  | .equal _ => true
  | .split _ => false

def passModes (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T) :
    List Bool :=
  if ancestorRequestsEqual less ancestor pivot then [true]
  else if (partition less pivot false front back).numLeft = 0 then [false, true]
  else [false]

def semanticPartition (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) : RustStablePartition.Result T :=
  if mode less ancestor pivot front back then partition (equalLess less) pivot true front back
  else partition less pivot false front back

private theorem originalPivot (front back : List T) (pivot : T)
    (before after : List (Cell T)) :
    RustOwnedPivotSelection.readLive ⟨before.length, (represented front pivot back).length⟩
      (before ++ liveSlots (represented front pivot back) ++ after) front.length = some pivot := by
  have position : front.length < (represented front pivot back).length := by
    rw [represented_length]
    omega
  unfold RustOwnedPivotSelection.readLive RustOwnedWindow.Window.read
  dsimp only
  rw [ite_eq_left position, List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using position)]
  change (match ((represented front pivot back).map Cell.live)[front.length]? with
    | some (.live found) => some found
    | _ => none) = _
  rw [List.getElem?_map, represented_pivot]
  rfl

private theorem counts_and_comparisons (window : Pair) (state : RustOwnedPartition.State T)
    (semantic : RustStablePartition.Result T) (view : projectState window state = resultView semantic []) :
    state.numLeft = semantic.numLeft ∧ state.compared = semantic.compared :=
  ⟨congrArg RustOwnedPartition.State.numLeft view, congrArg RustOwnedPartition.State.compared view⟩

/-- Compile the stage-100 window algorithm with the actual branch of the
stage-45 value semantics and keep every physical pass in the observation log. -/
theorem run_branch_contract (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) (holes : List (Option T))
    (before after scratchBefore scratchAfter : List (Cell T))
    (width : holes.length = (represented front pivot back).length) :
    let entries := represented front pivot back
    let window : Pair := ⟨⟨before.length, entries.length⟩, ⟨scratchBefore.length, entries.length⟩⟩
    let input : Buffer T := ⟨before ++ liveSlots entries ++ after,
      scratchBefore ++ holes.map Cell.vacant ++ scratchAfter⟩
    let semantic := semanticPartition less ancestor pivot front back
    ∃ result, runBranch window less ancestor front.length input = some result ∧
      result.branch = chooseBranch less ancestor pivot front back ∧
      result.children = childWindows window result.branch ∧
      result.branch.Progress (front.length + 1 + back.length) ∧
      result.passes = (passModes less ancestor pivot front back).map (fun mode => (mode, front ++ back)) ∧
      Framed window input result.buffer ∧
      result.buffer.input = before ++ liveSlots semantic.output ++ after ∧
      result.buffer.scratch =
        scratchBefore ++ releasedSlots (semantic.left ++ semantic.rightScratchRev) ++ scratchAfter := by
  dsimp only
  let entries := represented front pivot back
  let window : Pair := ⟨⟨before.length, entries.length⟩, ⟨scratchBefore.length, entries.length⟩⟩
  let input : Buffer T := ⟨before ++ liveSlots entries ++ after,
    scratchBefore ++ holes.map Cell.vacant ++ scratchAfter⟩
  have pivotRead : RustOwnedPivotSelection.readLive window.input input.input front.length = some pivot :=
    originalPivot front back pivot before after
  cases request : ancestorRequestsEqual less ancestor pivot with
  | true =>
    obtain ⟨equal, executed, view, frame, inputExact, scratchExact⟩ :=
      runWindow_contract (equalLess less) pivot true front back holes before after
        scratchBefore scratchAfter width
    change runWindow window (equalLess less) front.length true input = some equal at executed
    obtain ⟨count, compared⟩ := counts_and_comparisons _ _ _ view
    let chosen := Branch.equal equal.numLeft
    have branch : chosen = chooseBranch less ancestor pivot front back := by
      rw [chooseBranch_ancestor _ _ _ _ _ request]
      exact congrArg Branch.equal count
    refine ⟨finish window equal chosen [(true, equal.compared)], ?_, branch, rfl, ?_, ?_, frame, ?_, ?_⟩
    · change runBranch window less ancestor front.length input = _
      simp only [runBranch, pivotRead, request, ite_true, executed, chosen]
    · rw [show (finish window equal chosen _).branch = chosen by rfl, branch]
      exact chooseBranch_progress _ _ _ _ _
    · simp [finish, compared, passModes, request]
    · simpa [finish, semanticPartition, mode, chooseBranch_ancestor _ _ _ _ _ request] using inputExact
    · simpa [finish, semanticPartition, mode, chooseBranch_ancestor _ _ _ _ _ request] using scratchExact
  | false =>
    obtain ⟨ordinary, executed, view, frame, inputExact, scratchExact⟩ :=
      runWindow_contract less pivot false front back holes before after scratchBefore scratchAfter width
    change runWindow window less front.length false input = some ordinary at executed
    obtain ⟨count, compared⟩ := counts_and_comparisons _ _ _ view
    by_cases zero : ordinary.numLeft = 0
    · have semanticZero := count.symm.trans zero
      have same := ordinary_zero_left_output less pivot front back semanticZero
      let old := partition less pivot false front back
      let stale := (old.left ++ old.rightScratchRev).map some
      have length : stale.length = entries.length := by
        simp only [stale, old, List.length_map]
        change ((partition less pivot false front back).left ++
          (partition less pivot false front back).rightScratchRev).length =
            (represented front pivot back).length
        rw [RustStablePartition.partition_right_scratch, List.length_append, List.length_reverse]
        have leftLength := RustQuickSortChildProgress.partition_left_length less pivot false front back
        have rightLength := RustQuickSortChildProgress.partition_right_length less pivot false front back
        rw [leftLength, rightLength, represented_length, semanticZero, Nat.zero_add, Nat.sub_zero]
      have current : ordinary.buffer = ⟨before ++ liveSlots entries ++ after,
          scratchBefore ++ stale.map Cell.vacant ++ scratchAfter⟩ := by
        rw [Buffer.mk.injEq]
        exact ⟨inputExact.trans (congrArg (fun values => before ++ liveSlots values ++ after) same),
          by simpa only [stale, releasedSlots, List.map_map, Function.comp_def] using scratchExact⟩
      obtain ⟨equal, retried, equalView, secondFrame, inputFinal, scratchFinal⟩ :=
        runWindow_contract (equalLess less) pivot true front back stale before after
          scratchBefore scratchAfter length
      have retry : runWindow window (equalLess less) front.length true ordinary.buffer = some equal := by
        rw [current]
        exact retried
      have second : Framed window ordinary.buffer equal.buffer := current.symm ▸ secondFrame
      obtain ⟨equalCount, equalCompared⟩ := counts_and_comparisons _ _ _ equalView
      let chosen := Branch.equal equal.numLeft
      have branch : chosen = chooseBranch less ancestor pivot front back := by
        rw [chooseBranch_ordinary_zero _ _ _ _ _ request semanticZero]
        exact congrArg Branch.equal equalCount
      refine ⟨finish window equal chosen [(false, ordinary.compared), (true, equal.compared)],
        ?_, branch, rfl, ?_, ?_, frame.trans second, ?_, ?_⟩
      · change runBranch window less ancestor front.length input = _
        simp only [runBranch, pivotRead, request, Bool.false_eq_true, ite_false,
          executed, zero, ite_true, retry, chosen]
      · rw [show (finish window equal chosen _).branch = chosen by rfl, branch]
        exact chooseBranch_progress _ _ _ _ _
      · simp [finish, compared, equalCompared, passModes, request, semanticZero]
      · simpa [finish, semanticPartition, mode, chooseBranch_ordinary_zero _ _ _ _ _ request semanticZero]
          using inputFinal
      · simpa [finish, semanticPartition, mode, chooseBranch_ordinary_zero _ _ _ _ _ request semanticZero]
          using scratchFinal
    · have semanticNonzero : (partition less pivot false front back).numLeft ≠ 0 :=
        fun equal => zero (count.trans equal)
      let chosen := Branch.split ordinary.numLeft
      have branch : chosen = chooseBranch less ancestor pivot front back := by
        rw [chooseBranch_ordinary_split _ _ _ _ _ request semanticNonzero]
        exact congrArg Branch.split count
      refine ⟨finish window ordinary chosen [(false, ordinary.compared)], ?_, branch, rfl,
        ?_, ?_, frame, ?_, ?_⟩
      · change runBranch window less ancestor front.length input = _
        simp only [runBranch, pivotRead, request, Bool.false_eq_true, ite_false,
          executed, ite_eq_right zero, chosen]
      · rw [show (finish window ordinary chosen _).branch = chosen by rfl, branch]
        exact chooseBranch_progress _ _ _ _ _
      · simp [finish, compared, passModes, request, semanticNonzero]
      · simpa [finish, semanticPartition, mode, chooseBranch_ordinary_split _ _ _ _ _ request semanticNonzero]
          using inputExact
      · simpa [finish, semanticPartition, mode, chooseBranch_ordinary_split _ _ _ _ _ request semanticNonzero]
          using scratchExact

theorem childWindows_fit (window : Pair) (buffer : Buffer T) (branch : Branch)
    (fits : window.Fits buffer) (sameWidth : window.scratch.width = window.input.width)
    (bounded : match branch with
      | .equal mid => mid ≤ window.input.width
      | .split mid => mid ≤ window.input.width)
    (progress : branch.Progress window.input.width) :
    ∀ child ∈ childWindows window branch, child.Fits buffer ∧
      child.input.width = child.scratch.width ∧ child.input.width < window.input.width := by
  have inputFit : window.input.base + window.input.width ≤ buffer.input.length := fits.1
  have scratchFit : window.scratch.base + window.scratch.width ≤ buffer.scratch.length := fits.2
  cases branch with
  | equal mid =>
    intro child member
    have right : child = rightWindow window mid := List.mem_singleton.mp member
    subst child
    change window.input.width - mid < window.input.width at progress
    change mid ≤ window.input.width at bounded
    exact ⟨⟨by simp [rightWindow, RustOwnedWindow.Window.Fits]; omega,
        by simp [rightWindow, RustOwnedWindow.Window.Fits]; omega⟩,
      by simp [rightWindow, sameWidth], progress⟩
  | split mid =>
    change mid < window.input.width ∧ window.input.width - mid < window.input.width at progress
    intro child member
    rcases List.mem_cons.mp member with rfl | left
    · exact ⟨⟨by simp [rightWindow, RustOwnedWindow.Window.Fits]; omega,
          by simp [rightWindow, RustOwnedWindow.Window.Fits]; omega⟩,
        by simp [rightWindow, sameWidth], progress.2⟩
    · have only : child = leftWindow window mid := List.mem_singleton.mp left
      subst child
      exact ⟨⟨by simp [leftWindow, RustOwnedWindow.Window.Fits]; omega,
          by simp [leftWindow, RustOwnedWindow.Window.Fits]; omega⟩, rfl, progress.1⟩

theorem chooseBranch_mid_fits (less : T → T → Bool) (ancestor : Option T) (pivot : T)
    (front back : List T) :
    match chooseBranch less ancestor pivot front back with
    | .equal mid => mid ≤ front.length + 1 + back.length
    | .split mid => mid ≤ front.length + 1 + back.length := by
  cases test : ancestorRequestsEqual less ancestor pivot
  · by_cases zero : (partition less pivot false front back).numLeft = 0
    · rw [chooseBranch_ordinary_zero _ _ _ _ _ test zero]
      exact RustStablePartition.partition_numLeft_le _ _ _ _ _
    · rw [chooseBranch_ordinary_split _ _ _ _ _ test zero]
      exact RustStablePartition.partition_numLeft_le _ _ _ _ _
  · rw [chooseBranch_ancestor _ _ _ _ _ test]
    exact RustStablePartition.partition_numLeft_le _ _ _ _ _

theorem childWindows_fit_after_choice (window : Pair) (buffer : Buffer T) (result : Result T)
    (less : T → T → Bool) (ancestor : Option T) (pivot : T) (front back : List T)
    (fit : window.Fits buffer) (frame : Framed window buffer result.buffer)
    (inputWidth : window.input.width = front.length + 1 + back.length)
    (sameWidth : window.scratch.width = window.input.width)
    (branch : result.branch = chooseBranch less ancestor pivot front back)
    (children : result.children = childWindows window result.branch) :
    ∀ child ∈ result.children, child.Fits result.buffer ∧ child.input.width = child.scratch.width ∧
      child.input.width < window.input.width := by
  have bounded := chooseBranch_mid_fits less ancestor pivot front back
  have progress := chooseBranch_progress less ancestor pivot front back
  rw [children, branch]
  exact childWindows_fit window result.buffer _ (frame.fits fit) sameWidth
    (inputWidth.symm ▸ bounded) (inputWidth.symm ▸ progress)

theorem source_children_lower_bounds {K : Type v} [LinearOrder K] (key : T → K)
    (less : T → T → Bool) (comparator : less = RustInsertionSort.keyLess key)
    (ancestor : Option T) (pivot : T) (front back : List T)
    (lower : RustQuickSortAncestorInvariant.AncestorLowerBound key ancestor
      (represented front pivot back)) :
    let children := RustQuickSortChildInvariant.sourceChildren key ancestor (some pivot) pivot front back
    (chooseBranch less ancestor pivot front back).Progress (front.length + 1 + back.length) ∧
      ∀ child ∈ children, RustQuickSortAncestorInvariant.AncestorLowerBound key child.ancestor child.entries := by
  subst less
  exact ⟨chooseBranch_progress _ _ _ _ _,
    RustQuickSortChildInvariant.sourceChildren_lowerBounds key ancestor (some pivot)
      pivot front back (Or.inr rfl) lower⟩

namespace Controls

def observe (entries : List Nat) (pivot : Nat) (ancestor : Option Nat) :
    Option (Branch × List (Bool × List Nat) × List Nat) :=
  let window : Pair := ⟨⟨1, entries.length⟩, ⟨2, entries.length⟩⟩
  let buffer : Buffer Nat := ⟨.live 97 :: liveSlots entries ++ [.live 98],
    [.live 10, .vacant (some 11)] ++ List.replicate entries.length (.vacant (some 42))⟩
  (runBranch window (fun first second => decide (first < second)) ancestor pivot buffer).map fun result =>
    (result.branch, result.passes, result.children.map (fun child => child.input.width))

theorem split_no_ancestor :
    observe [3, 1, 2] 0 none = some (.split 2, [(false, [1, 2])], [1, 2]) := by decide +kernel

theorem equal_direct_ancestor :
    observe [2, 1, 2] 1 (some 1) = some (.equal 1, [(true, [2, 2])], [2]) := by decide +kernel

theorem zero_left_retries :
    observe [2, 1, 2] 1 none = some (.equal 1, [(false, [2, 2]), (true, [2, 2])], [2]) := by
  decide +kernel

theorem all_equal_terminal_suffix :
    observe [5, 5, 5] 1 none = some (.equal 3, [(false, [5, 5]), (true, [5, 5])], [0]) := by
  decide +kernel

end Controls

end RegexRel.RustOwnedQuickSortStep
