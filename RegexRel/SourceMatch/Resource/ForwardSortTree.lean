module

public import RegexRel.SourceMatch.Resource.ForwardSortOperands

/-! Replay both sides of each ordinary partition and the sole continuation
after an equal-prefix partition. A left call keeps one additional frame
live. The right suffix and the equal-prefix suffix reuse the current frame. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortTree

open ForwardSortOperands (Direction Split split history)
open ForwardSortBranch (Step Tip Branch)
open ForwardSortDepth (QuickCut)

inductive Tree where
  | network
  | heap
  | ordinary (mid : Nat) (left right : Tree)
  | equalPrefix (mid : Nat) (tail : Tree)
  deriving Repr, DecidableEq

def leftWords (s : Split) : List Nat :=
  s.cut.slots.take s.cut.index

def suffixWords (s : Split) : List Nat :=
  s.cut.slots.drop (s.cut.index + 1)

/-- The network guard precedes the zero-counter guard, as in the checked
loop. Each partition spends one unit on both its call and continuation. -/
def build (items : List Nat) (ancestor : Option Nat) : Nat → Option Tree
  | 0 => some (if items.length ≤ 32 then .network else .heap)
  | fuel + 1 => do
    if items.length ≤ 32 then return .network
    let s ← split items ancestor
    if s.equal then
      return .equalPrefix s.cut.index (← build (suffixWords s) none fuel)
    else
      let left ← build (leftWords s) ancestor fuel
      let right ← build (suffixWords s) (some s.cut.pivot) fuel
      return .ordinary s.cut.index left right

/-- The children must use the exact result and ancestor selected by the
operand model. In particular no branch direction is supplied as evidence
for construction of a complete tree. -/
inductive Valid : List Nat → Option Nat → Nat → Tree → Prop where
  | network {items ancestor fuel} (short : items.length ≤ 32) :
      Valid items ancestor fuel .network
  | heap {items ancestor} (wide : 32 < items.length) : Valid items ancestor 0 .heap
  | ordinary {items ancestor fuel s left right} (wide : 32 < items.length)
      (read : split items ancestor = some s) (mode : s.equal = false)
      (called : Valid (leftWords s) ancestor fuel left)
      (looped : Valid (suffixWords s) (some s.cut.pivot) fuel right) :
      Valid items ancestor (fuel + 1) (.ordinary s.cut.index left right)
  | equalPrefix {items ancestor fuel s tail} (wide : 32 < items.length)
      (read : split items ancestor = some s) (mode : s.equal = true)
      (looped : Valid (suffixWords s) none fuel tail) :
      Valid items ancestor (fuel + 1) (.equalPrefix s.cut.index tail)

theorem Valid.built {items ancestor fuel t} (valid : Valid items ancestor fuel t) :
    build items ancestor fuel = some t := by
  induction valid with
  | @network _ _ fuel short => cases fuel <;> simp [build, short]
  | heap wide => simp [build, Nat.not_le.mpr wide]
  | ordinary wide read mode called looped left right =>
    simp [build, Nat.not_le.mpr wide, read, mode, left, right]
  | equalPrefix wide read mode looped tail =>
    simp [build, Nat.not_le.mpr wide, read, mode, tail]

theorem total (items : List Nat) (ancestor : Option Nat) (fuel : Nat) :
    ∃ t, build items ancestor fuel = some t ∧ Valid items ancestor fuel t := by
  suffices ∃ t, Valid items ancestor fuel t by
    obtain ⟨t, ok⟩ := this
    exact ⟨t, ok.built, ok⟩
  induction fuel generalizing items ancestor with
  | zero =>
    by_cases short : items.length ≤ 32
    · exact ⟨_, .network short⟩
    · exact ⟨_, .heap (by omega)⟩
  | succ fuel ih =>
    by_cases short : items.length ≤ 32
    · exact ⟨_, .network short⟩
    · have wide : 32 < items.length := by omega
      obtain ⟨s, read⟩ := ForwardSortOperands.split_total (items := items) (by omega) ancestor
      cases mode : s.equal
      · obtain ⟨_, called⟩ := ih (leftWords s) ancestor
        obtain ⟨_, looped⟩ := ih (suffixWords s) (some s.cut.pivot)
        exact ⟨_, .ordinary wide read mode called looped⟩
      · obtain ⟨_, looped⟩ := ih (suffixWords s) none
        exact ⟨_, .equalPrefix wide read mode looped⟩

theorem certified {items ancestor fuel t} (built : build items ancestor fuel = some t) :
    Valid items ancestor fuel t := by
  obtain ⟨expected, actual, valid⟩ := total items ancestor fuel
  cases Option.some.inj (actual.symm.trans built)
  exact valid

def Tree.steps (t : Tree) : List Direction → Option (List Step)
  | [] => some []
  | dir :: dirs =>
    match t, dir with
    | .ordinary mid left _, .left => (left.steps dirs).map (.left mid :: ·)
    | .ordinary mid _ right, .right => (right.steps dirs).map (.right mid :: ·)
    | .equalPrefix mid tail, .equalPrefix => (tail.steps dirs).map (.equalPrefix mid :: ·)
    | _, _ => none

private theorem map_cons (step : Step) (rest : Option (List Step)) :
    rest.bind (fun steps => some (step :: steps)) =
      rest.map (step :: ·) := by
  cases rest <;> rfl

theorem Valid.histories {items ancestor fuel t} (valid : Valid items ancestor fuel t)
    (dirs : List Direction) : history items ancestor fuel dirs = t.steps dirs := by
  induction valid generalizing dirs with
  | network short =>
    cases dirs with
    | nil => rfl
    | cons dir dirs => simp [history, Tree.steps, guard, show ¬ 32 < _ from Nat.not_lt.mpr short]
  | heap wide =>
    cases dirs with
    | nil => rfl
    | cons dir dirs => simp [history, Tree.steps, guard]
  | ordinary wide read mode called looped left right =>
    cases dirs with
    | nil => rfl
    | cons dir dirs =>
      cases dir <;>
        simp [history, Tree.steps, guard, wide, read, Split.move, mode, leftWords, suffixWords,
          map_cons, ← left dirs, ← right dirs]
  | equalPrefix wide read mode looped tail =>
    cases dirs with
    | nil => rfl
    | cons dir dirs =>
      cases dir <;>
        simp [history, Tree.steps, guard, wide, read, Split.move, mode, suffixWords,
          map_cons, ← tail dirs]

/-- The number of simultaneously live quicksort activations at the
deepest node. Calls add a frame and loop continuations reuse it. -/
def Tree.peak : Tree → Nat
  | .network | .heap => 1
  | .ordinary _ left right => max (1 + left.peak) right.peak
  | .equalPrefix _ tail => tail.peak

def Tree.deepest : Tree → List Direction
  | .network | .heap => []
  | .ordinary _ left right =>
    if right.peak ≤ 1 + left.peak then .left :: left.deepest else .right :: right.deepest
  | .equalPrefix _ tail => .equalPrefix :: tail.deepest

theorem Tree.positive (t : Tree) : 0 < t.peak := by
  induction t with
  | network | heap => decide
  | ordinary mid left right lp rp =>
    change 0 < max (1 + left.peak) right.peak
    have enough := le_max_left (1 + left.peak) right.peak
    omega
  | equalPrefix mid tail tp => exact tp

theorem left_length {items ancestor s} (read : split items ancestor = some s) :
    (leftWords s).length = s.cut.index := by
  obtain ⟨len, inside⟩ := ForwardSortOperands.split_shape read
  simp [leftWords, len, Nat.min_eq_left inside.le]

theorem suffix_length {items ancestor s} (read : split items ancestor = some s) :
    (suffixWords s).length = items.length - (s.cut.index + 1) := by
  simp [suffixWords, (ForwardSortOperands.split_shape read).1]

theorem Valid.peak_cut {items ancestor fuel t} (valid : Valid items ancestor fuel t) :
    QuickCut items.length fuel t.peak := by
  induction valid with
  | network | heap => exact .here _ _
  | @ordinary _ _ _ _ lt rt wide read mode called looped left right =>
    have inside := (ForwardSortOperands.split_shape read).2
    unfold Tree.peak
    by_cases h : rt.peak ≤ 1 + lt.peak
    · rw [Nat.max_eq_left h]
      exact .call wide (by rwa [left_length read]) (by omega) left
    · rw [Nat.max_eq_right (by omega)]
      exact .next wide (by rw [suffix_length read]; omega) (by omega) right
  | equalPrefix wide read mode looped tail =>
    exact .next wide (by rw [suffix_length read]; have := (ForwardSortOperands.split_shape read).2; omega)
      (by omega) tail

theorem Valid.peak_within {items ancestor fuel t} (valid : Valid items ancestor fuel t) :
    t.peak ≤ 1 + min fuel (items.length - 32) := valid.peak_cut.within

/-- Each direction path may stop at any iteration, including before its
terminal operation. The result records the live quicksort activations. -/
def Tree.activeAt (tree : Tree) : List Direction → Option Nat
  | [] => some 1
  | dir :: dirs =>
    match tree, dir with
    | .ordinary _ left _, .left => (left.activeAt dirs).map (1 + ·)
    | .ordinary _ _ right, .right => right.activeAt dirs
    | .equalPrefix _ tail, .equalPrefix => tail.activeAt dirs
    | _, _ => none

theorem Tree.active_bound (tree : Tree) {dirs copies}
    (seen : tree.activeAt dirs = some copies) : copies ≤ tree.peak := by
  induction tree generalizing dirs copies with
  | network | heap =>
    cases dirs <;> simp [Tree.activeAt, Tree.peak] at seen ⊢
    omega
  | ordinary mid left right il ir =>
    cases dirs with
    | nil =>
      have eq : copies = 1 := (Option.some.inj seen).symm
      rw [eq]
      exact (Tree.ordinary mid left right).positive
    | cons dir dirs =>
      cases dir with
      | left =>
        obtain ⟨c, e, ec⟩ := Option.map_eq_some_iff.mp seen
        subst copies
        exact (Nat.add_le_add_left (il e) 1).trans (le_max_left ..)
      | right => exact (ir seen).trans (le_max_right ..)
      | equalPrefix => contradiction
  | equalPrefix mid tail it =>
    cases dirs with
    | nil =>
      have eq : copies = 1 := (Option.some.inj seen).symm
      rw [eq]
      exact tail.positive
    | cons dir dirs =>
      cases dir with
      | left | right => contradiction
      | equalPrefix => exact it seen

theorem Tree.active_deepest (tree : Tree) : tree.activeAt tree.deepest = some tree.peak := by
  induction tree with
  | network | heap => rfl
  | ordinary mid left right il ir =>
    by_cases h : right.peak ≤ 1 + left.peak
    · simp [Tree.deepest, Tree.activeAt, Tree.peak, h, il]
    · simp [Tree.deepest, Tree.activeAt, Tree.peak, h, ir, Nat.max_eq_right (by omega : 1 + left.peak ≤ right.peak)]
  | equalPrefix mid tail it => exact it

theorem Tree.steps_some {tree : Tree} {dirs copies} (seen : tree.activeAt dirs = some copies) :
    ∃ steps, tree.steps dirs = some steps := by
  induction tree generalizing dirs copies with
  | network | heap =>
    cases dirs with
    | nil => exact ⟨[], rfl⟩
    | cons => contradiction
  | ordinary mid left right il ir =>
    cases dirs with
    | nil => exact ⟨[], rfl⟩
    | cons dir dirs =>
      cases dir with
      | left =>
        obtain ⟨c, e, _⟩ := Option.map_eq_some_iff.mp seen
        obtain ⟨steps, eq⟩ := il e
        exact ⟨.left mid :: steps, by simp [Tree.steps, eq]⟩
      | right =>
        obtain ⟨steps, eq⟩ := ir seen
        exact ⟨.right mid :: steps, by simp [Tree.steps, eq]⟩
      | equalPrefix => contradiction
  | equalPrefix mid tail it =>
    cases dirs with
    | nil => exact ⟨[], rfl⟩
    | cons dir dirs =>
      cases dir with
      | left | right => contradiction
      | equalPrefix =>
        obtain ⟨steps, eq⟩ := it seen
        exact ⟨.equalPrefix mid :: steps, by simp [Tree.steps, eq]⟩

private theorem run_left {tip : Tip} {n fuel mid : Nat} {steps : List Step}
    (wide : 32 < n) (inside : mid < n) :
    ((ForwardSortBranch.run tip n (fuel + 1) (.left mid :: steps)).map Branch.copies) =
      (ForwardSortBranch.run tip mid fuel steps).map (fun child => 1 + child.copies) := by
  simp only [ForwardSortBranch.run, wide, true_and, Nat.succ_pos, dite_true, inside]
  cases read : ForwardSortBranch.run tip mid (fuel + 1 - 1) steps with
  | none =>
    have stopped : ForwardSortBranch.run tip mid fuel steps = none := read
    simp [stopped]
  | some child =>
    have reached : ForwardSortBranch.run tip mid fuel steps = some child := read
    simp [reached]

private theorem run_right {tip : Tip} {n fuel mid : Nat} {steps : List Step}
    (wide : 32 < n) (inside : mid < n) :
    ((ForwardSortBranch.run tip n (fuel + 1) (.right mid :: steps)).map Branch.copies) =
      (ForwardSortBranch.run tip (n - (mid + 1)) fuel steps).map Branch.copies := by
  simp only [ForwardSortBranch.run, wide, true_and, Nat.succ_pos, dite_true, inside]
  cases read : ForwardSortBranch.run tip (n - (mid + 1)) (fuel + 1 - 1) steps with
  | none =>
    have stopped : ForwardSortBranch.run tip (n - (mid + 1)) fuel steps = none := read
    simp [stopped]
  | some child =>
    have reached : ForwardSortBranch.run tip (n - (mid + 1)) fuel steps = some child := read
    simp [reached]

private theorem run_equal {tip : Tip} {n fuel mid : Nat} {steps : List Step}
    (wide : 32 < n) (inside : mid < n) :
    ((ForwardSortBranch.run tip n (fuel + 1) (.equalPrefix mid :: steps)).map Branch.copies) =
      (ForwardSortBranch.run tip (n - (mid + 1)) fuel steps).map Branch.copies := by
  simp only [ForwardSortBranch.run, wide, true_and, Nat.succ_pos, dite_true, inside]
  cases read : ForwardSortBranch.run tip (n - (mid + 1)) (fuel + 1 - 1) steps with
  | none =>
    have stopped : ForwardSortBranch.run tip (n - (mid + 1)) fuel steps = none := read
    simp [stopped]
  | some child =>
    have reached : ForwardSortBranch.run tip (n - (mid + 1)) fuel steps = some child := read
    simp [reached]

/-- The tree's frame counts agree with the prior branch reader when the
tip is `.current`. This reader accepts every visited quicksort iteration. -/
theorem Valid.active_matches {items ancestor fuel tree} (valid : Valid items ancestor fuel tree)
    {dirs steps} (path : tree.steps dirs = some steps) :
    (ForwardSortBranch.run .current items.length fuel steps).map Branch.copies = tree.activeAt dirs := by
  induction valid generalizing dirs steps with
  | network short | heap short =>
    cases dirs with
    | nil => cases Option.some.inj path; rfl
    | cons => contradiction
  | ordinary wide read mode called looped il ir =>
    have inside := (ForwardSortOperands.split_shape read).2
    cases dirs with
    | nil => cases Option.some.inj path; rfl
    | cons dir dirs =>
      cases dir with
      | left =>
        obtain ⟨chosen, child, eq⟩ := Option.map_eq_some_iff.mp path
        subst steps
        rw [run_left wide inside, ← left_length read]
        simp only [Tree.activeAt, ← il child, Option.map_map, Function.comp_def]
      | right =>
        obtain ⟨chosen, child, eq⟩ := Option.map_eq_some_iff.mp path
        subst steps
        rw [run_right wide inside, ← suffix_length read]
        exact ir child
      | equalPrefix => contradiction
  | equalPrefix wide read mode looped it =>
    have inside := (ForwardSortOperands.split_shape read).2
    cases dirs with
    | nil => cases Option.some.inj path; rfl
    | cons dir dirs =>
      cases dir with
      | left | right => contradiction
      | equalPrefix =>
        obtain ⟨chosen, child, eq⟩ := Option.map_eq_some_iff.mp path
        subst steps
        rw [run_equal wide inside, ← suffix_length read]
        exact it child

theorem Valid.deepest_observed {items ancestor fuel tree} (valid : Valid items ancestor fuel tree) :
    ∃ steps observed, history items ancestor fuel tree.deepest = some steps ∧
      ForwardSortBranch.run .current items.length fuel steps = some observed ∧
      observed.copies = tree.peak := by
  obtain ⟨steps, path⟩ := Tree.steps_some tree.active_deepest
  have reached := (valid.active_matches path).trans tree.active_deepest
  obtain ⟨observed, ran, count⟩ := Option.map_eq_some_iff.mp reached
  exact ⟨steps, observed, (valid.histories _).trans path, ran, count⟩

private theorem current_copies {tip : Tip} {n fuel : Nat} {steps : List Step} {copies : Nat}
    (measured : (ForwardSortBranch.run tip n fuel steps).map Branch.copies = some copies) :
    (ForwardSortBranch.run .current n fuel steps).map Branch.copies = some copies := by
  induction steps generalizing n fuel copies with
  | nil =>
    unfold ForwardSortBranch.run at measured
    split at measured
    · simpa [ForwardSortBranch.run, Tip.enabled] using measured
    · contradiction
  | cons step steps ih =>
    cases fuel with
    | zero => simp [ForwardSortBranch.run] at measured
    | succ fuel =>
      by_cases wide : 32 < n
      · cases step with
        | left mid =>
          by_cases inside : mid < n
          · rw [run_left wide inside] at measured ⊢
            obtain ⟨child, ran, counted⟩ := Option.map_eq_some_iff.mp measured
            have exactCopies :
                (ForwardSortBranch.run tip mid fuel steps).map Branch.copies = some child.copies := by
              rw [ran]
              rfl
            have same := congrArg (Option.map (1 + ·)) (ih exactCopies)
            simpa only [Option.map_map, Function.comp_def, Option.map_some, counted] using same
          · simp [ForwardSortBranch.run, wide, inside] at measured
        | right mid =>
          by_cases inside : mid < n
          · rw [run_right wide inside] at measured ⊢
            exact ih measured
          · simp [ForwardSortBranch.run, wide, inside] at measured
        | equalPrefix mid =>
          by_cases inside : mid < n
          · rw [run_equal wide inside] at measured ⊢
            exact ih measured
          · simp [ForwardSortBranch.run, wide, inside] at measured
      · simp [ForwardSortBranch.run, wide] at measured

theorem Valid.read_bound {items ancestor fuel tree} (valid : Valid items ancestor fuel tree)
    {tip dirs steps observed} (path : history items ancestor fuel dirs = some steps)
    (ran : ForwardSortBranch.run tip items.length fuel steps = some observed) :
    observed.copies ≤ tree.peak := by
  have exactCopies : (ForwardSortBranch.run tip items.length fuel steps).map Branch.copies =
      some observed.copies := by rw [ran]; rfl
  have seen := (valid.active_matches ((valid.histories dirs).symm.trans path)).symm
  exact tree.active_bound (seen.trans (current_copies exactCopies))

/-- Arithmetic at each partition boundary in the captured 64-bit slice
and 32-bit counter instructions. -/
def SplitRoom (words fuel mid : Nat) : Prop :=
  4 * (mid + 1) < 2^63 ∧
    (BitVec.ofNat 64 words - BitVec.ofNat 64 (mid + 1)).toNat = words - (mid + 1) ∧
    (BitVec.ofNat 32 fuel - 1).toNat = fuel - 1

def Tree.Widths (tree : Tree) (words fuel : Nat) : Prop :=
  words < 2^61 ∧ fuel ≤ 120 ∧
    match tree with
    | .network | .heap => True
    | .ordinary mid left right =>
      SplitRoom words fuel mid ∧ left.Widths mid (fuel - 1) ∧
        right.Widths (words - (mid + 1)) (fuel - 1)
    | .equalPrefix mid tail =>
      SplitRoom words fuel mid ∧ tail.Widths (words - (mid + 1)) (fuel - 1)

theorem Valid.native {items ancestor fuel tree} (valid : Valid items ancestor fuel tree)
    (width : items.length < 2^61) (counter : fuel ≤ 120) :
    tree.Widths items.length fuel := by
  induction valid with
  | network | heap => exact ⟨width, counter, trivial⟩
  | ordinary wide read mode called looped left right =>
    have idx := ForwardSortOperands.index_width read width
    have inside := (ForwardSortOperands.split_shape read).2
    have sub := ForwardSortBranch.remaining_llvm (Nat.succ_pos _) counter
    simp only [Tree.Widths, Nat.add_sub_cancel] at ⊢
    refine ⟨width, counter, ⟨idx.1, idx.2, sub⟩, ?_, ?_⟩
    · rw [← left_length read]
      exact left (by rw [left_length read]; omega) (by omega)
    · rw [← suffix_length read]
      exact right (by rw [suffix_length read]; omega) (by omega)
  | equalPrefix wide read mode looped tail =>
    have idx := ForwardSortOperands.index_width read width
    have sub := ForwardSortBranch.remaining_llvm (Nat.succ_pos _) counter
    simp only [Tree.Widths, Nat.add_sub_cancel] at ⊢
    refine ⟨width, counter, ⟨idx.1, idx.2, sub⟩, ?_⟩
    rw [← suffix_length read]
    exact tail (by rw [suffix_length read]; omega) (by omega)

end RegexRel.SourceMatch.Resource.ForwardSortTree
