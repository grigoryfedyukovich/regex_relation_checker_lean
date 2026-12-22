module

public import RegexRel.SourceMatch.Resource.ForwardSortBranch

/-! Replay the ordinary and equal-prefix u32 partitions before following
a quicksort call or loop continuation. The cyclic partition matters because
a later pivot reads positions in the resulting slices. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortOperands

open ForwardSortBranch (Step Tip Measured indexLess)
open ForwardSortFrames (Image quickFuel)

structure Scan where
  slots : List Nat
  gap : Nat
  count : Nat

/-- The saved first word is offered last. At each offer the old gap takes
the value at the left cursor, the left cursor takes the offered value,
and the offered slot becomes the next gap. -/
def scan (less : Nat → Bool) : List Nat → Scan → Option Scan
  | [], state => some state
  | word :: rest, state => do
    let left ← state.slots[state.count]?
    let slots := (state.slots.set state.gap left).set state.count word
    let count := state.count + (if less word then 1 else 0)
    scan less rest ⟨slots, state.gap + 1, count⟩

theorem scan_shape {less : Nat → Bool} {words : List Nat} {before after : Scan}
    (ran : scan less words before = some after) :
    after.count = before.count + (words.filter less).length ∧
    after.gap = before.gap + words.length ∧
    after.slots.length = before.slots.length := by
  induction words generalizing before with
  | nil =>
    have eq : before = after := Option.some.inj ran
    subst after
    simp
  | cons word rest ih =>
    cases atLeft : before.slots[before.count]? with
    | none => simp [scan, atLeft] at ran
    | some left =>
      simp only [scan, atLeft] at ran
      obtain ⟨count, gap, width⟩ := ih ran
      simp only [List.length_set] at width
      refine ⟨?_, by simp at gap ⊢; omega, width⟩
      cases cmp : less word <;> simp [cmp] at count ⊢ <;> omega

theorem scan_total (less : Nat → Bool) (words : List Nat) (before : Scan)
    (gap : before.gap + words.length ≤ before.slots.length)
    (count : before.count ≤ before.gap) :
    ∃ after, scan less words before = some after := by
  induction words generalizing before with
  | nil => exact ⟨before, rfl⟩
  | cons word rest ih =>
    have fit : before.count < before.slots.length := by simp at gap; omega
    let left := before.slots[before.count]
    have atLeft : before.slots[before.count]? = some left := List.getElem?_eq_getElem fit
    let next : Scan := ⟨(before.slots.set before.gap left).set before.count word,
      before.gap + 1, before.count + (if less word then 1 else 0)⟩
    have room : next.gap + rest.length ≤ next.slots.length := by
      simp [next] at *
      omega
    have progress : next.count ≤ next.gap := by
      cases cmp : less word <;> simp [next, cmp] <;> omega
    obtain ⟨after, ran⟩ := ih next room progress
    exact ⟨after, by simpa [scan, atLeft, next] using ran⟩

/-- Neither write of the cyclic offer changes a later, unread slot. -/
theorem untouched {before : Scan} {left word index : Nat}
    (ordered : before.count ≤ before.gap) (future : before.gap < index) :
    ((before.slots.set before.gap left).set before.count word)[index]? = before.slots[index]? := by
  simp [show before.gap ≠ index by omega, show before.count ≠ index by omega]

/-- On an ordinary offer the source is separated from both destinations
by at least one complete native u32 slot. The final saved-word offer has
its own fixed object. -/
theorem offer_addresses {slots gap count : Nat}
    (width : slots < 2^61) (ordered : count ≤ gap) (offered : gap + 1 < slots) :
    4 * count + 4 ≤ 4 * (gap + 1) ∧ 4 * gap + 4 ≤ 4 * (gap + 1) ∧
      4 * (gap + 1) + 4 < 2^63 := by omega

def orderedRun (descending : Bool) : Nat → List Nat → Bool
  | _, [] => true
  | prev, item :: tail =>
    (if descending then decide (item < prev) else decide (prev ≤ item)) &&
      orderedRun descending item tail

/-- The ipnsort gate chooses strict descending mode from the first pair.
An already nondecreasing slice returns immediately, and a strictly
descending slice reverses before returning. -/
def existingRun : List Nat → Bool
  | first :: second :: tail => orderedRun (decide (second < first)) first (second :: tail)
  | _ => true

def swapHead (items : List Nat) (pos : Nat) : Option (List Nat) := do
  let first ← items[0]?
  let atPos ← items[pos]?
  return (items.set 0 atPos).set pos first

theorem swapHead_length {items out : List Nat} {pos : Nat}
    (ran : swapHead items pos = some out) : out.length = items.length := by
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj result
  simp

structure Partition where
  index : Nat
  pivot : Nat
  slots : List Nat
  deriving Repr

def cyclic (less : Nat → Bool) : List Nat → Option Scan
  | [] => some ⟨[], 0, 0⟩
  | first :: rest => scan less (rest ++ [first]) ⟨first :: rest, 0, 0⟩

theorem cyclic_total (less : Nat → Bool) (items : List Nat) :
    ∃ after, cyclic less items = some after := by
  cases items with
  | nil => exact ⟨⟨[], 0, 0⟩, rfl⟩
  | cons first rest =>
    exact scan_total less (rest ++ [first]) ⟨first :: rest, 0, 0⟩ (by simp) (Nat.le_refl _)

theorem cyclic_shape {less : Nat → Bool} {items : List Nat} {after : Scan}
    (ran : cyclic less items = some after) :
    after.slots.length = items.length ∧ after.count = (items.filter less).length := by
  cases items with
  | nil =>
    have eq : (⟨[], 0, 0⟩ : Scan) = after := Option.some.inj ran
    subst after
    simp
  | cons first rest =>
    obtain ⟨count, _, width⟩ := scan_shape ran
    refine ⟨width, ?_⟩
    cases cmp : less first <;> simp [cmp] at count ⊢ <;> omega

/-- The normal caller parks the selected pivot at slot zero, sorts the
remaining slots into two classes, and swaps the pivot into the count
returned by the cyclic loop. -/
def partition (items : List Nat) (pos : Nat) (equal : Bool) : Option Partition := do
  let parked ← swapHead items pos
  let pivot ← parked[0]?
  let part ← cyclic (fun n => if equal then decide (n ≤ pivot) else decide (n < pivot)) parked.tail
  let slots ← swapHead (pivot :: part.slots) part.count
  return ⟨part.count, pivot, slots⟩

theorem swapHead_total {items : List Nat} {pos : Nat} (valid : pos < items.length) :
    ∃ out, swapHead items pos = some out := by
  have headRoom : 0 < items.length := by omega
  refine ⟨(items.set 0 items[pos]).set pos items[0], ?_⟩
  simp [swapHead, List.getElem?_eq_getElem headRoom, List.getElem?_eq_getElem valid]

theorem partition_shape {items : List Nat} {pos : Nat} {equal : Bool} {cut : Partition}
    (ran : partition items pos equal = some cut) :
    cut.slots.length = items.length ∧ cut.index < items.length := by
  obtain ⟨parked, swapped, afterSwap⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨pivot, hp, next⟩ := Option.bind_eq_some_iff.mp afterSwap
  obtain ⟨part, partitioned, last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨slots, stored, result⟩ := Option.bind_eq_some_iff.mp last
  obtain rfl := Option.some.inj result
  obtain ⟨width, count⟩ := cyclic_shape partitioned
  have before := swapHead_length swapped
  have after := swapHead_length stored
  have nonempty : 0 < parked.length := (List.getElem?_eq_some_iff.mp hp).choose
  have hpart := List.length_filter_le
    (p := fun n => if equal then decide (n ≤ pivot) else decide (n < pivot)) parked.tail
  simp only [List.length_cons] at after
  simp only [List.length_tail] at width hpart
  constructor <;> dsimp <;> omega

theorem partition_total {items : List Nat} {pos : Nat} (valid : pos < items.length)
    (equal : Bool) : ∃ cut, partition items pos equal = some cut := by
  obtain ⟨parked, parkedEq⟩ := swapHead_total valid
  have width := swapHead_length parkedEq
  have headRoom : 0 < parked.length := by omega
  let pivot := parked[0]
  let less := fun n => if equal then decide (n ≤ pivot) else decide (n < pivot)
  obtain ⟨part, ran⟩ := cyclic_total less parked.tail
  have ⟨shape, count⟩ := cyclic_shape ran
  have fit : part.count < (pivot :: part.slots).length := by
    have ceiling := List.length_filter_le (l := parked.tail) (p := less)
    simp
    omega
  obtain ⟨slots, stored⟩ := swapHead_total fit
  refine ⟨⟨part.count, pivot, slots⟩, ?_⟩
  have ran' : cyclic (fun n => if equal then decide (n ≤ parked[0]) else decide (n < parked[0]))
      parked.tail = some part := ran
  simp [partition, parkedEq, List.getElem?_eq_getElem headRoom, ran', stored, pivot]

inductive Direction where
  | left | right | equalPrefix
  deriving Repr, DecidableEq

structure Split where
  cut : Partition
  equal : Bool

def split (items : List Nat) (ancestor : Option Nat) : Option Split := do
  let chosen ← RustPivotSelection.choosePivot (indexLess items) items.length
  let pivot ← items[chosen.index]?
  let equal := ancestor.any (fun a => decide (pivot ≤ a))
  let cut ← partition items chosen.index equal
  return ⟨cut, equal⟩

theorem split_shape {items : List Nat} {ancestor : Option Nat} {selected : Split}
    (ran : split items ancestor = some selected) :
    selected.cut.slots.length = items.length ∧ selected.cut.index < items.length := by
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, cut, result⟩ := Option.bind_eq_some_iff.mp next
  obtain rfl := Option.some.inj result
  exact partition_shape cut

theorem split_total {items : List Nat} (enough : 8 ≤ items.length) (ancestor : Option Nat) :
    ∃ cut, split items ancestor = some cut := by
  obtain ⟨chosen, selection, valid⟩ :=
    RustPivotSelection.choosePivot_valid (indexLess items) items.length enough
  obtain ⟨pivot, atPivot, _⟩ :=
    RustPivotSelection.choosePivot_represented (indexLess items) items chosen enough selection
  let equal := ancestor.any (fun a => decide (pivot ≤ a))
  obtain ⟨cut, done⟩ := partition_total valid.1 equal
  exact ⟨⟨cut, equal⟩, by simp [split, selection, atPivot, equal, done]⟩

structure Move where
  step : Step
  values : List Nat
  ancestor : Option Nat

/-- The saved pivot is outside the recursively sorted left slice. A right
continuation therefore reads the split's right suffix directly even though
the left call has already returned. -/
def Split.move (s : Split) (ancestor : Option Nat) (direction : Direction) : Option Move :=
  let n := s.cut.index
  match direction, s.equal with
  | .left, false => some ⟨.left n, s.cut.slots.take n, ancestor⟩
  | .right, false => some ⟨.right n, s.cut.slots.drop (n + 1), some s.cut.pivot⟩
  | .equalPrefix, true => some ⟨.equalPrefix n, s.cut.slots.drop (n + 1), none⟩
  | _, _ => none

theorem continuation_smaller {items : List Nat} {ancestor : Option Nat} {selected : Split}
    {dir : Direction} {next : Move} (splitRead : split items ancestor = some selected)
    (taken : selected.move ancestor dir = some next) :
    next.values.length < items.length := by
  obtain ⟨length, inside⟩ := split_shape splitRead
  cases dir <;> cases eq : selected.equal <;> simp [Split.move, eq] at taken
  all_goals subst next
  all_goals simp [List.length_take, List.length_drop, length, Nat.min_eq_left inside.le]
  all_goals omega

theorem continuation_native {items : List Nat} {ancestor : Option Nat} {selected : Split}
    {dir : Direction} {next : Move} {fuel : Nat}
    (splitRead : split items ancestor = some selected)
    (taken : selected.move ancestor dir = some next)
    (width : items.length < 2^61) (positive : 0 < fuel) (counter : fuel ≤ 120) :
    next.values.length < 2^61 ∧ fuel - 1 ≤ 120 ∧
      (BitVec.ofNat 32 fuel - 1).toNat = fuel - 1 :=
  ⟨(continuation_smaller splitRead taken).trans width, by omega,
    ForwardSortBranch.remaining_llvm positive counter⟩

def history (items : List Nat) (ancestor : Option Nat) (fuel : Nat) :
    List Direction → Option (List Step)
  | [] => some []
  | dir :: dirs => do
    guard (decide (32 < items.length ∧ 0 < fuel))
    let partition ← split items ancestor
    let moved ← partition.move ancestor dir
    let rest ← history moved.values moved.ancestor (fuel - 1) dirs
    return moved.step :: rest

/-- A solved path receives directions only. All partition operands, pivot
indices, and ordinary or equal-prefix partition counts come from the input. -/
def measure (img : Image) (items : List Nat) (tip : Tip) (dirs : List Direction) :
    Option (Measured img items.length) := do
  guard (items.length ≤ 20 || !existingRun items)
  let steps ← history items none (quickFuel items.length) dirs
  ForwardSortBranch.measure img items.length tip steps

theorem index_width {items : List Nat} {ancestor : Option Nat} {selected : Split}
    (ran : split items ancestor = some selected) (width : items.length < 2^61) :
    4 * (selected.cut.index + 1) < 2^63 ∧
      (BitVec.ofNat 64 items.length - BitVec.ofNat 64 (selected.cut.index + 1)).toNat =
        items.length - (selected.cut.index + 1) := by
  have mid := (split_shape ran).2
  exact ⟨by omega, ForwardSortDepth.right_llvm width (by omega)⟩

end RegexRel.SourceMatch.Resource.ForwardSortOperands
