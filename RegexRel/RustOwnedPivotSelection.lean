module

public import RegexRel.RustOwnedPartitionWindow

@[expose] public section

namespace RegexRel.RustOwnedPivotSelection

open RustOwnedStorage
open RustOwnedWindow (Window)
open RustPivotSelection
open RustInsertionSort (keyLess)
open RustQuickSortWhole (indexLess)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def readLive (window : Window) (input : List (Cell T)) (index : Nat) : Option T :=
  match window.read input index with
  | some (.live value) => some value
  | _ => none

def compareLive (key : T → K) (window : Window) (input : List (Cell T)) (i j : Nat) : Option Bool :=
  match readLive window input i, readLive window input j with
  | some left, some right => some (keyLess key left right)
  | _, _ => none

def median3Checked (compare : Nat → Nat → Option Bool) (a b c : Nat) : Option Selection := do
  let x ← compare a b
  let y ← compare a c
  if x = y then
    let z ← compare b c
    pure ⟨if z ≠ x then c else b, [⟨a, b, x⟩, ⟨a, c, y⟩, ⟨b, c, z⟩]⟩
  else
    pure ⟨a, [⟨a, b, x⟩, ⟨a, c, y⟩]⟩

def median3RecChecked (compare : Nat → Nat → Option Bool) (a b c n : Nat) : Option Selection :=
  if recur : 64 ≤ n * 8 then do
    let small := n / 8
    let first ← median3RecChecked compare a (a + small * 4) (a + small * 7) small
    let second ← median3RecChecked compare b (b + small * 4) (b + small * 7) small
    let third ← median3RecChecked compare c (c + small * 4) (c + small * 7) small
    let final ← median3Checked compare first.index second.index third.index
    pure (Selection.combine first second third final)
  else
    median3Checked compare a b c
termination_by n
decreasing_by all_goals exact pseudomedian_child_lt recur

def chooseChecked (compare : Nat → Nat → Option Bool) (length : Nat) : Option Selection :=
  if length < 8 then none
  else
    let eighth := length / 8
    if length < 64 then median3Checked compare 0 (eighth * 4) (eighth * 7)
    else median3RecChecked compare 0 (eighth * 4) (eighth * 7) eighth

/-- All comparisons read current live cells, and the selected value is read
from the original buffer without taking ownership of any cell. -/
def chooseWindow (key : T → K) (window : Window) (buffer : Buffer T) : Option (Selection × T) :=
  if window.base + window.width ≤ buffer.input.length then
    match chooseChecked (compareLive key window buffer.input) window.width with
    | none => none
    | some chosen =>
      match readLive window buffer.input chosen.index with
      | none => none
      | some value => some (chosen, value)
  else none

theorem median3Checked_eq (compare : Nat → Nat → Option Bool) (less : Nat → Nat → Bool)
    (limit : Nat) (agrees : ∀ i j, i < limit → j < limit → compare i j = some (less i j))
    (a b c : Nat) (ha : a < limit) (hb : b < limit) (hc : c < limit) :
    median3Checked compare a b c = some (median3 less a b c) := by
  simp only [median3Checked, agrees _ _ ha hb, agrees _ _ ha hc, agrees _ _ hb hc]
  by_cases equal : less a b = less a c <;> simp [equal, median3, observe]

theorem median3RecChecked_eq (compare : Nat → Nat → Option Bool) (less : Nat → Nat → Bool)
    (limit : Nat) (agrees : ∀ i j, i < limit → j < limit → compare i j = some (less i j))
    (a b c n : Nat) (positive : 0 < n)
    (ha : a + n ≤ limit) (hb : b + n ≤ limit) (hc : c + n ≤ limit) :
    median3RecChecked compare a b c n = some (median3Rec less a b c n) := by
  induction n using Nat.strongRecOn generalizing a b c with
  | ind n ih =>
      by_cases recurse : 64 ≤ n * 8
      · rw [median3RecChecked, dite_eq_left recurse, median3Rec_step less a b c n recurse]
        dsimp only
        have small := pseudomedian_child_lt recurse
        have nonzero := pseudomedian_child_pos recurse
        obtain ⟨a0, a4, a7⟩ := pseudomedian_subregions_fit a n limit recurse ha
        obtain ⟨b0, b4, b7⟩ := pseudomedian_subregions_fit b n limit recurse hb
        obtain ⟨c0, c4, c7⟩ := pseudomedian_subregions_fit c n limit recurse hc
        rw [ih _ small _ _ _ nonzero a0 a4 a7, ih _ small _ _ _ nonzero b0 b4 b7,
          ih _ small _ _ _ nonzero c0 c4 c7]
        have first := median3Rec_valid less limit _ _ _ _ nonzero a0 a4 a7
        have second := median3Rec_valid less limit _ _ _ _ nonzero b0 b4 b7
        have third := median3Rec_valid less limit _ _ _ _ nonzero c0 c4 c7
        change (do
          let result ← median3Checked compare _ _ _
          pure (Selection.combine _ _ _ result)) = _
        rw [median3Checked_eq compare less limit agrees _ _ _ first.1 second.1 third.1]
        rfl
      · rw [median3RecChecked, dite_eq_right recurse, median3Rec_stop less a b c n (by omega)]
        exact median3Checked_eq compare less limit agrees _ _ _ (by omega) (by omega) (by omega)

theorem chooseChecked_eq (compare : Nat → Nat → Option Bool) (less : Nat → Nat → Bool)
    (length : Nat) (agrees : ∀ i j, i < length → j < length → compare i j = some (less i j)) :
    chooseChecked compare length = choosePivot less length := by
  by_cases small : length < 8
  · simp only [chooseChecked, ite_eq_left small, choosePivot_abort less length small]
  · obtain ⟨positive, pos0, pos4, pos7⟩ :=
      choosePivot_sample_regions length (by omega)
    by_cases direct : length < 64
    · rw [chooseChecked, ite_eq_right small, ite_eq_left direct, choosePivot_direct less length
        (by omega) direct]
      exact median3Checked_eq compare less length agrees _ _ _ (by omega) (by omega) (by omega)
    · rw [chooseChecked, ite_eq_right small, ite_eq_right direct, choosePivot_recursive less length (by omega)]
      exact median3RecChecked_eq compare less length agrees _ _ _ _ positive
        (by omega) pos4 pos7

theorem readLive_eq (window : Window) (input : List (Cell T)) (entries : List T)
    (fits : window.Fits input) (live : window.slice input = entries.map Cell.live) (i : Nat) :
    readLive window input i = entries[i]? := by
  unfold readLive
  rw [window.read_eq_slice input i fits, live, List.getElem?_map]
  cases entries[i]? <;> rfl

theorem chooseWindow_eq (key : T → K) (window : Window) (buffer : Buffer T) (entries : List T)
    (fits : window.Fits buffer.input) (live : window.slice buffer.input = entries.map Cell.live)
    (enough : 8 ≤ entries.length) :
    ∃ selection value,
      choosePivot (indexLess key entries) entries.length = some selection ∧
      entries[selection.index]? = some value ∧
      chooseWindow key window buffer = some (selection, value) ∧
      selection.Valid (indexLess key entries) entries.length := by
  have length : entries.length = window.width := by
    have same := congrArg List.length live
    rw [window.slice_length buffer.input fits, List.length_map] at same
    exact same.symm
  have agrees : ∀ i j, i < window.width → j < window.width →
      compareLive key window buffer.input i j = some (indexLess key entries i j) := by
    intro i j hi hj
    rw [← length] at hi hj
    let left := entries[i]
    let right := entries[j]
    have hleft : entries[i]? = some left := List.getElem?_eq_getElem hi
    have hright : entries[j]? = some right := List.getElem?_eq_getElem hj
    rw [compareLive, readLive_eq window buffer.input entries fits live i,
      readLive_eq window buffer.input entries fits live j, hleft, hright,
      RustQuickSortWhole.indexLess_of_getElem key entries i j left right hleft hright]
  obtain ⟨chosen, selected, valid⟩ := choosePivot_valid (indexLess key entries) entries.length enough
  let value := entries[chosen.index]'valid.1
  have found : entries[chosen.index]? = some value := List.getElem?_eq_getElem valid.1
  refine ⟨chosen, value, selected, found, ?_, valid⟩
  have guard : window.base + window.width ≤ buffer.input.length := fits
  unfold chooseWindow
  rw [ite_eq_left guard, chooseChecked_eq _ _ _ agrees, ← length, selected]
  change (match readLive window buffer.input chosen.index with
    | none => none
    | some value => some (chosen, value)) = _
  rw [readLive_eq window buffer.input entries fits live, found]

namespace Controls

def increasing (size : Nat) : Option (Nat × Nat × Nat) :=
  let buffer := Buffer.ofList (List.range size) 0
  (chooseWindow id ⟨0, size⟩ buffer).map fun (selection, value) =>
    (selection.index, value, selection.observations.length)

theorem length_seven : increasing 7 = none := by decide +kernel
theorem length_eight : increasing 8 = some (4, 4, 3) := by decide +kernel
theorem length_sixty_three : increasing 63 = some (28, 28, 3) := by decide +kernel
theorem length_sixty_four : increasing 64 = some (36, 36, 12) := by decide +kernel
theorem length_five_hundred_twelve : increasing 512 = some (292, 292, 39) := by
  decide +kernel

theorem duplicates_at_offset :
    (chooseWindow id ⟨1, 8⟩ (Buffer.ofList (99 :: List.replicate 8 (7 : Nat)) 0)).map
      (fun (selection, value) => (selection.index, value)) = some (4, 7) := by
  decide +kernel

theorem vacant_sample_rejects :
    (chooseWindow id ⟨1, 8⟩
      (⟨.live 99 :: .vacant (some (7 : Nat)) :: List.replicate 7 (.live 7), []⟩ : Buffer Nat)).isNone =
      true := by decide +kernel

end Controls

end RegexRel.RustOwnedPivotSelection
