module

public import RegexRel.RustDriftFinalSlice

@[expose] public section

/-!
# Frame the initialized driftsort stack slots

Raw cells outside the active prefix may still contain popped values.
Popping shortens the active prefix without writing storage; pushing
writes the next cell and keeps every surviving active cell.
-/

namespace RegexRel.RustDriftStackSlots

open RustDriftDriver RustDriftStackAccess

universe u
variable {T : Type u}

abbrev Slots (T : Type u) := List (Option (TreeCell T))

structure Initialized (slots : Slots T) (stack : List (TreeCell T)) : Prop where
  capacity : slots.length = 66
  active : ∀ index, index < stack.length →
    slots[index]? = (stack.reverse[index]?).map some

theorem initial_slots : Initialized (List.replicate 66 (none : Option (TreeCell T))) [] := by
  refine ⟨by simp, ?_⟩
  simp

private theorem reversed_top (cell : TreeCell T) (stack : List (TreeCell T)) :
    (cell :: stack).reverse[stack.length]? = some cell := by
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

theorem pop_preserves {slots : Slots T} {top : TreeCell T} {rest : List (TreeCell T)}
    (initialized : Initialized slots (top :: rest)) :
    Initialized slots rest := by
  refine ⟨initialized.capacity, ?_⟩
  intro index active
  have record := initialized.active index (by simp only [List.length_cons]; omega)
  rwa [List.reverse_cons, List.getElem?_append_left (by simpa only [List.length_reverse])] at record

theorem push_preserves {slots : Slots T} {stack : List (TreeCell T)}
    (initialized : Initialized slots stack) (cell : TreeCell T) (room : stack.length < 66) :
    Initialized (slots.set stack.length (some cell)) (cell :: stack) := by
  have inArray : stack.length < slots.length := by simpa only [initialized.capacity] using room
  refine ⟨by simpa using initialized.capacity, ?_⟩
  intro index active
  by_cases top : index = stack.length
  · subst index
    rw [List.getElem?_set_self inArray, reversed_top] <;> rfl
  · have previous : index < stack.length := by
      simp only [List.length_cons] at active
      omega
    rw [List.getElem?_set_ne (Ne.symm top), initialized.active index previous, List.reverse_cons,
      List.getElem?_append_left (by simpa only [List.length_reverse])]

theorem push_frames {slots : Slots T} {stack : List (TreeCell T)}
    (cell : TreeCell T) (index : Nat) (other : index ≠ stack.length) :
    (slots.set stack.length (some cell))[index]? = slots[index]? :=
  List.getElem?_set_ne (Ne.symm other)

end RegexRel.RustDriftStackSlots
