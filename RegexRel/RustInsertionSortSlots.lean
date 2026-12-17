module

public import Std

@[expose] public section

/-!
# Logical slots for successful insertion sorting

A saved tail value and one logical hole describe `insert_tail`. The unscanned
prefix is stored in reverse order; shifted predecessors and the untouched
suffix retain their forward order. `none` denotes absence of logical ownership,
not cleared physical bytes. Pointer provenance, panic behavior and machine-word
arithmetic are separate from these natural-indexed list updates.
-/

namespace RegexRel.RustInsertionSort

universe u
variable {T : Type u}

structure Buffer (T : Type u) where
  slots : List (Option T)
  temp : Option T

namespace Buffer

def ofList (entries : List T) : Buffer T := ⟨entries.map some, none⟩

def save (b : Buffer T) (index : Nat) : Buffer T :=
  ⟨b.slots.set index none, b.slots[index]?.join⟩

def move (b : Buffer T) (source dest : Nat) : Buffer T :=
  ⟨(b.slots.set source none).set dest (b.slots[source]?.join), b.temp⟩

def fill (b : Buffer T) (index : Nat) : Buffer T :=
  ⟨b.slots.set index b.temp, none⟩

@[simp] theorem ofList_length (entries : List T) :
    (ofList entries).slots.length = entries.length := by simp [ofList]

@[simp] theorem save_length (b : Buffer T) (index : Nat) :
    (b.save index).slots.length = b.slots.length := by simp [save]

@[simp] theorem move_length (b : Buffer T) (source dest : Nat) :
    (b.move source dest).slots.length = b.slots.length := by simp [move]

@[simp] theorem fill_length (b : Buffer T) (index : Nat) :
    (b.fill index).slots.length = b.slots.length := by simp [fill]

end Buffer

structure HoleState (T : Type u) where
  beforeRev : List T
  current : T
  after : List T
  suffix : List T

namespace HoleState

def hole (s : HoleState T) : Nat := s.beforeRev.length

def capacity (s : HoleState T) : Nat :=
  s.beforeRev.length + 1 + s.after.length + s.suffix.length

def slots (s : HoleState T) : List (Option T) :=
  s.beforeRev.reverse.map some ++ none :: (s.after ++ s.suffix).map some

def buffer (s : HoleState T) : Buffer T := ⟨s.slots, some s.current⟩

def values (s : HoleState T) : List T :=
  s.beforeRev.reverse ++ s.current :: (s.after ++ s.suffix)

def move (s : HoleState T) (previous : T) (rest : List T) : HoleState T :=
  { s with beforeRev := rest, after := previous :: s.after }

@[simp] theorem slots_length (s : HoleState T) :
    s.slots.length = s.capacity := by
  simp only [slots, capacity, List.length_append, List.length_map, List.length_reverse,
    List.length_cons]
  omega

@[simp] theorem values_length (s : HoleState T) :
    s.values.length = s.capacity := by
  simp only [values, capacity, List.length_append, List.length_reverse, List.length_cons]
  omega

theorem hole_lt_capacity (s : HoleState T) : s.hole < s.capacity := by
  simp only [hole, capacity]
  omega

theorem previous_bounds (s : HoleState T) (h : s.beforeRev ≠ []) :
    s.hole - 1 < s.hole ∧ s.hole < s.capacity := by
  have hl : 0 < s.beforeRev.length := List.length_pos_iff.mpr h
  simpa only [hole] using And.intro (by omega : s.beforeRev.length - 1 < s.beforeRev.length)
    (hole_lt_capacity s)

theorem slots_hole (s : HoleState T) : s.slots[s.hole]? = some none := by
  simp [slots, hole]

theorem slots_previous (s : HoleState T) (previous : T) (rest : List T)
    (h : s.beforeRev = previous :: rest) :
    s.slots[s.hole - 1]? = some (some previous) := by
  simp [slots, hole, h, List.map_append, List.append_assoc]

theorem slots_take_hole (s : HoleState T) :
    s.slots.take s.hole = s.beforeRev.reverse.map some := by
  have hlen : (s.beforeRev.reverse.map some).length = s.hole := by simp [hole]
  unfold slots
  rw [← hlen, List.take_append_length]

theorem slots_drop_hole_succ (s : HoleState T) :
    s.slots.drop (s.hole + 1) = (s.after ++ s.suffix).map some := by
  simp [slots, hole, List.drop_append]

theorem move_hole (s : HoleState T) (previous : T) (rest : List T)
    (h : s.beforeRev = previous :: rest) :
    (s.move previous rest).hole = s.hole - 1 := by simp [move, hole, h]

theorem move_capacity (s : HoleState T) (previous : T) (rest : List T)
    (h : s.beforeRev = previous :: rest) :
    (s.move previous rest).capacity = s.capacity := by
  simp only [move, capacity, h, List.length_cons]
  omega

@[simp] theorem move_current (s : HoleState T) (previous : T) (rest : List T) :
    (s.move previous rest).current = s.current := rfl

@[simp] theorem move_suffix (s : HoleState T) (previous : T) (rest : List T) :
    (s.move previous rest).suffix = s.suffix := rfl

/-- Saving the tail makes exactly one logical hole and retains its value. -/
theorem save_initial (front : List T) (current : T) (suffix : List T) :
    (Buffer.ofList (front ++ current :: suffix)).save front.length =
      (HoleState.mk front.reverse current [] suffix).buffer := by
  simp [Buffer.ofList, Buffer.save, buffer, slots, List.map_append]

/-- The numeric predecessor-to-hole move is the corresponding logical shift. -/
theorem move_buffer (s : HoleState T) (previous : T) (rest : List T)
    (h : s.beforeRev = previous :: rest) :
    s.buffer.move (s.hole - 1) s.hole = (s.move previous rest).buffer := by
  simp [Buffer.move, buffer, slots, hole, move, h, List.map_append, List.append_assoc]

/-- Normal completion restores the saved value into the sole hole. -/
theorem fill_buffer (s : HoleState T) :
    s.buffer.fill s.hole = Buffer.ofList s.values := by
  simp [Buffer.fill, Buffer.ofList, buffer, slots, hole, values, List.map_append]

end HoleState
end RegexRel.RustInsertionSort
