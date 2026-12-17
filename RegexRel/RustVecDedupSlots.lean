module

public import Std

@[expose] public section

/-!
# Logical slots for vector deduplication

The live prefix, a nonempty gap, and the unread suffix describe successful
compaction after the first duplicate. `none` marks absence of logical ownership;
it does not assert that Rust overwrites stale source bytes with a marker.
Numeric slot reads and updates below are proved on lists. Physical pointer,
allocation, aliasing, destructor and unwinding behavior are separate boundaries.
-/

namespace RegexRel.RustVecDedup

universe u

structure GapState (T : Type u) where
  before : List T
  previous : T
  extraHoles : Nat
  unread : List T

namespace GapState

variable {T : Type u}

def kept (s : GapState T) : List T := s.before ++ [s.previous]
def write (s : GapState T) : Nat := s.before.length + 1
def read (s : GapState T) : Nat := s.write + s.extraHoles + 1
def capacity (s : GapState T) : Nat := s.read + s.unread.length

def slots (s : GapState T) : List (Option T) :=
  s.kept.map some ++ List.replicate (s.extraHoles + 1) none ++ s.unread.map some

def discard (s : GapState T) : GapState T :=
  { s with extraHoles := s.extraHoles + 1, unread := s.unread.tail }

def retain (s : GapState T) (current : T) : GapState T :=
  { before := s.kept, previous := current, extraHoles := s.extraHoles,
    unread := s.unread.tail }

@[simp] theorem kept_length (s : GapState T) : s.kept.length = s.write := by
  simp [kept, write]

@[simp] theorem slots_length (s : GapState T) : s.slots.length = s.capacity := by
  simp [slots, capacity, read, Nat.add_assoc]

theorem cursor_bounds (s : GapState T) :
    0 < s.write ∧ s.write < s.read ∧ s.read ≤ s.capacity := by
  simp only [write, read, capacity]
  omega

theorem body_bounds (s : GapState T) (h : s.unread ≠ []) :
    s.read < s.capacity ∧ s.write - 1 < s.write := by
  have hl : 0 < s.unread.length := List.length_pos_iff.mpr h
  simp only [capacity, write]
  omega

@[simp] theorem discard_kept (s : GapState T) : s.discard.kept = s.kept := rfl
@[simp] theorem discard_write (s : GapState T) : s.discard.write = s.write := rfl
@[simp] theorem discard_unread (s : GapState T) : s.discard.unread = s.unread.tail := rfl

@[simp] theorem retain_kept (s : GapState T) (current : T) :
    (s.retain current).kept = s.kept ++ [current] := rfl

@[simp] theorem retain_unread (s : GapState T) (current : T) :
    (s.retain current).unread = s.unread.tail := rfl

@[simp] theorem discard_read (s : GapState T) : s.discard.read = s.read + 1 := by
  simp [discard, read, write, Nat.add_assoc]

@[simp] theorem retain_write (s : GapState T) (current : T) :
    (s.retain current).write = s.write + 1 := by
  simp [retain, write, kept]

@[simp] theorem retain_read (s : GapState T) (current : T) :
    (s.retain current).read = s.read + 1 := by
  simp [retain, read, write, kept]
  omega

@[simp] theorem discard_capacity (s : GapState T) (h : s.unread ≠ []) :
    s.discard.capacity = s.capacity := by
  cases hu : s.unread with
  | nil => exact False.elim (h hu)
  | cons current rest => simp [capacity, discard_read, hu]; omega

@[simp] theorem retain_capacity (s : GapState T) (current : T) (h : s.unread ≠ []) :
    (s.retain current).capacity = s.capacity := by
  cases hu : s.unread with
  | nil => exact False.elim (h hu)
  | cons head rest => simp [capacity, retain_read, hu]; omega

/-- Read the first element immediately following a list prefix. -/
theorem get_at_append_head (front : List (Option T)) (head : Option T)
    (tail : List (Option T)) : (front ++ head :: tail)[front.length]? = some head := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Replace the first element immediately following a list prefix. -/
theorem set_at_append_head (front : List (Option T)) (head value : Option T)
    (tail : List (Option T)) :
    (front ++ head :: tail).set front.length value = front ++ value :: tail := by
  rw [List.set_append_right _ _ (Nat.le_refl _)]
  simp

theorem slots_take_write (s : GapState T) :
    s.slots.take s.write = s.kept.map some := by
  have hlen : (s.kept.map some).length = s.write := by simp
  unfold slots
  rw [List.append_assoc, ← hlen, List.take_append_length]

theorem slots_drop_read (s : GapState T) :
    s.slots.drop s.read = s.unread.map some := by
  have hlen : (s.kept.map some ++ List.replicate (s.extraHoles + 1) none).length =
      s.read := by simp [read, Nat.add_assoc]
  unfold slots
  rw [← hlen, List.drop_append_length]

theorem slots_previous (s : GapState T) :
    s.slots[s.write - 1]? = some (some s.previous) := by
  simp [slots, kept, write, List.map_append, List.append_assoc]

theorem slots_current (s : GapState T) (current : T) (rest : List T)
    (h : s.unread = current :: rest) :
    s.slots[s.read]? = some (some current) := by
  simp [slots, read, h, Nat.add_assoc, List.append_assoc]

theorem slots_gap (s : GapState T) (i : Nat)
    (hwrite : s.write ≤ i) (hread : i < s.read) : s.slots[i]? = some none := by
  unfold slots
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by simpa using hwrite)]
  have hgap : i - (s.kept.map some).length <
      (List.replicate (s.extraHoles + 1) (none : Option T)).length := by
    simp only [List.length_map, kept_length, List.length_replicate, read] at *
    omega
  rw [List.getElem?_append_left hgap]
  exact List.getElem?_replicate_of_lt (by simpa using hgap)

theorem slots_write (s : GapState T) : s.slots[s.write]? = some none :=
  slots_gap s s.write (Nat.le_refl _) (cursor_bounds s).2.1

/-- Dropping the current element changes exactly its logical slot to empty. -/
theorem discard_slots (s : GapState T) (current : T) (rest : List T)
    (h : s.unread = current :: rest) :
    s.discard.slots = s.slots.set s.read none := by
  let front := s.kept.map some ++ List.replicate (s.extraHoles + 1) none
  have hlen : front.length = s.read := by simp [front, read, Nat.add_assoc]
  calc
    s.discard.slots = front ++ none :: rest.map some := by
      simp [slots, discard, kept, front, h, List.replicate_succ', List.append_assoc]
    _ = (front ++ some current :: rest.map some).set front.length none :=
      (set_at_append_head front (some current) none (rest.map some)).symm
    _ = s.slots.set s.read none := by
      rw [hlen]
      simp only [slots, h, List.map_cons, front]

/-- Moving a retained element fills the first hole and removes ownership from
its old read position. The unread suffix is unchanged. -/
theorem retain_slots (s : GapState T) (current : T) (rest : List T)
    (h : s.unread = current :: rest) :
    (s.retain current).slots = (s.slots.set s.read none).set s.write (some current) := by
  rw [← discard_slots s current rest h]
  simp [slots, retain, discard, kept, write, h, List.replicate_succ,
    List.append_assoc]

end GapState
end RegexRel.RustVecDedup
