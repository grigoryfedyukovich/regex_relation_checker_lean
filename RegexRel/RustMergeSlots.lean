module

public import RegexRel.RustVecDedupSlots

@[expose] public section

/-!
# Numeric logical slots for successful stable merging

Input and scratch are independently indexed lists of optional owned values.
Saving and restoring use slices of the existing buffers; individual moves read
their numeric source before updating either buffer. `none` transfers logical
ownership and does not assert that Rust clears stale source bytes. The state
invariants below connect these numeric operations to the two merge directions.
Raw-pointer provenance, physical allocation and copying, and panic unwinding
remain separate from this successful natural-indexed model.
-/

namespace RegexRel.RustMergeSlots

universe u
variable {T : Type u}

open RustVecDedup.GapState (get_at_append_head set_at_append_head)

private theorem replicate_none_cons (count : Nat) (tail : List (Option T)) :
    List.replicate count none ++ none :: tail = none :: (List.replicate count none ++ tail) := by
  induction count with
  | zero => rfl
  | succ count ih => simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons none) ih

private theorem move_across_holes (before after : List (Option T))
    (count : Nat) (current : Option T) :
    ((before ++ current :: (List.replicate count none ++ after)).set before.length none).set
      (before.length + count) current =
      before ++ List.replicate count none ++ current :: after := by
  rw [set_at_append_head]
  have hgap : before ++ none :: (List.replicate count none ++ after) =
      (before ++ List.replicate count none) ++ none :: after := by
    simp only [List.append_assoc, replicate_none_cons]
  rw [hgap]
  have hlength : before.length + count = (before ++ List.replicate count (none : Option T)).length := by
    simp
  rw [hlength, set_at_append_head]

structure Buffer (T : Type u) where
  input : List (Option T)
  scratch : List (Option T)

namespace Buffer

def ofList (entries : List T) (capacity : Nat) : Buffer T :=
  ⟨entries.map some, List.replicate capacity none⟩

def save (b : Buffer T) (start count : Nat) : Buffer T :=
  ⟨b.input.take start ++ List.replicate count none ++ b.input.drop (start + count),
    (b.input.drop start).take count ++ b.scratch.drop count⟩

def moveScratch (b : Buffer T) (source destination : Nat) : Buffer T :=
  ⟨b.input.set destination (b.scratch[source]?.join), b.scratch.set source none⟩

def moveInput (b : Buffer T) (source destination : Nat) : Buffer T :=
  ⟨(b.input.set source none).set destination (b.input[source]?.join), b.scratch⟩

def restore (b : Buffer T) (source destination count : Nat) : Buffer T :=
  ⟨b.input.take destination ++ (b.scratch.drop source).take count ++
      b.input.drop (destination + count),
    b.scratch.take source ++ List.replicate count none ++ b.scratch.drop (source + count)⟩

def owned (b : Buffer T) : List T := b.input.filterMap id ++ b.scratch.filterMap id

@[simp] theorem ofList_owned (entries : List T) (capacity : Nat) :
    (ofList entries capacity).owned = entries := by
  simp [owned, ofList, List.filterMap_map]

@[simp] theorem ofList_input_length (entries : List T) (capacity : Nat) :
    (ofList entries capacity).input.length = entries.length := by simp [ofList]

@[simp] theorem ofList_scratch_length (entries : List T) (capacity : Nat) :
    (ofList entries capacity).scratch.length = capacity := by simp [ofList]

@[simp] theorem moveScratch_input_length (b : Buffer T) (source destination : Nat) :
    (b.moveScratch source destination).input.length = b.input.length := by simp [moveScratch]

@[simp] theorem moveScratch_scratch_length (b : Buffer T) (source destination : Nat) :
    (b.moveScratch source destination).scratch.length = b.scratch.length := by simp [moveScratch]

@[simp] theorem moveInput_input_length (b : Buffer T) (source destination : Nat) :
    (b.moveInput source destination).input.length = b.input.length := by simp [moveInput]

@[simp] theorem moveInput_scratch (b : Buffer T) (source destination : Nat) :
    (b.moveInput source destination).scratch = b.scratch := rfl

theorem save_input_length (b : Buffer T) (start count : Nat)
    (h : start + count ≤ b.input.length) :
    (b.save start count).input.length = b.input.length := by
  simp only [save, List.length_append, List.length_take, List.length_replicate, List.length_drop]
  omega

theorem save_scratch_length (b : Buffer T) (start count : Nat)
    (hi : start + count ≤ b.input.length) (hs : count ≤ b.scratch.length) :
    (b.save start count).scratch.length = b.scratch.length := by
  simp only [save, List.length_append, List.length_take, List.length_drop]
  omega

theorem restore_input_length (b : Buffer T) (source destination count : Nat)
    (hi : destination + count ≤ b.input.length) (hs : source + count ≤ b.scratch.length) :
    (b.restore source destination count).input.length = b.input.length := by
  simp only [restore, List.length_append, List.length_take, List.length_drop]
  omega

theorem restore_scratch_length (b : Buffer T) (source destination count : Nat)
    (hs : source + count ≤ b.scratch.length) :
    (b.restore source destination count).scratch.length = b.scratch.length := by
  simp only [restore, List.length_append, List.length_take, List.length_replicate, List.length_drop]
  omega

private theorem filterMap_middle (slots : List (Option T)) (start count : Nat) :
    slots.filterMap id = (slots.take start).filterMap id ++
      ((slots.drop start).take count).filterMap id ++ (slots.drop (start + count)).filterMap id := by
  have h : slots.take start ++ ((slots.drop start).take count ++
      slots.drop (start + count)) = slots := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  simpa only [List.filterMap_append, List.append_assoc] using congrArg (List.filterMap id) h.symm

private theorem split_at_owned_slot (slots : List (Option T)) (index : Nat)
    (value : Option T) (h : slots[index]? = some value) :
    slots = slots.take index ++ value :: slots.drop (index + 1) := by
  obtain ⟨hbound, hvalue⟩ := List.getElem?_eq_some_iff.mp h
  calc
    slots = slots.take index ++ slots.drop index := (List.take_append_drop index slots).symm
    _ = slots.take index ++ value :: slots.drop (index + 1) := by
      rw [List.drop_eq_getElem_cons hbound, hvalue]

theorem set_none_owned_perm (slots : List (Option T)) (index : Nat)
    (value : T) (h : slots[index]? = some (some value)) :
    (value :: (slots.set index none).filterMap id).Perm (slots.filterMap id) := by
  have hbound := (List.getElem?_eq_some_iff.mp h).choose
  have horiginal : slots.filterMap id = (slots.take index).filterMap id ++
      value :: (slots.drop (index + 1)).filterMap id := by
    simpa [List.filterMap_cons] using
      congrArg (List.filterMap id) (split_at_owned_slot slots index (some value) h)
  simpa [List.set_eq_take_append_cons_drop, hbound, horiginal] using
    (List.perm_middle (l₁ := (slots.take index).filterMap id)
      (l₂ := (slots.drop (index + 1)).filterMap id) (a := value)).symm

theorem set_some_owned_perm (slots : List (Option T)) (index : Nat)
    (value : T) (h : slots[index]? = some none) :
    ((slots.set index (some value)).filterMap id).Perm (value :: slots.filterMap id) := by
  have hbound := (List.getElem?_eq_some_iff.mp h).choose
  have horiginal : slots.filterMap id = (slots.take index).filterMap id ++
      (slots.drop (index + 1)).filterMap id := by
    simpa [List.filterMap_cons] using
      congrArg (List.filterMap id) (split_at_owned_slot slots index none h)
  simp [List.set_eq_take_append_cons_drop, hbound, horiginal]

/-- Moving one initialized scratch value to an input hole preserves all owned
occurrences, including equal values at distinct positions. -/
theorem moveScratch_owned_perm (b : Buffer T) (source destination : Nat) (value : T)
    (hsource : b.scratch[source]? = some (some value))
    (hdestination : b.input[destination]? = some none) :
    (b.moveScratch source destination).owned.Perm b.owned := by
  have hfill := set_some_owned_perm b.input destination value hdestination
  have hclear := set_none_owned_perm b.scratch source value hsource
  have hmiddle : ((value :: b.input.filterMap id) ++ (b.scratch.set source none).filterMap id).Perm
      (b.input.filterMap id ++ value :: (b.scratch.set source none).filterMap id) := by
    simpa only [List.cons_append] using
      (List.perm_middle (l₁ := b.input.filterMap id)
        (l₂ := (b.scratch.set source none).filterMap id) (a := value)).symm
  simpa only [moveScratch, owned, hsource, Option.join_some] using
    (hfill.append_right _).trans (hmiddle.trans (hclear.append_left _))

/-- An input-to-input transfer preserves ownership when its destination is a
hole. The initialized source and empty destination must be distinct. -/
theorem moveInput_owned_perm (b : Buffer T) (source destination : Nat) (value : T)
    (hsource : b.input[source]? = some (some value))
    (hdestination : b.input[destination]? = some none) :
    (b.moveInput source destination).owned.Perm b.owned := by
  have hne : source ≠ destination := by
    intro heq
    subst destination
    simp [hsource] at hdestination
  have hhole : (b.input.set source none)[destination]? = some none := by
    rw [List.getElem?_set_ne hne, hdestination]
  have hfill := set_some_owned_perm (b.input.set source none) destination value hhole
  have hclear := set_none_owned_perm b.input source value hsource
  simpa only [moveInput, owned, hsource, Option.join_some] using
    (hfill.trans hclear).append_right (b.scratch.filterMap id)

/-- Bulk saving transfers an initialized source segment into an empty scratch
prefix. Bounds also match the separately proved capacity contracts. -/
theorem save_owned_perm (b : Buffer T) (start count : Nat) (values : List T)
    (_hsource : start + count ≤ b.input.length) (_hvalues : values.length = count)
    (hsegment : (b.input.drop start).take count = values.map some)
    (_hdestination : count ≤ b.scratch.length)
    (hholes : b.scratch.take count = List.replicate count none) :
    (b.save start count).owned.Perm b.owned := by
  have hinput : b.input.filterMap id = (b.input.take start).filterMap id ++
      values ++ (b.input.drop (start + count)).filterMap id := by
    simpa [hsegment, List.filterMap_map] using filterMap_middle b.input start count
  have hscratch : b.scratch.filterMap id = (b.scratch.drop count).filterMap id := by
    simpa [hholes] using filterMap_middle b.scratch 0 count
  have hp := (List.perm_append_comm (l₁ := (b.input.drop (start + count)).filterMap id)
    (l₂ := values)).append_left ((b.input.take start).filterMap id)
  simpa [save, owned, hsegment, hinput, hscratch, List.filterMap_map, List.append_assoc] using
    hp.append_right ((b.scratch.drop count).filterMap id)

/-- Bulk restoration transfers an initialized scratch segment into an input
hole segment and empties its old scratch ownership. -/
theorem restore_owned_perm (b : Buffer T) (source destination count : Nat) (values : List T)
    (_hsource : source + count ≤ b.scratch.length) (_hvalues : values.length = count)
    (hsegment : (b.scratch.drop source).take count = values.map some)
    (_hdestination : destination + count ≤ b.input.length)
    (hholes : (b.input.drop destination).take count = List.replicate count none) :
    (b.restore source destination count).owned.Perm b.owned := by
  have hinput : b.input.filterMap id = (b.input.take destination).filterMap id ++
      (b.input.drop (destination + count)).filterMap id := by
    simpa [hholes] using filterMap_middle b.input destination count
  have hscratch : b.scratch.filterMap id = (b.scratch.take source).filterMap id ++
      values ++ (b.scratch.drop (source + count)).filterMap id := by
    simpa [hsegment, List.filterMap_map] using filterMap_middle b.scratch source count
  have hp := (List.perm_append_comm (l₁ := values)
    (l₂ := (b.input.drop (destination + count)).filterMap id ++ (b.scratch.take source).filterMap id)).append_left
      ((b.input.take destination).filterMap id)
  simpa [restore, owned, hsegment, hinput, hscratch, List.filterMap_map, List.append_assoc] using
    hp.append_right ((b.scratch.drop (source + count)).filterMap id)

end Buffer

structure UpState (T : Type u) where
  before : List T
  consumed : Nat
  left : List T
  right : List T
  extra : Nat

namespace UpState

def write (s : UpState T) : Nat := s.before.length
def leftRead (s : UpState T) : Nat := s.consumed
def rightRead (s : UpState T) : Nat := s.before.length + s.left.length
def inputCapacity (s : UpState T) : Nat := s.before.length + s.left.length + s.right.length
def scratchCapacity (s : UpState T) : Nat := s.consumed + s.left.length + s.extra
def values (s : UpState T) : List T := s.before ++ s.left ++ s.right

def buffer (s : UpState T) : Buffer T :=
  ⟨s.before.map some ++ List.replicate s.left.length none ++ s.right.map some,
    List.replicate s.consumed none ++ s.left.map some ++ List.replicate s.extra none⟩

def takeLeft (s : UpState T) (current : T) (rest : List T) : UpState T :=
  { s with before := s.before ++ [current], consumed := s.consumed + 1, left := rest }

def takeRight (s : UpState T) (current : T) (rest : List T) : UpState T :=
  { s with before := s.before ++ [current], right := rest }

@[simp] theorem buffer_input_length (s : UpState T) :
    s.buffer.input.length = s.inputCapacity := by simp [buffer, inputCapacity, Nat.add_assoc]

@[simp] theorem buffer_scratch_length (s : UpState T) :
    s.buffer.scratch.length = s.scratchCapacity := by simp [buffer, scratchCapacity, Nat.add_assoc]

@[simp] theorem values_length (s : UpState T) : s.values.length = s.inputCapacity := by
  simp [values, inputCapacity, Nat.add_assoc]

theorem takeLeft_inputCapacity (s : UpState T) (current : T) (rest : List T)
    (h : s.left = current :: rest) :
    (s.takeLeft current rest).inputCapacity = s.inputCapacity := by
  simp only [takeLeft, inputCapacity, h, List.length_append, List.length_cons, List.length_nil]
  omega

theorem takeLeft_scratchCapacity (s : UpState T) (current : T) (rest : List T)
    (h : s.left = current :: rest) :
    (s.takeLeft current rest).scratchCapacity = s.scratchCapacity := by
  simp only [takeLeft, scratchCapacity, h, List.length_cons]
  omega

theorem takeRight_inputCapacity (s : UpState T) (current : T) (rest : List T)
    (h : s.right = current :: rest) :
    (s.takeRight current rest).inputCapacity = s.inputCapacity := by
  simp only [takeRight, inputCapacity, List.length_append, h, List.length_cons, List.length_nil]
  omega

@[simp] theorem takeRight_scratchCapacity (s : UpState T) (current : T) (rest : List T) :
    (s.takeRight current rest).scratchCapacity = s.scratchCapacity := rfl

theorem save_initial (left right : List T) (extra : Nat) :
    (Buffer.ofList (left ++ right) (left.length + extra)).save 0 left.length =
      (UpState.mk [] 0 left right extra).buffer := by
  simp [Buffer.ofList, Buffer.save, buffer, List.map_append]

theorem save_initial_capacity (left right : List T) (capacity : Nat)
    (h : left.length ≤ capacity) :
    (Buffer.ofList (left ++ right) capacity).save 0 left.length =
      (UpState.mk [] 0 left right (capacity - left.length)).buffer := by
  have hc : capacity = left.length + (capacity - left.length) := by omega
  simpa only [← hc] using save_initial left right (capacity - left.length)

theorem slots_left (s : UpState T) (current : T) (rest : List T)
    (h : s.left = current :: rest) :
    s.buffer.scratch[s.leftRead]? = some (some current) := by
  simp [buffer, leftRead, h, List.append_assoc]

theorem slots_right (s : UpState T) (current : T) (rest : List T)
    (h : s.right = current :: rest) :
    s.buffer.input[s.rightRead]? = some (some current) := by
  simp [buffer, rightRead, h, List.append_assoc]

theorem slots_write (s : UpState T) (h : s.left ≠ []) :
    s.buffer.input[s.write]? = some none := by
  cases hl : s.left with
  | nil => exact False.elim (h hl)
  | cons current rest => simp [buffer, write, hl, List.replicate_succ, List.append_assoc]

theorem body_bounds (s : UpState T) (hl : s.left ≠ []) (hr : s.right ≠ []) :
    s.leftRead < s.scratchCapacity ∧ s.rightRead < s.inputCapacity ∧
      s.write < s.inputCapacity ∧ s.write < s.rightRead := by
  have hleft := List.length_pos_iff.mpr hl
  have hright := List.length_pos_iff.mpr hr
  simp only [leftRead, rightRead, write, scratchCapacity, inputCapacity]
  omega

theorem takeLeft_buffer (s : UpState T) (current : T) (rest : List T)
    (h : s.left = current :: rest) :
    s.buffer.moveScratch s.leftRead s.write = (s.takeLeft current rest).buffer := by
  simp [Buffer.moveScratch, buffer, leftRead, write, takeLeft, h,
    List.map_append, List.replicate_succ, List.append_assoc, replicate_none_cons]

theorem takeRight_buffer (s : UpState T) (current : T) (rest : List T)
    (h : s.right = current :: rest) (hl : s.left ≠ []) :
    s.buffer.moveInput s.rightRead s.write = (s.takeRight current rest).buffer := by
  cases hleft : s.left with
  | nil => exact False.elim (hl hleft)
  | cons first lefts =>
      simp [Buffer.moveInput, buffer, rightRead, write, takeRight, h, hleft,
        List.map_append, List.replicate_succ, List.append_assoc, replicate_none_cons]

theorem restore_buffer (s : UpState T) :
    s.buffer.restore s.consumed s.write s.left.length =
      Buffer.ofList s.values s.scratchCapacity := by
  simp [Buffer.restore, Buffer.ofList, buffer, write, values, scratchCapacity,
    List.drop_append, List.map_append, List.append_assoc, Nat.add_assoc]

theorem owned_perm (s : UpState T) : s.buffer.owned.Perm s.values := by
  simp only [Buffer.owned, buffer, values, List.filterMap_append, List.filterMap_map]
  simpa [List.append_assoc] using
    (List.perm_append_comm (l₁ := s.right) (l₂ := s.left)).append_left s.before

end UpState

structure DownState (T : Type u) where
  left : List T
  right : List T
  after : List T
  consumed : Nat
  extra : Nat

namespace DownState

def write (s : DownState T) : Nat := s.left.length + s.right.length - 1
def leftRead (s : DownState T) : Nat := s.left.length - 1
def rightRead (s : DownState T) : Nat := s.right.length - 1
def inputCapacity (s : DownState T) : Nat := s.left.length + s.right.length + s.after.length
def scratchCapacity (s : DownState T) : Nat := s.right.length + s.consumed + s.extra
def values (s : DownState T) : List T := s.left ++ s.right ++ s.after

def buffer (s : DownState T) : Buffer T :=
  ⟨s.left.map some ++ List.replicate s.right.length none ++ s.after.map some,
    s.right.map some ++ List.replicate (s.consumed + s.extra) none⟩

def takeLeft (s : DownState T) (current : T) (rest : List T) : DownState T :=
  { s with left := rest, after := current :: s.after }

def takeRight (s : DownState T) (current : T) (rest : List T) : DownState T :=
  { s with right := rest, after := current :: s.after, consumed := s.consumed + 1 }

@[simp] theorem buffer_input_length (s : DownState T) :
    s.buffer.input.length = s.inputCapacity := by simp [buffer, inputCapacity, Nat.add_assoc]

@[simp] theorem buffer_scratch_length (s : DownState T) :
    s.buffer.scratch.length = s.scratchCapacity := by simp [buffer, scratchCapacity, Nat.add_assoc]

@[simp] theorem values_length (s : DownState T) : s.values.length = s.inputCapacity := by
  simp [values, inputCapacity, Nat.add_assoc]

theorem takeLeft_inputCapacity (s : DownState T) (current : T) (rest : List T)
    (h : s.left = rest ++ [current]) :
    (s.takeLeft current rest).inputCapacity = s.inputCapacity := by
  simp only [takeLeft, inputCapacity, h, List.length_append, List.length_cons, List.length_nil]
  omega

@[simp] theorem takeLeft_scratchCapacity (s : DownState T) (current : T) (rest : List T) :
    (s.takeLeft current rest).scratchCapacity = s.scratchCapacity := rfl

theorem takeRight_inputCapacity (s : DownState T) (current : T) (rest : List T)
    (h : s.right = rest ++ [current]) :
    (s.takeRight current rest).inputCapacity = s.inputCapacity := by
  simp only [takeRight, inputCapacity, h, List.length_append, List.length_cons, List.length_nil]
  omega

theorem takeRight_scratchCapacity (s : DownState T) (current : T) (rest : List T)
    (h : s.right = rest ++ [current]) :
    (s.takeRight current rest).scratchCapacity = s.scratchCapacity := by
  simp only [takeRight, scratchCapacity, h, List.length_append, List.length_singleton]
  omega

theorem save_initial (left right : List T) (extra : Nat) :
    (Buffer.ofList (left ++ right) (right.length + extra)).save left.length right.length =
      (DownState.mk left right [] 0 extra).buffer := by
  simp [Buffer.ofList, Buffer.save, buffer, List.map_append, List.drop_append]
  exact List.take_of_length_le (by simp)

theorem save_initial_capacity (left right : List T) (capacity : Nat)
    (h : right.length ≤ capacity) :
    (Buffer.ofList (left ++ right) capacity).save left.length right.length =
      (DownState.mk left right [] 0 (capacity - right.length)).buffer := by
  have hc : capacity = right.length + (capacity - right.length) := by omega
  simpa only [← hc] using save_initial left right (capacity - right.length)

theorem slots_left (s : DownState T) (current : T) (rest : List T)
    (h : s.left = rest ++ [current]) :
    s.buffer.input[s.leftRead]? = some (some current) := by
  simp [buffer, leftRead, h, List.map_append, List.append_assoc]

theorem slots_right (s : DownState T) (current : T) (rest : List T)
    (h : s.right = rest ++ [current]) :
    s.buffer.scratch[s.rightRead]? = some (some current) := by
  simp [buffer, rightRead, h, List.map_append, List.append_assoc]

theorem slots_write (s : DownState T) (h : s.right ≠ []) :
    s.buffer.input[s.write]? = some none := by
  cases hr : s.right with
  | nil => exact False.elim (h hr)
  | cons current rest =>
      simp [buffer, write, hr, List.replicate_succ', List.append_assoc]

theorem body_bounds (s : DownState T) (hl : s.left ≠ []) (hr : s.right ≠ []) :
    s.leftRead < s.inputCapacity ∧ s.rightRead < s.scratchCapacity ∧
      s.write < s.inputCapacity ∧ s.leftRead < s.write := by
  have hleft := List.length_pos_iff.mpr hl
  have hright := List.length_pos_iff.mpr hr
  simp only [leftRead, rightRead, write, scratchCapacity, inputCapacity]
  omega

theorem takeLeft_buffer (s : DownState T) (current : T) (rest : List T)
    (h : s.left = rest ++ [current]) (_hr : s.right ≠ []) :
    s.buffer.moveInput s.leftRead s.write = (s.takeLeft current rest).buffer := by
  unfold Buffer.moveInput
  rw [slots_left s current rest h]
  simp only [Option.join_some]
  refine congr (congrArg Buffer.mk ?_) ?_
  · have hread : s.leftRead = rest.length := by simp [leftRead, h]
    have hwrite : s.write = rest.length + s.right.length := by
      simp only [write, h, List.length_append, List.length_singleton]
      omega
    rw [hread, hwrite]
    simpa only [buffer, takeLeft, h, List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.append_assoc, List.cons_append, List.nil_append, List.length_map] using
      move_across_holes (rest.map some) (s.after.map some) s.right.length (some current)
  · rfl

theorem takeRight_buffer (s : DownState T) (current : T) (rest : List T)
    (h : s.right = rest ++ [current]) :
    s.buffer.moveScratch s.rightRead s.write = (s.takeRight current rest).buffer := by
  unfold Buffer.moveScratch
  rw [slots_right s current rest h]
  simp only [Option.join_some]
  refine congr (congrArg Buffer.mk ?_) ?_
  · simp [buffer, write, takeRight, h, List.replicate_succ', List.append_assoc]
  · have hc : s.consumed + 1 + s.extra = (s.consumed + s.extra) + 1 := by omega
    simp [buffer, rightRead, takeRight, h, hc, List.map_append,
      List.replicate_succ, List.append_assoc]

theorem restore_buffer (s : DownState T) :
    s.buffer.restore 0 s.left.length s.right.length =
      Buffer.ofList s.values s.scratchCapacity := by
  simp [Buffer.restore, Buffer.ofList, buffer, values, scratchCapacity,
    List.take_append, List.drop_append, List.map_append, List.append_assoc, Nat.add_assoc]

theorem owned_perm (s : DownState T) : s.buffer.owned.Perm s.values := by
  simp only [Buffer.owned, buffer, values, List.filterMap_append, List.filterMap_map]
  simpa [List.append_assoc] using
    (List.perm_append_comm (l₁ := s.after) (l₂ := s.right)).append_left s.left

end DownState
end RegexRel.RustMergeSlots
