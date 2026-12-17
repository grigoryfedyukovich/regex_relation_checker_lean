module

public import RegexRel.RustOwnedBulk
public import RegexRel.RustQuickSortControl
public import RegexRel.RustQuickSortRecursiveStable

@[expose] public section

/-!
# Checked stable partition with retained payload

Both classes are transferred from live input cells into scratch: the left
class grows forward and the right class grows backwards. The selected pivot
occurrence uses its forced direction without calling the comparator. Copy-back
restores the left class forward and the right scratch segment in reverse.

This is successful pure-callback value-storage execution. Allocation, pointer
provenance, interior-mutability repair and unwind/destructor behavior remain
separate obligations.
-/

namespace RegexRel.RustOwnedPartition

open RustOwnedStorage

universe u
variable {T : Type u}

def liveSlots (values : List T) : List (Cell T) := values.map Cell.live

def releasedSlots (values : List T) : List (Cell T) :=
  values.map (fun value => Cell.vacant (some value))

@[simp] theorem liveSlots_length (values : List T) :
    (liveSlots values).length = values.length := by simp [liveSlots]

@[simp] theorem releasedSlots_length (values : List T) :
    (releasedSlots values).length = values.length := by simp [releasedSlots]

@[simp] theorem liveSlots_append (first second : List T) :
    liveSlots (first ++ second) = liveSlots first ++ liveSlots second := by
  simp only [liveSlots, List.map_append]

@[simp] theorem releasedSlots_append (first second : List T) :
    releasedSlots (first ++ second) = releasedSlots first ++ releasedSlots second := by
  simp only [releasedSlots, List.map_append]

@[simp] theorem liveSlots_release (values : List T) :
    (liveSlots values).map Cell.release = releasedSlots values := by
  simp only [liveSlots, releasedSlots, List.map_map, Function.comp_def, Cell.release_live]

theorem get_at_append_head {α : Type u} (front : List α) (head : α)
    (tail : List α) : (front ++ head :: tail)[front.length]? = some head := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem set_at_append_head {α : Type u} (front : List α) (head value : α)
    (tail : List α) :
    (front ++ head :: tail).set front.length value = front ++ value :: tail := by
  rw [List.set_append_right _ _ (Nat.le_refl _)]
  simp

def swapBuffer (buffer : Buffer T) : Buffer T := ⟨buffer.scratch, buffer.input⟩

@[simp] theorem swapBuffer_swapBuffer (buffer : Buffer T) :
    swapBuffer (swapBuffer buffer) = buffer := by cases buffer; rfl

theorem swapBuffer_owned_perm (buffer : Buffer T) :
    (swapBuffer buffer).owned.Perm buffer.owned := by
  change ((projectSlots buffer.scratch).filterMap id ++
    (projectSlots buffer.input).filterMap id).Perm
    ((projectSlots buffer.input).filterMap id ++
      (projectSlots buffer.scratch).filterMap id)
  exact List.perm_append_comm

/-- Input-to-scratch transfer reuses the checked reverse-direction primitive
after swapping the two independently indexed buffers. -/
def moveToScratch (buffer : Buffer T) (source destination : Nat) : Option (Buffer T) :=
  ((swapBuffer buffer).moveScratch source destination).map swapBuffer

theorem moveToScratch_of_cells (buffer : Buffer T) (source destination : Nat)
    (value : T) (stale : Option T)
    (hs : buffer.input[source]? = some (.live value))
    (hd : buffer.scratch[destination]? = some (.vacant stale)) :
    moveToScratch buffer source destination =
      some ⟨buffer.input.set source (.vacant (some value)),
        buffer.scratch.set destination (.live value)⟩ := by
  simp only [moveToScratch, swapBuffer, Buffer.moveScratch, hs, hd,
    Buffer.scratchTransfer, Option.map_some]

theorem moveToScratch_contract (buffer result : Buffer T) (source destination : Nat)
    (accepted : moveToScratch buffer source destination = some result) :
    result.input.length = buffer.input.length ∧
      result.scratch.length = buffer.scratch.length ∧
      result.owned.Perm buffer.owned ∧
      source < buffer.input.length ∧ destination < buffer.scratch.length := by
  cases moved : (swapBuffer buffer).moveScratch source destination with
  | none => simp only [moveToScratch, moved, Option.map_none] at accepted; cases accepted
  | some next =>
      have equal : swapBuffer next = result := by
        simpa only [moveToScratch, moved, Option.map_some, Option.some.injEq] using accepted
      subst result
      obtain ⟨_project, inputLength, scratchLength, owned, sourceBound, destinationBound⟩ :=
        Buffer.moveScratch_contract (swapBuffer buffer) next source destination moved
      refine ⟨?_, ?_, (swapBuffer_owned_perm next).trans
        (owned.trans (swapBuffer_owned_perm buffer)), ?_, ?_⟩
      · simpa only [swapBuffer] using scratchLength
      · simpa only [swapBuffer] using inputLength
      · simpa only [swapBuffer] using sourceBound
      · simpa only [swapBuffer] using destinationBound

theorem moveToScratch_frames (buffer result : Buffer T)
    (source destination inputIndex scratchIndex : Nat)
    (accepted : moveToScratch buffer source destination = some result)
    (hi : inputIndex ≠ source) (hs : scratchIndex ≠ destination) :
    result.input[inputIndex]? = buffer.input[inputIndex]? ∧
      result.scratch[scratchIndex]? = buffer.scratch[scratchIndex]? := by
  cases moved : (swapBuffer buffer).moveScratch source destination with
  | none => simp only [moveToScratch, moved, Option.map_none] at accepted; cases accepted
  | some next =>
      have equal : swapBuffer next = result := by
        simpa only [moveToScratch, moved, Option.map_some, Option.some.injEq] using accepted
      subst result
      obtain ⟨value, stale, sourceCell, destinationCell, rfl⟩ :=
        (Buffer.moveScratch_success_iff (swapBuffer buffer) next source destination).mp moved
      have frame := Buffer.scratchTransfer_frames (swapBuffer buffer)
        source destination scratchIndex inputIndex value hs hi
      exact ⟨frame.2, frame.1⟩

/-- Restore a descending scratch interval into ascending input destinations. -/
def restoreRight : Nat → Nat → Nat → Buffer T → Option (Buffer T)
  | 0, _, _, buffer => some buffer
  | count + 1, sourceEnd, destination, buffer =>
      match buffer.moveScratch (sourceEnd - 1) destination with
      | none => none
      | some next => restoreRight count (sourceEnd - 1) (destination + 1) next

private theorem moveScratch_view (beforeInput afterInput beforeScratch afterScratch : List (Cell T))
    (value : T) (stale : Option T) :
    (Buffer.mk (beforeInput ++ .vacant stale :: afterInput)
      (beforeScratch ++ .live value :: afterScratch)).moveScratch
        beforeScratch.length beforeInput.length =
      some ⟨beforeInput ++ .live value :: afterInput,
        beforeScratch ++ .vacant (some value) :: afterScratch⟩ := by
  simp only [Buffer.moveScratch, get_at_append_head,
    Buffer.scratchTransfer, set_at_append_head]

/-- Exact copy-back layout, including the retained payload of every released
scratch source. Hole payloads are arbitrary and need not be empty. -/
theorem restoreRight_view (beforeInput : List (Cell T)) (holes : List (Option T))
    (beforeScratch afterScratch : List (Cell T)) (todo : List T)
    (sameLength : holes.length = todo.length) :
    restoreRight todo.length (beforeScratch.length + todo.length) beforeInput.length
      ⟨beforeInput ++ holes.map Cell.vacant,
        beforeScratch ++ liveSlots todo.reverse ++ afterScratch⟩ =
      some ⟨beforeInput ++ liveSlots todo,
        beforeScratch ++ releasedSlots todo.reverse ++ afterScratch⟩ := by
  induction todo generalizing beforeInput holes afterScratch with
  | nil =>
      have empty : holes = [] := List.eq_nil_of_length_eq_zero sameLength
      subst holes
      simp only [List.length_nil, restoreRight, liveSlots, releasedSlots,
        List.reverse_nil, List.map_nil, List.append_nil]
  | cons value todo ih =>
      cases holes with
      | nil => simp only [List.length_nil, List.length_cons] at sameLength; omega
      | cons stale holes =>
          have tailLength : holes.length = todo.length := Nat.succ.inj sameLength
          have index : beforeScratch.length + (value :: todo).length - 1 =
              beforeScratch.length + todo.length := by
            simp only [List.length_cons]
            omega
          have moved :
              (Buffer.mk (beforeInput ++ (stale :: holes).map Cell.vacant)
                (beforeScratch ++ liveSlots (value :: todo).reverse ++ afterScratch)).moveScratch
                  (beforeScratch.length + todo.length) beforeInput.length =
                some ⟨(beforeInput ++ [.live value]) ++ holes.map Cell.vacant,
                  beforeScratch ++ liveSlots todo.reverse ++ .vacant (some value) :: afterScratch⟩ := by
            simpa only [liveSlots, List.reverse_cons, List.map_append,
              List.map_cons, List.map_nil, List.length_append, List.length_map,
              List.length_reverse, List.append_assoc, List.cons_append, List.nil_append] using
              moveScratch_view beforeInput (holes.map Cell.vacant)
                (beforeScratch ++ liveSlots todo.reverse) afterScratch value stale
          change
            (match
              (Buffer.mk (beforeInput ++ (stale :: holes).map Cell.vacant)
                (beforeScratch ++ liveSlots (value :: todo).reverse ++ afterScratch)).moveScratch
                  (beforeScratch.length + (value :: todo).length - 1) beforeInput.length with
            | none => none
            | some next => restoreRight todo.length
                (beforeScratch.length + (value :: todo).length - 1)
                (beforeInput.length + 1) next) = _
          rw [index, moved]
          have continued := ih (beforeInput := beforeInput ++ [.live value])
            (holes := holes) (afterScratch := .vacant (some value) :: afterScratch) tailLength
          simpa only [index, liveSlots, releasedSlots, List.reverse_cons, List.map_append,
            List.map_cons, List.map_nil, List.length_append, List.length_cons,
            List.length_nil, List.append_assoc, List.cons_append, List.nil_append] using continued

theorem restoreRight_contract (count sourceEnd destination : Nat)
    (buffer result : Buffer T)
    (accepted : restoreRight count sourceEnd destination buffer = some result) :
    result.input.length = buffer.input.length ∧
      result.scratch.length = buffer.scratch.length ∧ result.owned.Perm buffer.owned := by
  induction count generalizing sourceEnd destination buffer with
  | zero =>
      have equal : buffer = result := Option.some.inj accepted
      subst result
      exact ⟨rfl, rfl, List.Perm.refl _⟩
  | succ count ih =>
      cases moved : buffer.moveScratch (sourceEnd - 1) destination with
      | none => simp only [restoreRight, moved] at accepted; cases accepted
      | some next =>
          have continued : restoreRight count (sourceEnd - 1) (destination + 1) next =
              some result := by simpa only [restoreRight, moved] using accepted
          have rest := ih (sourceEnd - 1) (destination + 1) next continued
          obtain ⟨_project, inputLength, scratchLength, owned, _source, _destination⟩ :=
            Buffer.moveScratch_contract buffer next (sourceEnd - 1) destination moved
          exact ⟨rest.1.trans inputLength, rest.2.1.trans scratchLength,
            rest.2.2.trans owned⟩

private theorem allVacant_map (holes : List (Option T)) :
    RustOwnedBulk.allVacant (holes.map Cell.vacant) = true := by
  induction holes with
  | nil => rfl
  | cons stale holes ih => exact ih

private theorem restorePrefix_view (holes : List (Option T)) (values : List T)
    (afterInput afterScratch : List (Cell T)) (sameLength : holes.length = values.length) :
    RustOwnedBulk.restore
      ⟨holes.map Cell.vacant ++ afterInput, liveSlots values ++ afterScratch⟩
      0 0 values.length =
      some ⟨liveSlots values ++ afterInput, releasedSlots values ++ afterScratch⟩ := by
  let buffer : Buffer T :=
    ⟨holes.map Cell.vacant ++ afterInput, liveSlots values ++ afterScratch⟩
  have inputIndex : values.length = (holes.map Cell.vacant).length := by
    simp only [List.length_map, sameLength]
  have sourceSlice : (buffer.scratch.drop 0).take values.length = liveSlots values := by
    change ((liveSlots values ++ afterScratch).drop 0).take values.length = _
    rw [List.drop_zero, ← liveSlots_length values, List.take_left]
  have destinationSlice : (buffer.input.drop 0).take values.length = holes.map Cell.vacant := by
    change ((holes.map Cell.vacant ++ afterInput).drop 0).take values.length = _
    rw [List.drop_zero, inputIndex, List.take_left]
  have sourceDrop : buffer.scratch.drop (0 + values.length) = afterScratch := by
    change (liveSlots values ++ afterScratch).drop (0 + values.length) = _
    rw [Nat.zero_add, ← liveSlots_length values, List.drop_left]
  have destinationDrop : buffer.input.drop (0 + values.length) = afterInput := by
    change (holes.map Cell.vacant ++ afterInput).drop (0 + values.length) = _
    rw [Nat.zero_add, inputIndex, List.drop_left]
  have admitted : 0 + values.length ≤ buffer.scratch.length ∧
      0 + values.length ≤ buffer.input.length ∧
      RustOwnedBulk.allLive ((buffer.scratch.drop 0).take values.length) = true ∧
      RustOwnedBulk.allVacant ((buffer.input.drop 0).take values.length) = true := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [buffer, List.length_append, liveSlots_length, Nat.zero_add]
      omega
    · simp only [buffer, List.length_append, List.length_map, sameLength, Nat.zero_add]
      omega
    · rw [sourceSlice]
      exact RustOwnedBulk.allLive_map_live values
    · rw [destinationSlice]
      exact allVacant_map holes
  change RustOwnedBulk.restore buffer 0 0 values.length = _
  rw [RustOwnedBulk.restore, if_pos admitted]
  simp only [RustOwnedBulk.restoreTransfer, sourceSlice, sourceDrop,
    destinationDrop, List.take_zero, List.nil_append, liveSlots_release]

def restorePartition (numLeft numRight : Nat) (buffer : Buffer T) : Option (Buffer T) :=
  match RustOwnedBulk.restore buffer 0 0 numLeft with
  | none => none
  | some next => restoreRight numRight (numLeft + numRight) numLeft next

/-- Copy-back restores exact stable output. The final scratch payload retains
the forward left class followed by the reverse right class, with its tail framed. -/
theorem restorePartition_view (done left rightRev : List T) (extra : List (Cell T))
    (sameLength : done.length = left.length + rightRev.length) :
    restorePartition left.length rightRev.length
      ⟨releasedSlots done, liveSlots left ++ liveSlots rightRev ++ extra⟩ =
      some ⟨liveSlots (left ++ rightRev.reverse),
        releasedSlots (left ++ rightRev) ++ extra⟩ := by
  have firstLength : ((done.take left.length).map some).length = left.length := by
    simp only [List.length_map, List.length_take]
    omega
  have restLength : ((done.drop left.length).map some).length = rightRev.reverse.length := by
    simp only [List.length_map, List.length_drop, List.length_reverse]
    omega
  have inputSplit : releasedSlots done =
      ((done.take left.length).map some).map Cell.vacant ++
        releasedSlots (done.drop left.length) := by
    have split := congrArg releasedSlots (List.take_append_drop left.length done).symm
    simpa only [releasedSlots, List.map_append, List.map_map, Function.comp_def] using split
  have first : RustOwnedBulk.restore
      ⟨releasedSlots done, liveSlots left ++ liveSlots rightRev ++ extra⟩
      0 0 left.length =
      some ⟨liveSlots left ++ releasedSlots (done.drop left.length),
        releasedSlots left ++ liveSlots rightRev ++ extra⟩ := by
    rw [inputSplit]
    simpa only [List.append_assoc] using restorePrefix_view
      ((done.take left.length).map some) left (releasedSlots (done.drop left.length))
      (liveSlots rightRev ++ extra) firstLength
  rw [restorePartition, first]
  have second := restoreRight_view (liveSlots left) ((done.drop left.length).map some)
    (releasedSlots left) extra rightRev.reverse restLength
  simpa only [liveSlots_length, releasedSlots_length, List.length_reverse,
    List.reverse_reverse, liveSlots_append, releasedSlots_append,
    releasedSlots, List.map_map, List.map_append, List.length_map, Function.comp_def] using second

theorem restorePartition_contract (numLeft numRight : Nat) (buffer result : Buffer T)
    (accepted : restorePartition numLeft numRight buffer = some result) :
    result.input.length = buffer.input.length ∧
      result.scratch.length = buffer.scratch.length ∧ result.owned.Perm buffer.owned := by
  cases restored : RustOwnedBulk.restore buffer 0 0 numLeft with
  | none => simp only [restorePartition, restored] at accepted; cases accepted
  | some next =>
      have continued : restoreRight numRight (numLeft + numRight) numLeft next =
          some result := by simpa only [restorePartition, restored] using accepted
      have rest := restoreRight_contract numRight (numLeft + numRight) numLeft next result continued
      obtain ⟨_project, inputLength, scratchLength, owned, _payload⟩ :=
        RustOwnedBulk.restore_contract buffer next 0 0 numLeft restored
      exact ⟨rest.1.trans inputLength, rest.2.1.trans scratchLength, rest.2.2.trans owned⟩


/-- Numeric partition state. The comparison list records observations only;
it supplies neither comparator answers nor transferred values. -/
structure State (T : Type u) where
  buffer : Buffer T
  scanned : Nat
  numLeft : Nat
  compared : List T

/-- One source-shaped scratch write. Both classes are written to scratch:
the left class forwards, the right class backwards. -/
def step (whole : Nat) (towardsLeft : Bool) (state : State T) : Option (State T) :=
  let destination :=
    if towardsLeft then state.numLeft else whole - 1 - state.scanned + state.numLeft
  match moveToScratch state.buffer state.scanned destination with
  | none => none
  | some buffer =>
      some ⟨buffer, state.scanned + 1,
        state.numLeft + (if towardsLeft then 1 else 0), state.compared⟩

/-- Scan current live input cells, computing each comparison afresh. The pivot
occurrence is handled separately by the caller through a forced `step`. -/
def scan (decide : T → Bool) (whole : Nat) : Nat → State T → Option (State T)
  | 0, state => some state
  | fuel + 1, state =>
      match state.buffer.input[state.scanned]? with
      | some (.live value) =>
          match step whole (decide value) state with
          | none => none
          | some next =>
              scan decide whole fuel { next with compared := state.compared ++ [value] }
      | _ => none

/-- Concrete cells representing a scan prefix. Released input cells retain
their original payload, and the scratch gap separates the two output classes. -/
def view (done left rightRev remaining : List T) (extra : List (Cell T))
    (compared : List T) : State T :=
  ⟨⟨releasedSlots done ++ liveSlots remaining,
      liveSlots left ++ List.replicate remaining.length (.vacant none) ++
        liveSlots rightRev ++ extra⟩,
    done.length, left.length, compared⟩

/-- The next scan read observes the actual live head of the unscanned suffix. -/
theorem view_read (done left rightRev : List T) (value : T) (tail : List T)
    (extra : List (Cell T)) (compared : List T) :
    (view done left rightRev (value :: tail) extra compared).buffer.input[
      (view done left rightRev (value :: tail) extra compared).scanned]? =
      some (.live value) := by
  simpa [view, liveSlots, releasedSlots] using
    get_at_append_head (releasedSlots done) (Cell.live value) (liveSlots tail)

/-- The two numeric destination formulas execute exactly the corresponding
semantic partition step and consume one vacant scratch cell. -/
theorem step_view (whole : Nat) (towardsLeft : Bool)
    (done left rightRev : List T) (value : T) (tail : List T)
    (extra : List (Cell T)) (compared : List T)
    (_balanced : done.length = left.length + rightRev.length)
    (size : whole = done.length + (value :: tail).length) :
    step whole towardsLeft (view done left rightRev (value :: tail) extra compared) =
      some (view (done ++ [value])
        (if towardsLeft then left ++ [value] else left)
        (if towardsLeft then rightRev else value :: rightRev)
        tail extra compared) := by
  have hs :
      (view done left rightRev (value :: tail) extra compared).buffer.input[done.length]? =
        some (.live value) := view_read done left rightRev value tail extra compared
  have inputWrite :
      (view done left rightRev (value :: tail) extra compared).buffer.input.set
          done.length (.vacant (some value)) =
        releasedSlots (done ++ [value]) ++ liveSlots tail := by
    simpa [view, liveSlots, releasedSlots, List.append_assoc] using
      set_at_append_head (releasedSlots done) (Cell.live value)
        (Cell.vacant (some value)) (liveSlots tail)
  cases towardsLeft with
  | false =>
      have destination : whole - 1 - done.length + left.length = left.length + tail.length := by
        simp only [List.length_cons] at size
        omega
      have scratchShape :
          (view done left rightRev (value :: tail) extra compared).buffer.scratch =
            (liveSlots left ++ List.replicate tail.length (.vacant none)) ++
              .vacant none :: (liveSlots rightRev ++ extra) := by
        simp only [view, List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append, List.cons_append, List.nil_append]
      have hd :
          (view done left rightRev (value :: tail) extra compared).buffer.scratch[
            left.length + tail.length]? = some (.vacant none) := by
        rw [scratchShape]
        simpa [liveSlots] using
          get_at_append_head (liveSlots left ++ List.replicate tail.length (Cell.vacant none))
            (Cell.vacant none) (liveSlots rightRev ++ extra)
      have scratchWrite :
          (view done left rightRev (value :: tail) extra compared).buffer.scratch.set
              (left.length + tail.length) (.live value) =
            liveSlots left ++ List.replicate tail.length (.vacant none) ++
              liveSlots (value :: rightRev) ++ extra := by
        rw [scratchShape]
        simpa [liveSlots, List.append_assoc] using
          set_at_append_head (liveSlots left ++ List.replicate tail.length (Cell.vacant none))
            (Cell.vacant none) (Cell.live value) (liveSlots rightRev ++ extra)
      have moved := moveToScratch_of_cells
        (view done left rightRev (value :: tail) extra compared).buffer
        done.length (left.length + tail.length) value none hs hd
      change
        (match moveToScratch (view done left rightRev (value :: tail) extra compared).buffer
            done.length (whole - 1 - done.length + left.length) with
        | none => none
        | some buffer => some (⟨buffer, done.length + 1, left.length, compared⟩ : State T)) =
          some (view (done ++ [value]) left (value :: rightRev) tail extra compared)
      rw [destination, moved, inputWrite, scratchWrite]
      simp only [view, List.length_append, List.length_singleton]
  | true =>
      have scratchShape :
          (view done left rightRev (value :: tail) extra compared).buffer.scratch =
            liveSlots left ++ .vacant none ::
              (List.replicate tail.length (.vacant none) ++ liveSlots rightRev ++ extra) := by
        simp only [view, List.length_cons, List.replicate_succ, List.cons_append,
          List.append_assoc]
      have hd :
          (view done left rightRev (value :: tail) extra compared).buffer.scratch[
            left.length]? = some (.vacant none) := by
        rw [scratchShape]
        simpa [liveSlots] using
          get_at_append_head (liveSlots left) (Cell.vacant none)
            (List.replicate tail.length (.vacant none) ++ liveSlots rightRev ++ extra)
      have scratchWrite :
          (view done left rightRev (value :: tail) extra compared).buffer.scratch.set
              left.length (.live value) =
            liveSlots (left ++ [value]) ++ List.replicate tail.length (.vacant none) ++
              liveSlots rightRev ++ extra := by
        rw [scratchShape]
        simpa [liveSlots, List.append_assoc] using
          set_at_append_head (liveSlots left) (Cell.vacant none) (Cell.live value)
            (List.replicate tail.length (.vacant none) ++ liveSlots rightRev ++ extra)
      have moved := moveToScratch_of_cells
        (view done left rightRev (value :: tail) extra compared).buffer
        done.length left.length value none hs hd
      change
        (match moveToScratch (view done left rightRev (value :: tail) extra compared).buffer
            done.length left.length with
        | none => none
        | some buffer => some (⟨buffer, done.length + 1, left.length + 1, compared⟩ : State T)) =
          some (view (done ++ [value]) (left ++ [value]) rightRev tail extra compared)
      rw [moved, inputWrite, scratchWrite]
      simp only [view, List.length_append, List.length_singleton]

/-- The complementary filters account for every occurrence exactly once. -/
theorem filter_lengths (decide : T → Bool) (entries : List T) :
    entries.length = (entries.filter decide).length +
      (entries.filter (fun value => !decide value)).length := by
  induction entries with
  | nil => rfl
  | cons value entries ih =>
      cases decision : decide value <;> simp [decision]
      all_goals omega

/-- A complete current-cell scan agrees with both stable semantic classes,
retains the released input payloads, and records the exact comparison order. -/
theorem scan_view (decide : T → Bool) (whole : Nat)
    (done left rightRev entries tail : List T) (extra : List (Cell T))
    (compared : List T)
    (balanced : done.length = left.length + rightRev.length)
    (size : whole = done.length + (entries ++ tail).length) :
    scan decide whole entries.length
        (view done left rightRev (entries ++ tail) extra compared) =
      some (view (done ++ entries) (left ++ entries.filter decide)
        ((entries.filter (fun value => !decide value)).reverse ++ rightRev)
        tail extra (compared ++ entries)) := by
  induction entries generalizing done left rightRev compared with
  | nil => simp [scan]
  | cons value entries ih =>
      have nextSize : whole = (done ++ [value]).length + (entries ++ tail).length := by
        simp only [List.length_append, List.length_cons] at size
        simp only [List.length_append, List.length_singleton]
        omega
      cases decision : decide value with
      | false =>
          have nextBalanced :
              (done ++ [value]).length = left.length + (value :: rightRev).length := by
            calc
              (done ++ [value]).length = done.length + 1 := by
                simp only [List.length_append, List.length_singleton]
              _ = (left.length + rightRev.length) + 1 :=
                congrArg (fun n : Nat => n + 1) balanced
              _ = left.length + (value :: rightRev).length := by
                simp only [List.length_cons, Nat.add_assoc]
          have moved := step_view whole false done left rightRev value (entries ++ tail)
            extra compared balanced size
          change
            (match
              (view done left rightRev (value :: (entries ++ tail)) extra compared).buffer.input[
                (view done left rightRev (value :: (entries ++ tail)) extra compared).scanned]? with
            | some (.live current) =>
                match step whole (decide current)
                    (view done left rightRev (value :: (entries ++ tail)) extra compared) with
                | none => none
                | some next =>
                    scan decide whole entries.length
                      { next with compared := compared ++ [current] }
            | _ => none) = _
          simp only [
            view_read done left rightRev value (entries ++ tail) extra compared,
            decision, moved]
          change scan decide whole entries.length
              (view (done ++ [value]) left (value :: rightRev) (entries ++ tail)
                extra (compared ++ [value])) = _
          have continued := ih (done := done ++ [value]) (left := left)
            (rightRev := value :: rightRev) (compared := compared ++ [value])
            nextBalanced nextSize
          simpa [decision, List.append_assoc] using continued
      | true =>
          have nextBalanced :
              (done ++ [value]).length = (left ++ [value]).length + rightRev.length := by
            calc
              (done ++ [value]).length = done.length + 1 := by
                simp only [List.length_append, List.length_singleton]
              _ = (left.length + rightRev.length) + 1 :=
                congrArg (fun n : Nat => n + 1) balanced
              _ = (left.length + 1) + rightRev.length := Nat.add_right_comm _ _ _
              _ = (left ++ [value]).length + rightRev.length := by
                simp only [List.length_append, List.length_singleton]
          have moved := step_view whole true done left rightRev value (entries ++ tail)
            extra compared balanced size
          change
            (match
              (view done left rightRev (value :: (entries ++ tail)) extra compared).buffer.input[
                (view done left rightRev (value :: (entries ++ tail)) extra compared).scanned]? with
            | some (.live current) =>
                match step whole (decide current)
                    (view done left rightRev (value :: (entries ++ tail)) extra compared) with
                | none => none
                | some next =>
                    scan decide whole entries.length
                      { next with compared := compared ++ [current] }
            | _ => none) = _
          simp only [
            view_read done left rightRev value (entries ++ tail) extra compared,
            decision, moved]
          change scan decide whole entries.length
              (view (done ++ [value]) (left ++ [value]) rightRev (entries ++ tail)
                extra (compared ++ [value])) = _
          have continued := ih (done := done ++ [value]) (left := left ++ [value])
            (rightRev := rightRev) (compared := compared ++ [value])
            nextBalanced nextSize
          simpa [decision, List.append_assoc] using continued


/-- Complete checked copy-back while retaining the observed counts. -/
def finish (state : State T) : Option (State T) :=
  match restorePartition state.numLeft (state.scanned - state.numLeft) state.buffer with
  | none => none
  | some buffer => some { state with buffer := buffer }

/-- Execute one partition on the whole input buffer. The pivot is read once
as a pure comparison value. The two scans read each current live input cell;
the selected pivot occurrence takes its forced step without a comparison. -/
def runOn (less : T → T → Bool) (pivotPos : Nat) (pivotGoesLeft : Bool)
    (buffer : Buffer T) : Option (State T) :=
  let whole := buffer.input.length
  if whole ≤ buffer.scratch.length then
    match buffer.input[pivotPos]? with
    | some (.live pivot) =>
        match scan (fun value => less value pivot) whole pivotPos
            ⟨buffer, 0, 0, []⟩ with
        | none => none
        | some beforePivot =>
            match step whole pivotGoesLeft beforePivot with
            | none => none
            | some withPivot =>
                match scan (fun value => less value pivot) whole
                    (whole - pivotPos - 1) withPivot with
                | none => none
                | some scanned => finish scanned
    | _ => none
  else none

/-- Start with a live whole input and vacant scratch of the supplied capacity. -/
def run (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) : Option (State T) :=
  runOn less pivotPos pivotGoesLeft (Buffer.ofList entries scratchLength)

/-- Exact cell layout after successful partition and copy-back. Scratch keeps
the forward-left/reversed-right payload order, with no live ownership in that
active region. The untouched suffix is retained verbatim. -/
def resultView (partition : RustStablePartition.Result T)
    (extra : List (Cell T)) : State T :=
  ⟨⟨liveSlots partition.output,
      releasedSlots (partition.left ++ partition.rightScratchRev) ++ extra⟩,
    partition.scanned, partition.numLeft, partition.compared⟩

/-- A completed scan has no remaining input owners. Checked copy-back fills
the whole input while retaining scratch payload in its original physical order. -/
theorem finish_view (done left rightRev : List T) (extra : List (Cell T))
    (compared : List T) (balanced : done.length = left.length + rightRev.length) :
    finish (view done left rightRev [] extra compared) =
      some ⟨⟨liveSlots (left ++ rightRev.reverse),
        releasedSlots (left ++ rightRev) ++ extra⟩,
        done.length, left.length, compared⟩ := by
  have rightCount : done.length - left.length = rightRev.length := by omega
  simpa only [finish, view, liveSlots, List.map_nil, List.append_nil,
    List.length_nil, List.replicate_zero, List.nil_append, rightCount] using
    congrArg
      (fun restored : Option (Buffer T) =>
        match restored with
        | none => none
        | some buffer =>
            some (⟨buffer, done.length, left.length, compared⟩ : State T))
      (restorePartition_view done left rightRev extra balanced)

/-- Whole-input execution corresponds exactly to the accepted semantic
partition, with an arbitrary untouched scratch suffix. No successful-run or
trace-validity premise is assumed. -/
theorem runOn_view (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) (extra : List (Cell T)) :
    let entries := front ++ pivot :: back
    runOn less front.length pivotGoesLeft
        ⟨liveSlots entries, List.replicate entries.length (.vacant none) ++ extra⟩ =
      some (resultView (RustStablePartition.partition less pivot pivotGoesLeft front back)
        extra) := by
  dsimp only
  let entries := front ++ pivot :: back
  let whole := entries.length
  let decide := fun value => less value pivot
  let leftFront := front.filter decide
  let rightFront := (front.filter (fun value => !decide value)).reverse
  let leftPivot := if pivotGoesLeft then leftFront ++ [pivot] else leftFront
  let rightPivot := if pivotGoesLeft then rightFront else pivot :: rightFront
  let leftFinal := leftPivot ++ back.filter decide
  let rightFinal := (back.filter (fun value => !decide value)).reverse ++ rightPivot
  have frontBalance : front.length = leftFront.length + rightFront.length := by
    simpa only [leftFront, rightFront, List.length_reverse] using filter_lengths decide front
  have pivotBalance : (front ++ [pivot]).length = leftPivot.length + rightPivot.length := by
    cases pivotGoesLeft with
    | false =>
        change (front ++ [pivot]).length =
          leftFront.length + (pivot :: rightFront).length
        calc
          (front ++ [pivot]).length = front.length + 1 := by
            simp only [List.length_append, List.length_singleton]
          _ = (leftFront.length + rightFront.length) + 1 :=
            congrArg (fun n : Nat => n + 1) frontBalance
          _ = leftFront.length + (pivot :: rightFront).length := by
            simp only [List.length_cons, Nat.add_assoc]
    | true =>
        change (front ++ [pivot]).length =
          (leftFront ++ [pivot]).length + rightFront.length
        calc
          (front ++ [pivot]).length = front.length + 1 := by
            simp only [List.length_append, List.length_singleton]
          _ = (leftFront.length + rightFront.length) + 1 :=
            congrArg (fun n : Nat => n + 1) frontBalance
          _ = (leftFront.length + 1) + rightFront.length :=
            Nat.add_right_comm _ _ _
          _ = (leftFront ++ [pivot]).length + rightFront.length := by
            simp only [List.length_append, List.length_singleton]
  have finalBalance : ((front ++ [pivot]) ++ back).length =
      leftFinal.length + rightFinal.length := by
    have backBalance := filter_lengths decide back
    simp only [leftFinal, rightFinal, List.length_append, List.length_reverse]
    simp only [List.length_append] at pivotBalance
    omega
  have initialScan :
      scan decide whole front.length
          (view [] [] [] (front ++ pivot :: back) extra []) =
        some (view front leftFront rightFront (pivot :: back) extra front) := by
    simpa only [List.nil_append, List.append_nil] using
      scan_view decide whole [] [] [] front (pivot :: back) extra [] rfl
        (by simp only [List.length_nil, Nat.zero_add]; rfl)
  have pivotStep :
      step whole pivotGoesLeft
          (view front leftFront rightFront (pivot :: back) extra front) =
        some (view (front ++ [pivot]) leftPivot rightPivot back extra front) :=
    step_view whole pivotGoesLeft front leftFront rightFront pivot back extra front
      frontBalance (by simp [whole, entries])
  have lastScan :
      scan decide whole back.length
          (view (front ++ [pivot]) leftPivot rightPivot back extra front) =
        some (view ((front ++ [pivot]) ++ back) leftFinal rightFinal [] extra
          (front ++ back)) := by
    have size : whole = (front ++ [pivot]).length + (back ++ []).length := by
      simp only [whole, entries, List.length_append, List.length_cons,
        List.length_singleton, List.length_nil]
      omega
    simpa only [List.append_nil] using
      scan_view decide whole (front ++ [pivot]) leftPivot rightPivot back [] extra front
        pivotBalance size
  have finished := finish_view ((front ++ [pivot]) ++ back) leftFinal rightFinal
    extra (front ++ back) finalBalance
  have observed : (liveSlots entries)[front.length]? = some (.live pivot) := by
    simp only [entries, liveSlots, List.map_append, List.map_cons]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero]
  have space : (liveSlots entries).length ≤
      (List.replicate entries.length (Cell.vacant (T := T) none) ++ extra).length := by
    simp only [liveSlots, List.length_map, List.length_append, List.length_replicate]
    omega
  have remaining : whole - front.length - 1 = back.length := by
    simp only [whole, entries, List.length_append, List.length_cons]
    omega
  have initial :
      (⟨⟨liveSlots entries, List.replicate entries.length (.vacant none) ++ extra⟩,
        0, 0, []⟩ : State T) = view [] [] [] entries extra [] := by
    simp [view, liveSlots, releasedSlots]
  change runOn less front.length pivotGoesLeft
      ⟨liveSlots entries, List.replicate entries.length (.vacant none) ++ extra⟩ = _
  unfold runOn
  dsimp only
  rw [if_pos space, observed]
  simp only [liveSlots_length]
  change (match scan decide whole front.length
      ⟨⟨liveSlots entries, List.replicate entries.length (.vacant none) ++ extra⟩,
        0, 0, []⟩ with
    | none => none
    | some beforePivot =>
        match step whole pivotGoesLeft beforePivot with
        | none => none
        | some withPivot =>
            match scan decide whole (whole - front.length - 1) withPivot with
            | none => none
            | some scanned => finish scanned) = _
  let afterBack : Option (State T) → Option (State T) :=
    fun result =>
      match result with
      | none => none
      | some scanned => finish scanned
  let afterPivot : Option (State T) → Option (State T) :=
    fun result =>
      match result with
      | none => none
      | some withPivot =>
          afterBack (scan decide whole (whole - front.length - 1) withPivot)
  let afterFront : Option (State T) → Option (State T) :=
    fun result =>
      match result with
      | none => none
      | some beforePivot =>
          afterPivot (step whole pivotGoesLeft beforePivot)
  have initialized :=
    (congrArg (scan decide whole front.length) initial).trans initialScan
  have tailScanned :=
    (congrArg
      (fun count : Nat =>
        scan decide whole count
          (view (front ++ [pivot]) leftPivot rightPivot back extra front))
      remaining).trans lastScan
  have tailFinished :=
    (congrArg afterBack tailScanned).trans finished
  have pivotFinished :=
    (congrArg afterPivot pivotStep).trans tailFinished
  have allFinished :=
    (congrArg afterFront initialized).trans pivotFinished
  refine allFinished.trans ?_
  apply congrArg some
  have semanticLeft :
      (RustStablePartition.partition less pivot pivotGoesLeft front back).left = leftFinal := by
    rw [RustStablePartition.partition_left]
    cases pivotGoesLeft <;>
      simp [leftFinal, leftPivot, leftFront, decide, List.append_assoc]
  have semanticRightRev :
      (RustStablePartition.partition less pivot pivotGoesLeft front back).rightScratchRev =
        rightFinal := by
    cases pivotGoesLeft <;>
      simp [RustStablePartition.partition, RustStablePartition.scan_rightRev,
        RustStablePartition.step, RustStablePartition.initial,
        rightFinal, rightPivot, rightFront, decide, List.append_assoc]
  have semanticOutput :
      (RustStablePartition.partition less pivot pivotGoesLeft front back).output =
        leftFinal ++ rightFinal.reverse := by
    calc
      (RustStablePartition.partition less pivot pivotGoesLeft front back).output =
          (RustStablePartition.partition less pivot pivotGoesLeft front back).left ++
            (RustStablePartition.partition less pivot pivotGoesLeft front back).rightScratchRev.reverse := rfl
      _ = leftFinal ++ rightFinal.reverse :=
        congrArg₂ List.append semanticLeft (congrArg List.reverse semanticRightRev)
  simp only [resultView, semanticOutput, semanticLeft, semanticRightRev,
    RustStablePartition.partition_scanned,
    RustStablePartition.partition_numLeft_eq_left_length,
    RustStablePartition.partition_compared, List.length_append, List.length_singleton]

/-- Initial vacant scratch supplies every checked destination; the suffix
beyond the active partition is preserved exactly. -/
theorem run_represented (less : T → T → Bool) (scratchLength : Nat)
    (pivotGoesLeft : Bool) (front : List T) (pivot : T) (back : List T)
    (space : (front ++ pivot :: back).length ≤ scratchLength) :
    run less scratchLength front.length pivotGoesLeft (front ++ pivot :: back) =
      some (resultView (RustStablePartition.partition less pivot pivotGoesLeft front back)
        (List.replicate (scratchLength - (front ++ pivot :: back).length) (.vacant none))) := by
  have capacity : (front ++ pivot :: back).length +
      (scratchLength - (front ++ pivot :: back).length) = scratchLength := by omega
  have scratch : List.replicate scratchLength (Cell.vacant (T := T) none) =
      List.replicate (front ++ pivot :: back).length (.vacant none) ++
        List.replicate (scratchLength - (front ++ pivot :: back).length) (.vacant none) := by
    rw [← List.replicate_add, capacity]
  change runOn less front.length pivotGoesLeft
      ⟨liveSlots (front ++ pivot :: back), List.replicate scratchLength (.vacant none)⟩ = _
  rw [scratch]
  exact runOn_view less pivot pivotGoesLeft front back _

/-- Exact success under just the full-scratch and selected-pivot premises. -/
theorem run_valid (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (pivot : T)
    (space : entries.length ≤ scratchLength)
    (selected : entries[pivotPos]? = some pivot) :
    run less scratchLength pivotPos pivotGoesLeft entries =
      some (resultView (RustStablePartition.partition less pivot pivotGoesLeft
        (entries.take pivotPos) (entries.drop (pivotPos + 1)))
        (List.replicate (scratchLength - entries.length) (.vacant none))) := by
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp selected
  have split : entries = entries.take pivotPos ++ pivot :: entries.drop (pivotPos + 1) := by
    calc
      entries = entries.take pivotPos ++ entries.drop pivotPos :=
        (List.take_append_drop pivotPos entries).symm
      _ = _ := by rw [List.drop_eq_getElem_cons bound, value]
  have frontLength : (entries.take pivotPos).length = pivotPos := by
    simp only [List.length_take]
    omega
  have space' : (entries.take pivotPos ++ pivot :: entries.drop (pivotPos + 1)).length ≤
      scratchLength := by
    rw [← split]
    exact space
  have accepted := run_represented less scratchLength pivotGoesLeft
    (entries.take pivotPos) pivot (entries.drop (pivotPos + 1)) space'
  rw [frontLength, ← split] at accepted
  exact accepted

theorem run_short_scratch (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (short : scratchLength < entries.length) :
    run less scratchLength pivotPos pivotGoesLeft entries = none := by
  have refused : ¬ entries.length ≤ scratchLength := by omega
  simp [run, runOn, Buffer.ofList, refused]

theorem run_missing_pivot (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (space : entries.length ≤ scratchLength)
    (missing : entries[pivotPos]? = none) :
    run less scratchLength pivotPos pivotGoesLeft entries = none := by
  simp [run, runOn, Buffer.ofList, space, List.getElem?_map, missing]

/-- Released payload contributes no live owners. -/
theorem project_releasedSlots (values : List T) :
    projectSlots (releasedSlots values) = List.replicate values.length none := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      change none :: projectSlots (releasedSlots values) =
        none :: List.replicate values.length none
      rw [ih]

/-- The two physical scratch classes together cover exactly the input. -/
theorem partition_storage_length (less : T → T → Bool) (pivot : T)
    (pivotGoesLeft : Bool) (front back : List T) :
    ((RustStablePartition.partition less pivot pivotGoesLeft front back).left ++
      (RustStablePartition.partition less pivot pivotGoesLeft front back).rightScratchRev).length =
      (front ++ pivot :: back).length := by
  have length := (RustQuickSortRecursiveEval.partition_output_perm_represented
    less pivot pivotGoesLeft front back).length_eq
  rw [RustStablePartition.partition_right_scratch]
  simpa only [RustStablePartition.partition_output, List.length_append,
    List.length_reverse, RustQuickSortControl.represented] using length

/-- The checked result has exact semantic output and observations, fixed
capacities, vacant scratch ownership, an unchanged scratch suffix, and
conservation of all input occurrences. -/
theorem run_contract (less : T → T → Bool) (scratchLength pivotPos : Nat)
    (pivotGoesLeft : Bool) (entries : List T) (pivot : T)
    (space : entries.length ≤ scratchLength)
    (selected : entries[pivotPos]? = some pivot) :
    let semantic := RustStablePartition.partition less pivot pivotGoesLeft
      (entries.take pivotPos) (entries.drop (pivotPos + 1))
    ∃ result,
      run less scratchLength pivotPos pivotGoesLeft entries = some result ∧
      result.buffer.input = liveSlots semantic.output ∧
      result.numLeft = semantic.numLeft ∧
      result.scanned = entries.length ∧
      result.compared = entries.take pivotPos ++ entries.drop (pivotPos + 1) ∧
      result.buffer.input.length = entries.length ∧
      result.buffer.scratch.length = scratchLength ∧
      projectSlots result.buffer.scratch = List.replicate scratchLength none ∧
      result.buffer.scratch.drop entries.length =
        List.replicate (scratchLength - entries.length) (.vacant none) ∧
      result.buffer.owned.Perm entries := by
  dsimp only
  let front := entries.take pivotPos
  let back := entries.drop (pivotPos + 1)
  let semantic := RustStablePartition.partition less pivot pivotGoesLeft front back
  let extra : List (Cell T) := List.replicate (scratchLength - entries.length) (.vacant none)
  let result := resultView semantic extra
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp selected
  have split : front ++ pivot :: back = entries := by
    dsimp only [front, back]
    calc
      entries.take pivotPos ++ pivot :: entries.drop (pivotPos + 1) =
          entries.take pivotPos ++ entries.drop pivotPos := by
        rw [List.drop_eq_getElem_cons bound, value]
      _ = entries := List.take_append_drop pivotPos entries
  have perm : semantic.output.Perm entries := by
    have accepted := RustQuickSortRecursiveEval.partition_output_perm_represented
      less pivot pivotGoesLeft front back
    change semantic.output.Perm (front ++ pivot :: back) at accepted
    rw [split] at accepted
    exact accepted
  have storageLength : (semantic.left ++ semantic.rightScratchRev).length = entries.length := by
    have accepted := partition_storage_length less pivot pivotGoesLeft front back
    rw [split] at accepted
    exact accepted
  have slots : projectSlots result.buffer.scratch = List.replicate scratchLength none := by
    change projectSlots (releasedSlots (semantic.left ++ semantic.rightScratchRev) ++ extra) = _
    rw [RustOwnedBulk.projectSlots_append, project_releasedSlots, storageLength]
    simp only [extra, projectSlots, List.map_replicate, Cell.owned]
    rw [← List.replicate_add]
    congr 1
    omega
  have projected : result.buffer.project = RustMergeSlots.Buffer.ofList semantic.output scratchLength := by
    change (⟨projectSlots (liveSlots semantic.output), projectSlots result.buffer.scratch⟩ :
      RustMergeSlots.Buffer T) = _
    rw [slots]
    change (⟨projectSlots (semantic.output.map Cell.live), List.replicate scratchLength none⟩ :
      RustMergeSlots.Buffer T) = _
    rw [RustOwnedBulk.projectSlots_map_live]
    rfl
  have owned : result.buffer.owned = semantic.output := by
    change result.buffer.project.owned = semantic.output
    rw [projected]
    exact RustMergeSlots.Buffer.ofList_owned semantic.output scratchLength
  refine ⟨result, run_valid less scratchLength pivotPos pivotGoesLeft entries pivot space selected,
    rfl, rfl, ?_, rfl, ?_, ?_, slots, ?_, ?_⟩
  · change semantic.scanned = entries.length
    rw [RustStablePartition.partition_scanned]
    have length := congrArg List.length split
    simp only [List.length_append, List.length_cons] at length
    omega
  · change (liveSlots semantic.output).length = entries.length
    simpa only [liveSlots, List.length_map] using perm.length_eq
  · change (releasedSlots (semantic.left ++ semantic.rightScratchRev) ++ extra).length =
      scratchLength
    rw [List.length_append, releasedSlots_length, storageLength]
    simp only [extra, List.length_replicate]
    omega
  · change (releasedSlots (semantic.left ++ semantic.rightScratchRev) ++ extra).drop
      entries.length = extra
    have prefixLength : (releasedSlots (semantic.left ++ semantic.rightScratchRev)).length =
        entries.length := by
      simpa only [releasedSlots, List.length_map] using storageLength
    rw [← prefixLength, List.drop_append_length]
  · rw [owned]
    exact perm

universe v
variable {K : Type v} [LinearOrder K]

/-- Ordinary partition preserves each equal-key occurrence subsequence in
the actual live output. A partition is not claimed to be fully sorted. -/
theorem ordinary_key_subsequence (key : T → K) (wanted : K) (scratchLength : Nat)
    (front : List T) (pivot : T) (back : List T)
    (space : (front ++ pivot :: back).length ≤ scratchLength) :
    ∃ result,
      run (RustInsertionSort.keyLess key) scratchLength front.length false
        (front ++ pivot :: back) = some result ∧
      result.buffer.input = liveSlots
        (RustStablePartition.partition (RustInsertionSort.keyLess key) pivot false front back).output ∧
      (result.buffer.input.filterMap Cell.owned).filter (fun x => decide (key x = wanted)) =
        (front ++ pivot :: back).filter (fun x => decide (key x = wanted)) := by
  refine ⟨resultView (RustStablePartition.partition (RustInsertionSort.keyLess key)
    pivot false front back) (List.replicate
      (scratchLength - (front ++ pivot :: back).length) (.vacant none)),
    run_represented _ scratchLength false front pivot back space, rfl, ?_⟩
  simpa [resultView, liveSlots, List.filterMap_map, Function.comp_def,
    Cell.owned, RustQuickSortControl.represented] using
    RustQuickSortRecursiveStable.ordinary_partition_output_filter_key key wanted pivot front back

/-- The source equal-class comparator and forced-left pivot preserve the
same exact equal-key subsequences in checked live output. -/
theorem equal_key_subsequence (key : T → K) (wanted : K) (scratchLength : Nat)
    (front : List T) (pivot : T) (back : List T)
    (space : (front ++ pivot :: back).length ≤ scratchLength) :
    ∃ result,
      run (RustQuickSortControl.equalLess (RustInsertionSort.keyLess key))
        scratchLength front.length true (front ++ pivot :: back) = some result ∧
      result.buffer.input = liveSlots (RustStablePartition.partition
        (RustQuickSortControl.equalLess (RustInsertionSort.keyLess key)) pivot true front back).output ∧
      (result.buffer.input.filterMap Cell.owned).filter (fun x => decide (key x = wanted)) =
        (front ++ pivot :: back).filter (fun x => decide (key x = wanted)) := by
  refine ⟨resultView (RustStablePartition.partition
    (RustQuickSortControl.equalLess (RustInsertionSort.keyLess key)) pivot true front back)
    (List.replicate (scratchLength - (front ++ pivot :: back).length) (.vacant none)),
    run_represented _ scratchLength true front pivot back space, rfl, ?_⟩
  simpa [resultView, liveSlots, List.filterMap_map, Function.comp_def,
    Cell.owned, RustQuickSortControl.represented] using
    RustQuickSortRecursiveStable.equal_partition_output_filter_key key wanted pivot front back

end RegexRel.RustOwnedPartition
