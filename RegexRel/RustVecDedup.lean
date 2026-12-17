module

public import RegexRel.RustNormalization
public import RegexRel.RustVecDedupSlots

@[expose] public section

/-!
# Successful logical vector deduplication

This model follows Rust 1.99.1 `Vec::dedup_by`: scan for the first duplicate,
then compact a positive gap with separate read and write cursors. The callback
is pure and is called with the later element first. No equivalence-relation
assumption is made. Slots describe logical ownership, not physical bytes.
Pointer provenance, zero-sized layouts, destructors, allocation and panic
unwinding are outside this normal-return model.
-/

namespace RegexRel.RustVecDedup

universe u
variable {T : Type u}

/-- Events record source-level logical operations, not machine instructions. -/
inductive Event (T : Type u) where
  | compare (currentIndex previousIndex : Nat) (current previous : T) (result : Bool)
  | startGap (read write : Nat)
  | discard (index : Nat)
  | move (read write : Nat)
  | setLength (length : Nat)

namespace Event

def InBounds (n : Nat) : Event T → Prop
  | .compare current previous _ _ _ => previous < current ∧ current < n
  | .startGap read write => 0 < write ∧ write < read ∧ read ≤ n
  | .discard index => index < n
  | .move read write => write < read ∧ read < n
  | .setLength length => length ≤ n

def isComparison : Event T → Bool
  | .compare _ _ _ _ _ => true
  | _ => false

end Event

structure Result (T : Type u) where
  kept : List T
  holes : Nat
  events : List (Event T)

namespace Result

def prepend (events : List (Event T)) (result : Result T) : Result T :=
  { result with events := events ++ result.events }

def slots (result : Result T) : List (Option T) :=
  result.kept.map some ++ List.replicate result.holes none

def comparisons (result : Result T) : Nat := result.events.countP Event.isComparison

end Result

/-- Compact only after a duplicate has created a positive gap. -/
def compact (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) : List T → Result T
  | [] => ⟨before ++ [previous], extraHoles + 1, [.setLength (before.length + 1)]⟩
  | current :: rest =>
      let state : GapState T := ⟨before, previous, extraHoles, current :: rest⟩
      if same current previous then
        Result.prepend [.compare state.read (state.write - 1) current previous true,
          .discard state.read]
          (compact same before previous (extraHoles + 1) rest)
      else
        Result.prepend [.compare state.read (state.write - 1) current previous false,
          .move state.read state.write]
          (compact same (before ++ [previous]) current extraHoles rest)

/-- Search has no writes until the first duplicate; its comparison predecessor
is adjacent because every preceding element has been retained. -/
def scan (same : T → T → Bool) (before : List T) (previous : T) : List T → Result T
  | [] => ⟨before ++ [previous], 0, []⟩
  | current :: rest =>
      let index := before.length + 1
      if same current previous then
        Result.prepend [.compare index (index - 1) current previous true,
          .startGap (index + 1) index, .discard index]
          (compact same before previous 0 rest)
      else
        Result.prepend [.compare index (index - 1) current previous false]
          (scan same (before ++ [previous]) current rest)

def execute (same : T → T → Bool) : List T → Result T
  | [] => ⟨[], 0, []⟩
  | previous :: rest => scan same [] previous rest

def run (same : T → T → Bool) (entries : List T) : List T :=
  (execute same entries).kept

/-- The retained prefix is independent of the physical gap size. -/
theorem compact_kept (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) (unread : List T) :
    (compact same before previous extraHoles unread).kept =
      before ++ previous :: RustNormalization.dedupTail same previous unread := by
  induction unread generalizing before previous extraHoles with
  | nil => simp [compact, RustNormalization.dedupTail]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simpa only [compact, h, ite_true, Result.prepend,
          RustNormalization.dedupTail] using ih before previous (extraHoles + 1)
      · simpa only [compact, h, Bool.false_eq_true, ite_false, Result.prepend,
          RustNormalization.dedupTail, List.append_assoc, List.singleton_append]
          using ih (before ++ [previous]) current extraHoles

theorem scan_kept (same : T → T → Bool) (before : List T) (previous : T)
    (unread : List T) :
    (scan same before previous unread).kept =
      before ++ previous :: RustNormalization.dedupTail same previous unread := by
  induction unread generalizing before previous with
  | nil => simp [scan, RustNormalization.dedupTail]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [scan, h, ite_true, Result.prepend, compact_kept,
          RustNormalization.dedupTail]
      · simpa only [scan, h, Bool.false_eq_true, ite_false, Result.prepend,
          RustNormalization.dedupTail, List.append_assoc, List.singleton_append]
          using ih (before ++ [previous]) current

/-- Exact agreement for every pure Boolean callback; symmetry and transitivity
are not required. The first argument of every comparison is the later value. -/
theorem run_eq_dedupAdjacent (same : T → T → Bool) (entries : List T) :
    run same entries = RustNormalization.dedupAdjacent same entries := by
  cases entries <;> simp [run, execute, scan_kept, RustNormalization.dedupAdjacent]

theorem compact_balance (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) (unread : List T) :
    (compact same before previous extraHoles unread).kept.length +
      (compact same before previous extraHoles unread).holes =
      before.length + 1 + (extraHoles + 1) + unread.length := by
  induction unread generalizing before previous extraHoles with
  | nil => simp [compact]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [compact, h, ite_true, Result.prepend, List.length_cons]
        have hi := ih before previous (extraHoles + 1)
        omega
      · simp only [compact, h, Bool.false_eq_true, ite_false, Result.prepend, List.length_cons]
        have hi := ih (before ++ [previous]) current extraHoles
        simp only [List.length_append, List.length_singleton] at hi
        omega

theorem scan_balance (same : T → T → Bool) (before : List T) (previous : T)
    (unread : List T) :
    (scan same before previous unread).kept.length +
      (scan same before previous unread).holes = before.length + 1 + unread.length := by
  induction unread generalizing before previous with
  | nil => simp [scan]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [scan, h, ite_true, Result.prepend, List.length_cons]
        have hi := compact_balance same before previous 0 rest
        omega
      · simp only [scan, h, Bool.false_eq_true, ite_false, Result.prepend, List.length_cons]
        have hi := ih (before ++ [previous]) current
        simp only [List.length_append, List.length_singleton] at hi
        omega

/-- Retained values and logically dead slots account for the entire old buffer. -/
theorem execute_balance (same : T → T → Bool) (entries : List T) :
    (execute same entries).kept.length + (execute same entries).holes = entries.length := by
  cases entries with
  | nil => rfl
  | cons head tail =>
      simpa only [execute, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_comm]
        using scan_balance same [] head tail

theorem execute_slots_length (same : T → T → Bool) (entries : List T) :
    (execute same entries).slots.length = entries.length := by
  simpa only [Result.slots, List.length_append, List.length_map, List.length_replicate]
    using execute_balance same entries

/-- The final `set_len(write)` exposes precisely the initialized retained prefix. -/
theorem truncate_slots (result : Result T) :
    result.slots.take result.kept.length = result.kept.map some := by
  simp [Result.slots]

theorem compact_comparisons (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) (unread : List T) :
    (compact same before previous extraHoles unread).events.countP Event.isComparison =
      unread.length := by
  induction unread generalizing before previous extraHoles with
  | nil => simp [compact, Event.isComparison]
  | cons current rest ih =>
      by_cases h : same current previous = true <;>
        simp [compact, h, Result.prepend, Event.isComparison, List.countP_cons, ih]

theorem scan_comparisons (same : T → T → Bool) (before : List T) (previous : T)
    (unread : List T) :
    (scan same before previous unread).events.countP Event.isComparison = unread.length := by
  induction unread generalizing before previous with
  | nil => simp [scan]
  | cons current rest ih =>
      by_cases h : same current previous = true <;>
        simp [scan, h, Result.prepend, Event.isComparison, List.countP_cons,
          compact_comparisons, ih]

/-- The first-duplicate comparison occurs once, and every later input is read once. -/
theorem execute_comparisons (same : T → T → Bool) (entries : List T) :
    (execute same entries).comparisons = entries.length - 1 := by
  cases entries <;> simp [Result.comparisons, execute, scan_comparisons]

theorem prepend_events_inBounds (n : Nat) (leading : List (Event T)) (result : Result T)
    (hp : ∀ event ∈ leading, event.InBounds n)
    (hr : ∀ event ∈ result.events, event.InBounds n) :
    ∀ event ∈ (Result.prepend leading result).events, event.InBounds n := by
  intro event he
  rcases List.mem_append.mp he with he | he
  · exact hp event he
  · exact hr event he

/-- Every comparison, logical drop/move, and final truncation is in bounds. -/
theorem compact_events_inBounds (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) (unread : List T) :
    ∀ event ∈ (compact same before previous extraHoles unread).events,
      event.InBounds (before.length + 1 + (extraHoles + 1) + unread.length) := by
  induction unread generalizing before previous extraHoles with
  | nil =>
      simp only [compact, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        Event.InBounds, List.length_nil]
      omega
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [compact, h, ite_true]
        apply prepend_events_inBounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            Event.InBounds, GapState.read, GapState.write, List.length_cons]
          omega
        · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using ih before previous (extraHoles + 1)
      · simp only [compact, h, Bool.false_eq_true, ite_false]
        apply prepend_events_inBounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            Event.InBounds, GapState.read, GapState.write, List.length_cons]
          omega
        · simpa only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, Nat.add_zero,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using ih (before ++ [previous]) current extraHoles

theorem scan_events_inBounds (same : T → T → Bool) (before : List T) (previous : T)
    (unread : List T) :
    ∀ event ∈ (scan same before previous unread).events,
      event.InBounds (before.length + 1 + unread.length) := by
  induction unread generalizing before previous with
  | nil => simp [scan]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [scan, h, ite_true]
        apply prepend_events_inBounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            Event.InBounds, List.length_cons]
          omega
        · simpa only [List.length_cons, Nat.zero_add, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using compact_events_inBounds same before previous 0 rest
      · simp only [scan, h, Bool.false_eq_true, ite_false]
        apply prepend_events_inBounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq,
            Event.InBounds, List.length_cons]
          omega
        · simpa only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, Nat.add_zero,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using ih (before ++ [previous]) current

theorem execute_events_inBounds (same : T → T → Bool) (entries : List T) :
    ∀ event ∈ (execute same entries).events, event.InBounds entries.length := by
  cases entries with
  | nil => simp [execute]
  | cons head tail =>
      simpa only [execute, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_comm]
        using scan_events_inBounds same [] head tail

/-- Run the compaction loop from an explicit cursor/slot state. -/
def compactState (same : T → T → Bool) (s : GapState T) : Result T :=
  compact same s.before s.previous s.extraHoles s.unread

theorem compactState_discard (same : T → T → Bool) (s : GapState T)
    (current : T) (rest : List T) (hu : s.unread = current :: rest)
    (h : same current s.previous = true) :
    compactState same s =
      Result.prepend [.compare s.read (s.write - 1) current s.previous true,
        .discard s.read] (compactState same s.discard) := by
  rcases s with ⟨before, previous, extraHoles, unread⟩
  simp only at hu h
  subst unread
  simp only [compactState, compact, h, ite_true, GapState.discard, List.tail_cons]

theorem compactState_retain (same : T → T → Bool) (s : GapState T)
    (current : T) (rest : List T) (hu : s.unread = current :: rest)
    (h : same current s.previous = false) :
    compactState same s =
      Result.prepend [.compare s.read (s.write - 1) current s.previous false,
        .move s.read s.write] (compactState same (s.retain current)) := by
  rcases s with ⟨before, previous, extraHoles, unread⟩
  simp only at hu h
  subst unread
  simp only [compactState, compact, h, Bool.false_eq_true, ite_false,
    GapState.retain, GapState.kept, List.tail_cons]

theorem compact_holes_pos (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) (unread : List T) :
    0 < (compact same before previous extraHoles unread).holes := by
  induction unread generalizing before previous extraHoles with
  | nil => simp [compact]
  | cons current rest ih =>
      by_cases h : same current previous = true <;>
        simp only [compact, h, Bool.false_eq_true, ite_true, ite_false, Result.prepend] <;>
        apply ih

/-- If search creates no gap, it returns the original values and performs only
comparisons: no drop, move, guard setup or length update occurs. -/
theorem scan_zero_holes (same : T → T → Bool) (before : List T) (previous : T)
    (unread : List T) (hzero : (scan same before previous unread).holes = 0) :
    (scan same before previous unread).kept = before ++ previous :: unread ∧
      ∀ event ∈ (scan same before previous unread).events, event.isComparison = true := by
  induction unread generalizing before previous with
  | nil => simp [scan]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [scan, h, ite_true, Result.prepend] at hzero
        have hp := compact_holes_pos same before previous 0 rest
        omega
      · simp only [scan, h, Bool.false_eq_true, ite_false, Result.prepend] at hzero ⊢
        obtain ⟨hk, he⟩ := ih (before ++ [previous]) current hzero
        constructor
        · simpa only [List.append_assoc, List.singleton_append] using hk
        · intro event hm
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hm
          rcases hm with rfl | hm
          · rfl
          · exact he event hm

theorem execute_zero_holes (same : T → T → Bool) (entries : List T)
    (hzero : (execute same entries).holes = 0) :
    run same entries = entries ∧
      ∀ event ∈ (execute same entries).events, event.isComparison = true := by
  cases entries with
  | nil => simp [run, execute]
  | cons previous rest =>
      simpa only [run, execute, List.nil_append] using
        scan_zero_holes same [] previous rest hzero

theorem run_length_le (same : T → T → Bool) (entries : List T) :
    (run same entries).length ≤ entries.length := by
  have h := execute_balance same entries
  unfold run
  omega

theorem holes_eq_removed_length (same : T → T → Bool) (entries : List T) :
    (execute same entries).holes = entries.length - (run same entries).length := by
  have h := execute_balance same entries
  unfold run
  omega

namespace Event

/-- Execute the indexed logical ownership update recorded by an event.
Comparisons and guard setup do not alter slots. `setLength` is replayed later
by taking the final live prefix, so this buffer retains its original capacity. -/
def updateSlots (event : Event T) (slots : List (Option T)) : List (Option T) :=
  match event with
  | .discard index => slots.set index none
  | .move read write => (slots.set read none).set write (slots[read]?.join)
  | _ => slots

end Event

/-- Replay concrete drop/move indices without consulting the deduplication
specification or the retained-list accumulator. -/
def replaySlots : List (Event T) → List (Option T) → List (Option T)
  | [], slots => slots
  | event :: events, slots => replaySlots events (event.updateSlots slots)

theorem discard_updateSlots (s : GapState T) (current : T) (rest : List T)
    (h : s.unread = current :: rest) :
    Event.updateSlots (.discard s.read) s.slots = s.discard.slots :=
  (GapState.discard_slots s current rest h).symm

theorem move_updateSlots (s : GapState T) (current : T) (rest : List T)
    (h : s.unread = current :: rest) :
    Event.updateSlots (.move s.read s.write) s.slots = (s.retain current).slots := by
  change (s.slots.set s.read none).set s.write (s.slots[s.read]?.join) =
    (s.retain current).slots
  rw [GapState.slots_current s current rest h]
  exact (GapState.retain_slots s current rest h).symm

/-- The first duplicate creates exactly one logical hole at the discovered
index; it does not change the retained prefix or the unread suffix. -/
theorem first_discard_slots (before : List T) (previous current : T) (rest : List T) :
    (GapState.mk before previous 0 rest).slots =
      ((before ++ previous :: current :: rest).map some).set (before.length + 1) none := by
  simp [GapState.slots, GapState.kept, List.map_append, List.append_assoc]

/-- Every emitted compaction drop/move is the corresponding indexed update
of the current slot buffer, throughout the complete successful execution. -/
theorem compact_replaySlots (same : T → T → Bool) (before : List T) (previous : T)
    (extraHoles : Nat) (unread : List T) :
    replaySlots (compact same before previous extraHoles unread).events
      (GapState.mk before previous extraHoles unread).slots =
        (compact same before previous extraHoles unread).slots := by
  induction unread generalizing before previous extraHoles with
  | nil =>
      simp [compact, replaySlots, Event.updateSlots, Result.slots,
        GapState.slots, GapState.kept]
  | cons current rest ih =>
      let s : GapState T := ⟨before, previous, extraHoles, current :: rest⟩
      by_cases h : same current previous = true
      · simp only [compact, h, ite_true, Result.prepend,
          List.cons_append, List.nil_append, replaySlots]
        change replaySlots (compact same before previous (extraHoles + 1) rest).events
          (Event.updateSlots (.discard s.read) s.slots) =
            (compact same before previous (extraHoles + 1) rest).slots
        rw [discard_updateSlots s current rest rfl]
        exact ih before previous (extraHoles + 1)
      · simp only [compact, h, Bool.false_eq_true, ite_false, Result.prepend,
          List.cons_append, List.nil_append, replaySlots]
        change replaySlots (compact same (before ++ [previous]) current extraHoles rest).events
          (Event.updateSlots (.move s.read s.write) s.slots) =
            (compact same (before ++ [previous]) current extraHoles rest).slots
        rw [move_updateSlots s current rest rfl]
        exact ih (before ++ [previous]) current extraHoles

theorem scan_replaySlots (same : T → T → Bool) (before : List T) (previous : T)
    (unread : List T) :
    replaySlots (scan same before previous unread).events
      ((before ++ previous :: unread).map some) =
        (scan same before previous unread).slots := by
  induction unread generalizing before previous with
  | nil => simp [scan, replaySlots, Result.slots]
  | cons current rest ih =>
      by_cases h : same current previous = true
      · simp only [scan, h, ite_true, Result.prepend,
          List.cons_append, List.nil_append, replaySlots, Event.updateSlots]
        change replaySlots (compact same before previous 0 rest).events
          (((before ++ previous :: current :: rest).map some).set (before.length + 1) none) =
            (compact same before previous 0 rest).slots
        rw [← first_discard_slots]
        exact compact_replaySlots same before previous 0 rest
      · simp only [scan, h, Bool.false_eq_true, ite_false, Result.prepend,
          List.cons_append, List.nil_append, replaySlots, Event.updateSlots]
        change replaySlots (scan same (before ++ [previous]) current rest).events
          ((before ++ previous :: current :: rest).map some) =
            (scan same (before ++ [previous]) current rest).slots
        simpa only [List.append_assoc, List.singleton_append] using
          ih (before ++ [previous]) current

/-- Executing the recorded numeric slot updates from the original initialized
buffer gives precisely the final live prefix followed by its logical holes. -/
theorem execute_replaySlots (same : T → T → Bool) (entries : List T) :
    replaySlots (execute same entries).events (entries.map some) =
      (execute same entries).slots := by
  cases entries with
  | nil => rfl
  | cons previous rest =>
      simpa only [execute, List.nil_append] using scan_replaySlots same [] previous rest

theorem execute_truncatedReplay (same : T → T → Bool) (entries : List T) :
    (replaySlots (execute same entries).events (entries.map some)).take
      (run same entries).length = (run same entries).map some := by
  rw [execute_replaySlots]
  exact truncate_slots (execute same entries)

end RegexRel.RustVecDedup
