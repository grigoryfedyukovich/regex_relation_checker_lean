module

public import RegexRel.RustNormalization
public import RegexRel.RustInsertionSortSlots

@[expose] public section

/-!
# Successful backward insertion and sorted-front growth

The normal-return model follows Rust 1.99.1 `insert_tail` and
`insertion_sort_shift_left`. The first comparison reads the current tail in
place. Only a true result saves it in a temporary and creates a hole; later
comparisons read that saved value while predecessors move right. Numeric
indices are logical `Nat` positions. Pointer, machine-word, panic and physical
copy semantics remain separate.
-/

namespace RegexRel.RustInsertionSort

universe u v
variable {T : Type u}

/-- `tail` records the saved value's original position. When `temporary` is
true, it is not the address of the comparator's first argument. -/
inductive Event (T : Type u) where
  | compare (tail previous : Nat) (current predecessor : T) (temporary result : Bool)
  | save (tail : Nat)
  | move (source destination : Nat)
  | fill (hole : Nat)

structure Result (T : Type u) where
  output : List T
  events : List (Event T)

namespace Result

def prepend (events : List (Event T)) (r : Result T) : Result T :=
  { r with events := events ++ r.events }

end Result

/-- Continue from a saved current value and one hole. `beforeRev` is the
unscanned front in reverse order; `after` contains already shifted values. -/
def sift (less : T → T → Bool) (current : T) : List T → List T → Result T
  | [], after => ⟨current :: after, [.fill 0]⟩
  | previous :: rest, after =>
      let tail := rest.length + 1 + after.length
      if less current previous then
        Result.prepend [.compare tail rest.length current previous true true,
          .move rest.length (rest.length + 1)]
          (sift less current rest (previous :: after))
      else
        ⟨(previous :: rest).reverse ++ current :: after,
          [.compare tail rest.length current previous true false,
            .fill (rest.length + 1)]⟩

/-- Initial tail comparison occurs before saving the value. Its false branch
has no save, move, or fill event. The empty-front extension is used only for
list-level convenience; the source helper requires a nonempty front. -/
def insertReversed (less : T → T → Bool) (current : T) : List T → Result T
  | [] => ⟨[current], []⟩
  | previous :: rest =>
      if less current previous then
        Result.prepend [.compare (rest.length + 1) rest.length current previous false true,
          .save (rest.length + 1), .move rest.length (rest.length + 1)]
          (sift less current rest [previous])
      else
        ⟨(previous :: rest).reverse ++ [current],
          [.compare (rest.length + 1) rest.length current previous false false]⟩

def insertTail (less : T → T → Bool) (front : List T) (current : T) : Result T :=
  insertReversed less current front.reverse

/-- Grow the retained sorted front by one original input element at a time. -/
def loop (less : T → T → Bool) (front : List T) : List T → Result T
  | [] => ⟨front, []⟩
  | current :: rest =>
      let inserted := insertTail less front current
      Result.prepend inserted.events (loop less inserted.output rest)

def execute (less : T → T → Bool) : List T → Result T
  | [] => ⟨[], []⟩
  | first :: rest => loop less [first] rest

def run (less : T → T → Bool) (entries : List T) : List T :=
  (execute less entries).output

/-- A separate list specification of backward insertion, returning its reverse
order. It has no operational events and is not used to define the execution. -/
def insertRev (less : T → T → Bool) (current : T) : List T → List T
  | [] => [current]
  | previous :: rest =>
      if less current previous then previous :: insertRev less current rest
      else current :: previous :: rest

theorem sift_output (less : T → T → Bool) (current : T) (beforeRev after : List T) :
    (sift less current beforeRev after).output =
      (insertRev less current beforeRev).reverse ++ after := by
  induction beforeRev generalizing after with
  | nil => simp [sift, insertRev]
  | cons previous rest ih =>
      by_cases h : less current previous = true <;>
        simp [sift, insertRev, h, Result.prepend, ih, List.append_assoc]

theorem insertReversed_output (less : T → T → Bool) (current : T) (beforeRev : List T) :
    (insertReversed less current beforeRev).output =
      (insertRev less current beforeRev).reverse := by
  cases beforeRev with
  | nil => rfl
  | cons previous rest =>
      by_cases h : less current previous = true <;>
        simp [insertReversed, insertRev, h, Result.prepend, sift_output]

theorem insertTail_output (less : T → T → Bool) (front : List T) (current : T) :
    (insertTail less front current).output =
      (insertRev less current front.reverse).reverse :=
  insertReversed_output less current front.reverse

theorem insertRev_perm (less : T → T → Bool) (current : T) (beforeRev : List T) :
    (insertRev less current beforeRev).Perm (current :: beforeRev) := by
  induction beforeRev with
  | nil => exact List.Perm.refl _
  | cons previous rest ih =>
      by_cases h : less current previous = true
      · simp only [insertRev, h, ite_true]
        exact (ih.cons previous).trans (List.Perm.swap _ _ _)
      · simp only [insertRev, h, Bool.false_eq_true, ite_false]
        exact List.Perm.refl _

theorem insertTail_perm (less : T → T → Bool) (front : List T) (current : T) :
    (insertTail less front current).output.Perm (front ++ [current]) := by
  rw [insertTail_output]
  have h := (List.reverse_perm (insertRev less current front.reverse)).trans
    ((insertRev_perm less current front.reverse).trans
      (List.reverse_perm (current :: front.reverse)).symm)
  simpa only [List.reverse_cons, List.reverse_reverse] using h

@[simp] theorem insertTail_length (less : T → T → Bool) (front : List T) (current : T) :
    (insertTail less front current).output.length = front.length + 1 := by
  simpa using (insertTail_perm less front current).length_eq

theorem loop_perm (less : T → T → Bool) (front unread : List T) :
    (loop less front unread).output.Perm (front ++ unread) := by
  induction unread generalizing front with
  | nil => simp [loop]
  | cons current rest ih =>
      simp only [loop, Result.prepend]
      simpa only [List.append_assoc, List.singleton_append] using
        (ih (insertTail less front current).output).trans
          ((insertTail_perm less front current).append_right rest)

theorem run_perm (less : T → T → Bool) (entries : List T) :
    (run less entries).Perm entries := by
  cases entries with
  | nil => exact List.Perm.refl _
  | cons first rest =>
      simpa only [run, execute, List.singleton_append] using loop_perm less [first] rest

@[simp] theorem run_length (less : T → T → Bool) (entries : List T) :
    (run less entries).length = entries.length := (run_perm less entries).length_eq

section Keys

variable {K : Type v} [LinearOrder K]

def keyLess (key : T → K) (left right : T) : Bool := decide (key left < key right)

theorem insertRev_sorted (key : T → K) (current : T) (beforeRev : List T)
    (h : beforeRev.Pairwise (fun a b => key b ≤ key a)) :
    (insertRev (keyLess key) current beforeRev).Pairwise (fun a b => key b ≤ key a) := by
  induction beforeRev with
  | nil => simp [insertRev]
  | cons previous rest ih =>
      obtain ⟨hprev, hrest⟩ := List.pairwise_cons.mp h
      by_cases hlt : key current < key previous
      · simp only [insertRev, keyLess, hlt, decide_true, ite_true]
        apply List.pairwise_cons.mpr
        constructor
        · intro x hx
          have hm := (insertRev_perm (keyLess key) current rest).mem_iff.mp hx
          rcases List.mem_cons.mp hm with rfl | hm
          · exact le_of_lt hlt
          · exact hprev x hm
        · exact ih hrest
      · simp only [insertRev, keyLess, hlt, decide_false, Bool.false_eq_true, ite_false]
        apply List.pairwise_cons.mpr
        constructor
        · intro x hx
          have hpc : key previous ≤ key current := le_of_not_gt hlt
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hpc
          · exact le_trans (hprev x hx) hpc
        · exact List.pairwise_cons.mpr ⟨hprev, hrest⟩

theorem insertTail_sorted (key : T → K) (front : List T) (current : T)
    (h : front.Pairwise (fun a b => key a ≤ key b)) :
    (insertTail (keyLess key) front current).output.Pairwise (fun a b => key a ≤ key b) := by
  rw [insertTail_output, List.pairwise_reverse]
  apply insertRev_sorted
  simpa only [List.pairwise_reverse] using h

theorem loop_sorted (key : T → K) (front unread : List T)
    (h : front.Pairwise (fun a b => key a ≤ key b)) :
    (loop (keyLess key) front unread).output.Pairwise (fun a b => key a ≤ key b) := by
  induction unread generalizing front with
  | nil => exact h
  | cons current rest ih =>
      exact ih (insertTail (keyLess key) front current).output
        (insertTail_sorted key front current h)

theorem run_sorted (key : T → K) (entries : List T) :
    (run (keyLess key) entries).Pairwise (fun a b => key a ≤ key b) := by
  cases entries with
  | nil => simp [run, execute]
  | cons first rest =>
      exact loop_sorted key [first] rest (by simp)

/-- An insertion never crosses an equal-key occurrence, even if the supplied
front has not yet been assumed sorted. -/
theorem insertRev_filter_key (key : T → K) (wanted : K) (current : T) (beforeRev : List T) :
    (insertRev (keyLess key) current beforeRev).filter (fun x => decide (key x = wanted)) =
      (current :: beforeRev).filter (fun x => decide (key x = wanted)) := by
  induction beforeRev with
  | nil => rfl
  | cons previous rest ih =>
      by_cases hlt : key current < key previous
      · simp only [insertRev, keyLess, hlt, decide_true, ite_true]
        by_cases hc : key current = wanted <;> by_cases hp : key previous = wanted
        · have hf : ¬ key current < key previous := by simp [hc, hp]
          exact False.elim (hf hlt)
        all_goals simp [ih, hc, hp]
      · simp only [insertRev, keyLess, hlt, decide_false, Bool.false_eq_true, ite_false]

theorem insertTail_filter_key (key : T → K) (wanted : K) (front : List T) (current : T) :
    (insertTail (keyLess key) front current).output.filter
        (fun x => decide (key x = wanted)) =
      (front ++ [current]).filter (fun x => decide (key x = wanted)) := by
  rw [insertTail_output]
  have h := congrArg List.reverse (insertRev_filter_key key wanted current front.reverse)
  simpa only [← List.filter_reverse, List.reverse_cons, List.reverse_reverse] using h

theorem loop_filter_key (key : T → K) (wanted : K) (front unread : List T) :
    (loop (keyLess key) front unread).output.filter (fun x => decide (key x = wanted)) =
      (front ++ unread).filter (fun x => decide (key x = wanted)) := by
  induction unread generalizing front with
  | nil => simp [loop]
  | cons current rest ih =>
      simp only [loop, Result.prepend]
      rw [ih, List.filter_append, insertTail_filter_key]
      simp only [← List.filter_append, List.append_assoc, List.singleton_append]

/-- Stability is equality of the complete subsequence of each key, preserving
occurrence order, not just the multiset of retained values. -/
theorem run_filter_key (key : T → K) (wanted : K) (entries : List T) :
    (run (keyLess key) entries).filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  cases entries with
  | nil => rfl
  | cons first rest =>
      simpa only [run, execute, List.singleton_append] using loop_filter_key key wanted [first] rest

end Keys

namespace Event

/-- Only ownership mutations change this independent slot interpreter.
Comparison records are observations, not instructions to the predicate. -/
def update (event : Event T) (buffer : Buffer T) : Buffer T :=
  match event with
  | .compare _ _ _ _ _ _ => buffer
  | .save tail => buffer.save tail
  | .move source destination => buffer.move source destination
  | .fill hole => buffer.fill hole

def InBounds (size : Nat) : Event T → Prop
  | .compare tail previous _ _ _ _ => previous < tail ∧ tail < size
  | .save tail => tail < size
  | .move source destination => source + 1 = destination ∧ destination < size
  | .fill hole => hole < size

def isComparison : Event T → Bool
  | .compare _ _ _ _ _ _ => true
  | _ => false

theorem InBounds.mono {event : Event T} {small large : Nat}
    (h : event.InBounds small) (hle : small ≤ large) : event.InBounds large := by
  cases event <;> simp only [InBounds] at h ⊢ <;> omega

end Event

/-- Replay numeric save, move and fill operations from the actual slot buffer.
Saved values are read from that buffer, rather than supplied by event payloads. -/
def replay : List (Event T) → Buffer T → Buffer T
  | [], buffer => buffer
  | event :: events, buffer => replay events (event.update buffer)

theorem replay_append (first second : List (Event T)) (buffer : Buffer T) :
    replay (first ++ second) buffer = replay second (replay first buffer) := by
  induction first generalizing buffer with
  | nil => rfl
  | cons event events ih => exact ih (event.update buffer)

theorem sift_replay (less : T → T → Bool) (current : T)
    (beforeRev after suffix : List T) :
    replay (sift less current beforeRev after).events
      (HoleState.mk beforeRev current after suffix).buffer =
        Buffer.ofList ((sift less current beforeRev after).output ++ suffix) := by
  induction beforeRev generalizing after with
  | nil =>
      simpa only [sift, replay, Event.update, HoleState.hole, List.length_nil,
        HoleState.values, List.reverse_nil, List.nil_append, List.cons_append] using
        HoleState.fill_buffer (HoleState.mk [] current after suffix)
  | cons previous rest ih =>
      let state : HoleState T := ⟨previous :: rest, current, after, suffix⟩
      by_cases h : less current previous = true
      · simp only [sift, h, ite_true, Result.prepend, List.cons_append,
          List.nil_append, replay, Event.update]
        have hm := HoleState.move_buffer state previous rest rfl
        simp only [HoleState.hole, state, List.length_cons, Nat.add_sub_cancel] at hm
        rw [hm]
        exact ih (previous :: after)
      · simp only [sift, h, Bool.false_eq_true, ite_false, replay, Event.update]
        simpa only [HoleState.hole, state, List.length_cons, HoleState.values,
          List.append_assoc, List.cons_append] using HoleState.fill_buffer state

theorem insertReversed_replay (less : T → T → Bool) (current : T)
    (beforeRev suffix : List T) :
    replay (insertReversed less current beforeRev).events
      (Buffer.ofList (beforeRev.reverse ++ current :: suffix)) =
        Buffer.ofList ((insertReversed less current beforeRev).output ++ suffix) := by
  cases beforeRev with
  | nil => rfl
  | cons previous rest =>
      by_cases h : less current previous = true
      · simp only [insertReversed, h, ite_true, Result.prepend, List.cons_append,
          List.nil_append, replay, Event.update]
        have hs := HoleState.save_initial (previous :: rest).reverse current suffix
        simp only [List.length_reverse, List.length_cons, List.reverse_reverse] at hs
        rw [hs]
        have hm := HoleState.move_buffer
          (HoleState.mk (previous :: rest) current [] suffix) previous rest rfl
        simp only [HoleState.hole, List.length_cons, Nat.add_sub_cancel] at hm
        rw [hm]
        exact sift_replay less current rest [previous] suffix
      · simp only [insertReversed, h, Bool.false_eq_true, ite_false, replay, Event.update]
        simp only [List.append_assoc, List.singleton_append]

theorem insertTail_replay (less : T → T → Bool) (front : List T) (current : T)
    (suffix : List T) :
    replay (insertTail less front current).events
      (Buffer.ofList (front ++ current :: suffix)) =
        Buffer.ofList ((insertTail less front current).output ++ suffix) := by
  simpa only [insertTail, List.reverse_reverse] using
    insertReversed_replay less current front.reverse suffix

theorem loop_replay (less : T → T → Bool) (front unread : List T) :
    replay (loop less front unread).events (Buffer.ofList (front ++ unread)) =
      Buffer.ofList (loop less front unread).output := by
  induction unread generalizing front with
  | nil => simp [loop, replay]
  | cons current rest ih =>
      simp only [loop, Result.prepend]
      rw [replay_append, insertTail_replay, ih]

/-- The entire numeric execution ends with all returned values initialized and
with no saved temporary value remaining. -/
theorem execute_replay (less : T → T → Bool) (entries : List T) :
    replay (execute less entries).events (Buffer.ofList entries) =
      Buffer.ofList (run less entries) := by
  cases entries with
  | nil => rfl
  | cons first rest =>
      simpa only [execute, run, List.singleton_append] using loop_replay less [first] rest

theorem prepend_events_inBounds (size : Nat) (first : List (Event T)) (r : Result T)
    (hf : ∀ event ∈ first, event.InBounds size)
    (hr : ∀ event ∈ r.events, event.InBounds size) :
    ∀ event ∈ (Result.prepend first r).events, event.InBounds size := by
  intro event he
  rcases List.mem_append.mp he with he | he
  · exact hf event he
  · exact hr event he

theorem sift_events_inBounds (less : T → T → Bool) (current : T)
    (beforeRev after : List T) :
    ∀ event ∈ (sift less current beforeRev after).events,
      event.InBounds (beforeRev.length + 1 + after.length) := by
  induction beforeRev generalizing after with
  | nil =>
      simp only [sift, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        Event.InBounds, List.length_nil]
      omega
  | cons previous rest ih =>
      by_cases h : less current previous = true
      · simp only [sift, h, ite_true]
        apply prepend_events_inBounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Event.InBounds, List.length_cons, true_and]
          omega
        · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using ih (previous :: after)
      · simp only [sift, h, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, Event.InBounds, List.length_cons]
        omega

theorem insertReversed_events_inBounds (less : T → T → Bool) (current : T)
    (beforeRev : List T) :
    ∀ event ∈ (insertReversed less current beforeRev).events,
      event.InBounds (beforeRev.length + 1) := by
  cases beforeRev with
  | nil => simp [insertReversed]
  | cons previous rest =>
      by_cases h : less current previous = true
      · simp only [insertReversed, h, ite_true]
        apply prepend_events_inBounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Event.InBounds, List.length_cons, true_and]
          omega
        · simpa only [List.length_cons, List.length_nil, Nat.zero_add] using
            sift_events_inBounds less current rest [previous]
      · simp only [insertReversed, h, Bool.false_eq_true, ite_false, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq, Event.InBounds, List.length_cons]
        omega

theorem insertTail_events_inBounds (less : T → T → Bool) (front : List T) (current : T) :
    ∀ event ∈ (insertTail less front current).events,
      event.InBounds (front.length + 1) := by
  simpa only [insertTail, List.length_reverse] using
    insertReversed_events_inBounds less current front.reverse

theorem loop_events_inBounds (less : T → T → Bool) (front unread : List T) :
    ∀ event ∈ (loop less front unread).events,
      event.InBounds (front.length + unread.length) := by
  induction unread generalizing front with
  | nil => simp [loop]
  | cons current rest ih =>
      apply prepend_events_inBounds
      · intro event he
        exact (insertTail_events_inBounds less front current event he).mono (by simp)
      · simpa only [insertTail_length, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (insertTail less front current).output

/-- Every source position and numeric ownership update is within the original
logical input length. A temporary comparison records its original tail index. -/
theorem execute_events_inBounds (less : T → T → Bool) (entries : List T) :
    ∀ event ∈ (execute less entries).events, event.InBounds entries.length := by
  cases entries with
  | nil => simp [execute]
  | cons first rest =>
      simpa only [execute, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_comm] using
        loop_events_inBounds less [first] rest

/-- Each predecessor is compared at most once during a single insertion. -/
theorem sift_comparisons_le (less : T → T → Bool) (current : T) (beforeRev after : List T) :
    (sift less current beforeRev after).events.countP Event.isComparison ≤ beforeRev.length := by
  induction beforeRev generalizing after with
  | nil => simp [sift, Event.isComparison]
  | cons previous rest ih =>
      by_cases h : less current previous = true
      · have hi := ih (previous :: after)
        simpa [sift, h, Result.prepend, Event.isComparison, List.countP_cons,
          Nat.add_comm] using Nat.add_le_add_right hi 1
      · simp [sift, h, Event.isComparison, List.countP_cons]

theorem insertReversed_comparisons_le (less : T → T → Bool) (current : T)
    (beforeRev : List T) :
    (insertReversed less current beforeRev).events.countP Event.isComparison ≤ beforeRev.length := by
  cases beforeRev with
  | nil => simp [insertReversed]
  | cons previous rest =>
      by_cases h : less current previous = true
      · have hi := sift_comparisons_le less current rest [previous]
        simpa [insertReversed, h, Result.prepend, Event.isComparison, List.countP_cons,
          Nat.add_comm] using Nat.add_le_add_right hi 1
      · simp [insertReversed, h, Event.isComparison, List.countP_cons]

theorem insertTail_comparisons_le (less : T → T → Bool) (front : List T) (current : T) :
    (insertTail less front current).events.countP Event.isComparison ≤ front.length := by
  simpa only [insertTail, List.length_reverse] using
    insertReversed_comparisons_le less current front.reverse

/-- The source's initial false comparison returns before saving or moving. -/
theorem insertReversed_fastPath (less : T → T → Bool) (current previous : T) (rest : List T)
    (h : less current previous = false) :
    insertReversed less current (previous :: rest) =
      ⟨(previous :: rest).reverse ++ [current],
        [.compare (rest.length + 1) rest.length current previous false false]⟩ := by
  simp only [insertReversed, h, Bool.false_eq_true, ite_false]

end RegexRel.RustInsertionSort
