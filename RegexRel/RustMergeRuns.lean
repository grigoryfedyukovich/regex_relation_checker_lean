module

public import RegexRel.RustStableMerge

@[expose] public section

/-!
# Successful logical execution of the two source merge directions

The source copies the shorter run into scratch and compares right before left.
The forward branch consumes left on ties; the backward branch fills from the
end and consumes right on ties. Events name original half indices and logical
destinations. Scratch/copy metadata describes the successful source control
flow; physical pointer ownership, panic unwinding and copy replay are separate.
The list theorems are generic. Correspondence with the pointer-terminated Rust
helper assumes non-zero-sized elements; its public caller handles ZSTs separately.
-/

namespace RegexRel.RustMergeRuns

universe u v
variable {T : Type u}

inductive Direction where
  | up
  | down
  deriving DecidableEq, Repr

structure Event (T : Type u) where
  leftIndex : Nat
  rightIndex : Nat
  destinationIndex : Nat
  left : T
  right : T
  answer : Bool
  deriving Repr

structure Scan (T : Type u) where
  output : List T
  events : List (Event T)
  leftRemaining : List T
  rightRemaining : List T

/-- Successful forward loop, with offsets naming the unconsumed heads. -/
def scan (less : T → T → Bool) (li ri out : Nat) : List T → List T → Scan T
  | [], right => ⟨right, [], [], right⟩
  | left, [] => ⟨left, [], left, []⟩
  | left :: lefts, right :: rights =>
      let answer := less right left
      let event := Event.mk li ri out left right answer
      if answer then
        let next := scan less li (ri + 1) (out + 1) (left :: lefts) rights
        { next with output := right :: next.output, events := event :: next.events }
      else
        let next := scan less (li + 1) ri (out + 1) lefts (right :: rights)
        { next with output := left :: next.output, events := event :: next.events }
termination_by left right => left.length + right.length

theorem scan_output (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    (scan less li ri out left right).output = RustStableMerge.forward less left right := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a <;> simp [scan, RustStableMerge.forward_cons, h, ihLeft, ihRight]

theorem scan_remaining_bounds (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    (scan less li ri out left right).leftRemaining.length ≤ left.length ∧
      (scan less li ri out left right).rightRemaining.length ≤ right.length := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a
          · simpa only [scan, h, Bool.false_eq_true, ite_false, List.length_cons] using
              ⟨Nat.le_trans (ihLeft (li + 1) ri (out + 1) (b :: right)).1 (Nat.le_succ _),
                (ihLeft (li + 1) ri (out + 1) (b :: right)).2⟩
          · simpa only [scan, h, ite_true, List.length_cons] using
              ⟨(ihRight li (ri + 1) (out + 1)).1,
                Nat.le_trans (ihRight li (ri + 1) (out + 1)).2 (Nat.le_succ _)⟩

theorem scan_terminal (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    (scan less li ri out left right).leftRemaining = [] ∨
      (scan less li ri out left right).rightRemaining = [] := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a <;> simp [scan, h, ihLeft, ihRight]

theorem scan_count_balance (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    (scan less li ri out left right).events.length +
      (scan less li ri out left right).leftRemaining.length +
      (scan less li ri out left right).rightRemaining.length = left.length + right.length := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a
          · have ih := ihLeft (li + 1) ri (out + 1) (b :: right)
            simp only [scan, h, Bool.false_eq_true, ite_false, List.length_cons] at ih ⊢
            omega
          · have ih := ihRight li (ri + 1) (out + 1)
            simp only [scan, h, ite_true, List.length_cons] at ih ⊢
            omega

theorem scan_comparisons_le (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    (scan less li ri out left right).events.length ≤ left.length + right.length - 1 := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a
          · have ih := ihLeft (li + 1) ri (out + 1) (b :: right)
            simp only [scan, h, Bool.false_eq_true, ite_false, List.length_cons] at ih ⊢
            omega
          · have ih := ihRight li (ri + 1) (out + 1)
            simp only [scan, h, ite_true, List.length_cons] at ih ⊢
            omega

theorem scan_comparisons_ge (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    min left.length right.length ≤ (scan less li ri out left right).events.length := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a
          · have ih := ihLeft (li + 1) ri (out + 1) (b :: right)
            simp only [scan, h, Bool.false_eq_true, ite_false, List.length_cons] at ih ⊢
            omega
          · have ih := ihRight li (ri + 1) (out + 1)
            simp only [scan, h, ite_true, List.length_cons] at ih ⊢
            omega

/-- The two compared values come from the indicated original input halves. -/
def Event.Reads (less : T → T → Bool) (left right : List T) (event : Event T) : Prop :=
  left[event.leftIndex]? = some event.left ∧
  right[event.rightIndex]? = some event.right ∧ event.answer = less event.right event.left

theorem scan_reads (less : T → T → Bool) (left right beforeLeft beforeRight : List T)
    (out : Nat) (event : Event T)
    (he : event ∈ (scan less beforeLeft.length beforeRight.length out left right).events) :
    event.Reads less (beforeLeft ++ left) (beforeRight ++ right) := by
  induction left generalizing right beforeLeft beforeRight out with
  | nil => simp [scan] at he
  | cons a left ihLeft =>
      induction right generalizing beforeLeft beforeRight out with
      | nil => simp [scan] at he
      | cons b right ihRight =>
          cases h : less b a
          · simp only [scan, h, Bool.false_eq_true, ite_false, List.mem_cons] at he
            rcases he with rfl | he
            · simp [Event.Reads, h]
            · have next := ihLeft (b :: right) (beforeLeft ++ [a]) beforeRight (out + 1)
                  (by simpa using he)
              simpa only [List.append_assoc, List.singleton_append] using next
          · simp only [scan, h, ite_true, List.mem_cons] at he
            rcases he with rfl | he
            · simp [Event.Reads, h]
            · have next := ihRight beforeLeft (beforeRight ++ [b]) (out + 1)
                  (by simpa using he)
              simpa only [List.append_assoc, List.singleton_append] using next

/-- Every destination advances with the total number of consumed input heads. -/
theorem scan_destination (less : T → T → Bool) (li ri : Nat) (left right : List T)
    (event : Event T) (he : event ∈ (scan less li ri (li + ri) left right).events) :
    event.destinationIndex = event.leftIndex + event.rightIndex := by
  induction left generalizing right li ri with
  | nil => simp [scan] at he
  | cons a left ihLeft =>
      induction right generalizing li ri with
      | nil => simp [scan] at he
      | cons b right ihRight =>
          cases h : less b a
          · simp only [scan, h, Bool.false_eq_true, ite_false, List.mem_cons] at he
            rcases he with rfl | he
            · rfl
            · exact ihLeft (li + 1) ri (b :: right) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he)
          · simp only [scan, h, ite_true, List.mem_cons] at he
            rcases he with rfl | he
            · rfl
            · exact ihRight li (ri + 1) (by simpa [Nat.add_assoc] using he)


structure Result (T : Type u) where
  output : List T
  direction : Option Direction
  events : List (Event T)
  saveCount : Nat
  gapSource : Nat
  gapDestination : Nat
  gapLength : Nat

/-- Convert reverse-scan coordinates to original half indices. -/
def downEvent (leftLength rightLength : Nat) (event : Event T) : Event T :=
  ⟨leftLength - 1 - event.rightIndex, rightLength - 1 - event.leftIndex,
    leftLength + rightLength - 1 - event.destinationIndex,
    event.right, event.left, event.answer⟩

def executeUp (less : T → T → Bool) (left right : List T) : Result T :=
  let result := scan less 0 0 0 left right
  ⟨result.output, some .up, result.events, left.length,
    left.length - result.leftRemaining.length, result.events.length,
    result.leftRemaining.length⟩

def executeDown (less : T → T → Bool) (left right : List T) : Result T :=
  let result := scan (fun a b => less b a) 0 0 0 right.reverse left.reverse
  ⟨result.output.reverse, some .down,
    result.events.map (downEvent left.length right.length), right.length,
    0, result.rightRemaining.length, result.leftRemaining.length⟩

def idle (entries : List T) : Result T := ⟨entries, none, [], 0, 0, 0, 0⟩

/-- Source guard and shorter-side dispatch. An ineligible call is read-only. -/
def run (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) : Result T :=
  if mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid) then
    idle entries
  else if mid ≤ entries.length - mid then
    executeUp less (entries.take mid) (entries.drop mid)
  else
    executeDown less (entries.take mid) (entries.drop mid)

theorem executeUp_output (less : T → T → Bool) (left right : List T) :
    (executeUp less left right).output = RustStableMerge.forward less left right :=
  scan_output less 0 0 0 left right

theorem executeDown_output (less : T → T → Bool) (left right : List T) :
    (executeDown less left right).output = RustStableMerge.backward less left right := by
  simp only [executeDown, scan_output, RustStableMerge.backward]

theorem run_refused (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (h : mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid)) :
    run less scratchLength mid entries = idle entries := by
  unfold run
  rw [ite_eq_left h]

theorem run_up (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (hpos : 0 < mid) (hbound : mid < entries.length)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    (hshort : mid ≤ entries.length - mid) :
    run less scratchLength mid entries = executeUp less (entries.take mid) (entries.drop mid) := by
  unfold run
  rw [ite_eq_right (by omega), ite_eq_left hshort]

theorem run_down (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (hpos : 0 < mid) (hbound : mid < entries.length)
    (hspace : min mid (entries.length - mid) ≤ scratchLength)
    (hshort : entries.length - mid < mid) :
    run less scratchLength mid entries = executeDown less (entries.take mid) (entries.drop mid) := by
  unfold run
  rw [ite_eq_right (by omega), ite_eq_right (Nat.not_le.mpr hshort)]

theorem run_perm (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).output.Perm entries := by
  unfold run
  split
  · exact List.Perm.refl _
  · split
    · rw [executeUp_output]
      simpa only [List.take_append_drop] using
        RustStableMerge.forward_perm less (entries.take mid) (entries.drop mid)
    · rw [executeDown_output]
      simpa only [List.take_append_drop] using
        RustStableMerge.backward_perm less (entries.take mid) (entries.drop mid)

theorem run_length (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).output.length = entries.length :=
  (run_perm less scratchLength mid entries).length_eq

section Keys
variable {K : Type v} [LinearOrder K]

theorem run_sorted (key : T → K) (scratchLength mid : Nat) (entries : List T)
    (hl : (entries.take mid).Pairwise (fun a b => key a ≤ key b))
    (hr : (entries.drop mid).Pairwise (fun a b => key a ≤ key b))
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    (run (RustInsertionSort.keyLess key) scratchLength mid entries).output.Pairwise
      (fun a b => key a ≤ key b) := by
  unfold run
  split
  · rename_i hguard
    rcases hguard with hz | hbound | hsmall
    · subst mid
      simpa only [idle, List.drop_zero] using hr
    · simpa only [idle, List.take_of_length_le hbound] using hl
    · omega
  · split
    · rw [executeUp_output]
      exact RustStableMerge.forward_sorted key _ _ hl hr
    · rw [executeDown_output]
      exact RustStableMerge.backward_sorted key _ _ hl hr

theorem run_filter_key (key : T → K) (wanted : K) (scratchLength mid : Nat) (entries : List T)
    (hl : (entries.take mid).Pairwise (fun a b => key a ≤ key b))
    (hr : (entries.drop mid).Pairwise (fun a b => key a ≤ key b)) :
    (run (RustInsertionSort.keyLess key) scratchLength mid entries).output.filter
      (fun x => decide (key x = wanted)) = entries.filter (fun x => decide (key x = wanted)) := by
  unfold run
  split
  · rfl
  · split
    · rw [executeUp_output, RustStableMerge.forward_filter_key key wanted _ _ hl hr,
        ← List.filter_append, List.take_append_drop]
    · rw [executeDown_output, RustStableMerge.backward_filter_key key wanted _ _ hl hr,
        ← List.filter_append, List.take_append_drop]
end Keys

/-- Logical embedding in an untouched outer prefix and suffix. -/
def framed (less : T → T → Bool) (scratchLength mid : Nat)
    (before entries suffix : List T) : List T :=
  before ++ (run less scratchLength mid entries).output ++ suffix

theorem framed_perm (less : T → T → Bool) (scratchLength mid : Nat)
    (before entries suffix : List T) :
    (framed less scratchLength mid before entries suffix).Perm (before ++ entries ++ suffix) :=
  ((run_perm less scratchLength mid entries).append_left before).append_right suffix

theorem framed_prefix (less : T → T → Bool) (scratchLength mid : Nat)
    (before entries suffix : List T) :
    (framed less scratchLength mid before entries suffix).take before.length = before := by
  simp [framed]

theorem framed_suffix (less : T → T → Bool) (scratchLength mid : Nat)
    (before entries suffix : List T) :
    (framed less scratchLength mid before entries suffix).drop (before.length + entries.length) = suffix := by
  simp [framed, List.drop_append, run_length]


/-- Original reads, an in-bounds destination and the directional cursor equation. -/
def Event.Valid (less : T → T → Bool) (direction : Direction)
    (left right : List T) (event : Event T) : Prop :=
  event.Reads less left right ∧ event.destinationIndex < left.length + right.length ∧
    event.destinationIndex = event.leftIndex + event.rightIndex +
      (if direction = .up then 0 else 1)

theorem executeUp_events_valid (less : T → T → Bool) (left right : List T)
    (event : Event T) (he : event ∈ (executeUp less left right).events) :
    event.Valid less .up left right := by
  have reads : event.Reads less left right := by
    simpa only [List.nil_append] using scan_reads less left right [] [] 0 event he
  have hl := (List.getElem?_eq_some_iff.mp reads.1).choose
  have hr := (List.getElem?_eq_some_iff.mp reads.2.1).choose
  have hd := scan_destination less 0 0 left right event he
  refine ⟨reads, ?_, ?_⟩
  · omega
  · simpa only [ite_true, Nat.add_zero] using hd

theorem executeDown_events_valid (less : T → T → Bool) (left right : List T)
    (event : Event T) (he : event ∈ (executeDown less left right).events) :
    event.Valid less .down left right := by
  simp only [executeDown, List.mem_map] at he
  obtain ⟨original, ho, rfl⟩ := he
  have reads : original.Reads (fun a b => less b a) right.reverse left.reverse := by
    simpa only [List.nil_append] using
      scan_reads (fun a b => less b a) right.reverse left.reverse [] [] 0 original ho
  have hl : original.rightIndex < left.length := by
    simpa only [List.length_reverse] using (List.getElem?_eq_some_iff.mp reads.2.1).choose
  have hr : original.leftIndex < right.length := by
    simpa only [List.length_reverse] using (List.getElem?_eq_some_iff.mp reads.1).choose
  have hd := scan_destination (fun a b => less b a) 0 0 right.reverse left.reverse original ho
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, reads.2.2⟩
    · simpa only [downEvent, List.getElem?_reverse hl] using reads.2.1
    · simpa only [downEvent, List.getElem?_reverse hr] using reads.1
  · simp only [downEvent]
    omega
  · simp only [downEvent, reduceCtorEq, ite_false]
    omega

theorem run_events_valid (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) (event : Event T)
    (he : event ∈ (run less scratchLength mid entries).events) :
    ∃ direction, (run less scratchLength mid entries).direction = some direction ∧
      event.Valid less direction (entries.take mid) (entries.drop mid) := by
  unfold run at he ⊢
  split at he
  · simp_all [idle]
  · rename_i hguard
    rw [ite_eq_right hguard]
    split at he
    · rename_i hup
      rw [ite_eq_left hup]
      exact ⟨.up, rfl, executeUp_events_valid less _ _ event he⟩
    · rename_i hdown
      rw [ite_eq_right hdown]
      exact ⟨.down, rfl, executeDown_events_valid less _ _ event he⟩


theorem scan_destinations (less : T → T → Bool) (li ri out : Nat) (left right : List T) :
    (scan less li ri out left right).events.map Event.destinationIndex =
      List.range' out (scan less li ri out left right).events.length := by
  induction left generalizing right li ri out with
  | nil => simp [scan]
  | cons a left ihLeft =>
      induction right generalizing li ri out with
      | nil => simp [scan]
      | cons b right ihRight =>
          cases h : less b a <;> simp [scan, h, List.range'_succ, ihLeft, ihRight]

theorem executeUp_destinations (less : T → T → Bool) (left right : List T) :
    (executeUp less left right).events.map Event.destinationIndex =
      List.range' 0 (executeUp less left right).events.length :=
  scan_destinations less 0 0 0 left right

theorem executeDown_destinations (less : T → T → Bool) (left right : List T) :
    (executeDown less left right).events.map Event.destinationIndex =
      (List.range' 0 (executeDown less left right).events.length).map
        (fun index => left.length + right.length - 1 - index) := by
  have h := congrArg (List.map (fun index => left.length + right.length - 1 - index))
    (scan_destinations (fun a b => less b a) 0 0 0 right.reverse left.reverse)
  simpa only [executeDown, List.map_map, List.length_map, downEvent, Function.comp_def] using h


theorem executeUp_comparisons (less : T → T → Bool) (left right : List T) :
    min left.length right.length ≤ (executeUp less left right).events.length ∧
      (executeUp less left right).events.length ≤ left.length + right.length - 1 :=
  ⟨scan_comparisons_ge less 0 0 0 left right, scan_comparisons_le less 0 0 0 left right⟩

theorem executeDown_comparisons (less : T → T → Bool) (left right : List T) :
    min left.length right.length ≤ (executeDown less left right).events.length ∧
      (executeDown less left right).events.length ≤ left.length + right.length - 1 := by
  simpa only [executeDown, List.length_map, List.length_reverse, Nat.add_comm, Nat.min_comm] using
    And.intro (scan_comparisons_ge (fun a b => less b a) 0 0 0 right.reverse left.reverse)
      (scan_comparisons_le (fun a b => less b a) 0 0 0 right.reverse left.reverse)

theorem run_comparisons_le (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).events.length ≤ entries.length - 1 := by
  have hlength : (entries.take mid).length + (entries.drop mid).length = entries.length := by
    simpa only [List.length_append] using congrArg List.length (List.take_append_drop mid entries)
  unfold run
  split
  · simp [idle]
  · split
    · simpa only [hlength] using (executeUp_comparisons less (entries.take mid) (entries.drop mid)).2
    · simpa only [hlength] using (executeDown_comparisons less (entries.take mid) (entries.drop mid)).2

theorem run_comparisons_ge (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (hpos : 0 < mid) (hbound : mid < entries.length)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    min mid (entries.length - mid) ≤ (run less scratchLength mid entries).events.length := by
  by_cases hup : mid ≤ entries.length - mid
  · rw [run_up less scratchLength mid entries hpos hbound hspace hup]
    simpa only [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hbound)] using
      (executeUp_comparisons less (entries.take mid) (entries.drop mid)).1
  · rw [run_down less scratchLength mid entries hpos hbound hspace (Nat.lt_of_not_ge hup)]
    simpa only [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hbound)] using
      (executeDown_comparisons less (entries.take mid) (entries.drop mid)).1

theorem run_comparisons_pos (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T)
    (hpos : 0 < mid) (hbound : mid < entries.length)
    (hspace : min mid (entries.length - mid) ≤ scratchLength) :
    0 < (run less scratchLength mid entries).events.length := by
  have h := run_comparisons_ge less scratchLength mid entries hpos hbound hspace
  omega


theorem executeUp_gap_bounds (less : T → T → Bool) (left right : List T) :
    (executeUp less left right).gapSource + (executeUp less left right).gapLength ≤
        (executeUp less left right).saveCount ∧
      (executeUp less left right).gapDestination + (executeUp less left right).gapLength ≤
        left.length + right.length := by
  have hb := scan_remaining_bounds less 0 0 0 left right
  have hc := scan_count_balance less 0 0 0 left right
  simp only [executeUp]
  omega

theorem executeDown_gap_bounds (less : T → T → Bool) (left right : List T) :
    (executeDown less left right).gapSource + (executeDown less left right).gapLength ≤
        (executeDown less left right).saveCount ∧
      (executeDown less left right).gapDestination + (executeDown less left right).gapLength ≤
        left.length + right.length := by
  have hb := scan_remaining_bounds (fun a b => less b a) 0 0 0 right.reverse left.reverse
  have hc := scan_count_balance (fun a b => less b a) 0 0 0 right.reverse left.reverse
  simp only [List.length_reverse] at hb hc
  simp only [executeDown]
  omega

theorem executeUp_gap_end (less : T → T → Bool) (left right : List T)
    (hgap : 0 < (executeUp less left right).gapLength) :
    (executeUp less left right).gapDestination + (executeUp less left right).gapLength =
      left.length + right.length := by
  have ht := scan_terminal less 0 0 0 left right
  have hc := scan_count_balance less 0 0 0 left right
  rcases ht with hl | hr
  · simp only [executeUp, hl, List.length_nil] at hgap
    omega
  · simpa only [executeUp, hr, List.length_nil, Nat.add_zero] using hc

theorem executeDown_gap_start (less : T → T → Bool) (left right : List T)
    (hgap : 0 < (executeDown less left right).gapLength) :
    (executeDown less left right).gapDestination = 0 := by
  have ht := scan_terminal (fun a b => less b a) 0 0 0 right.reverse left.reverse
  rcases ht with hr | hl
  · simp only [executeDown, hr, List.length_nil] at hgap
    omega
  · simp only [executeDown, hl, List.length_nil]

theorem run_gap_bounds (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).gapSource + (run less scratchLength mid entries).gapLength ≤
        (run less scratchLength mid entries).saveCount ∧
      (run less scratchLength mid entries).gapDestination + (run less scratchLength mid entries).gapLength ≤
        entries.length := by
  have hlength : (entries.take mid).length + (entries.drop mid).length = entries.length := by
    simpa only [List.length_append] using congrArg List.length (List.take_append_drop mid entries)
  unfold run
  split
  · simp [idle]
  · split
    · simpa only [hlength] using executeUp_gap_bounds less (entries.take mid) (entries.drop mid)
    · simpa only [hlength] using executeDown_gap_bounds less (entries.take mid) (entries.drop mid)


theorem run_saveCount_eq (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).saveCount =
      if mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid)
      then 0 else min mid (entries.length - mid) := by
  by_cases hguard : mid = 0 ∨ entries.length ≤ mid ∨ scratchLength < min mid (entries.length - mid)
  · rw [run_refused less scratchLength mid entries hguard, ite_eq_left hguard]
    rfl
  · simp only [run, hguard, ite_false]
    split
    · rename_i hshort
      simp only [executeUp, List.length_take]
      rw [Nat.min_eq_left (by omega : mid ≤ entries.length), Nat.min_eq_left hshort]
    · rename_i hshort
      simp only [executeDown, List.length_drop]
      exact (Nat.min_eq_right (by omega)).symm

theorem run_saveCount_le (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).saveCount ≤ scratchLength := by
  rw [run_saveCount_eq]
  split <;> omega

theorem run_gap_scratch_bounds (less : T → T → Bool) (scratchLength mid : Nat) (entries : List T) :
    (run less scratchLength mid entries).gapSource + (run less scratchLength mid entries).gapLength ≤
      scratchLength :=
  Nat.le_trans (run_gap_bounds less scratchLength mid entries).1
    (run_saveCount_le less scratchLength mid entries)

theorem run_event_bounds (less : T → T → Bool) (scratchLength mid : Nat)
    (entries : List T) (event : Event T)
    (he : event ∈ (run less scratchLength mid entries).events) :
    event.leftIndex < (entries.take mid).length ∧ event.rightIndex < (entries.drop mid).length ∧
      event.destinationIndex < entries.length := by
  obtain ⟨direction, _, valid⟩ := run_events_valid less scratchLength mid entries event he
  have hlength : (entries.take mid).length + (entries.drop mid).length = entries.length := by
    simpa only [List.length_append] using congrArg List.length (List.take_append_drop mid entries)
  exact ⟨(List.getElem?_eq_some_iff.mp valid.1.1).choose,
    (List.getElem?_eq_some_iff.mp valid.1.2.1).choose, hlength ▸ valid.2.1⟩

end RegexRel.RustMergeRuns
