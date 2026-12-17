module

public import RegexRel.RustInsertionSort

@[expose] public section

/-!
# Source-shaped detection of an existing monotone run

The successful pure-callback model follows Rust 1.99.1 `find_existing_run`.
The first adjacent comparison fixes the direction. Subsequent adjacent
comparisons continue while their answers agree with that direction. A failed
boundary comparison is observed, but its current element is excluded from
the returned prefix. Logical indices are natural numbers; pointer, machine
arithmetic, stateful callbacks and compiled execution remain separate.
-/

namespace RegexRel.RustRunDetection

universe u v
variable {T : Type u}

structure Event (T : Type u) where
  currentIndex : Nat
  previousIndex : Nat
  current : T
  previous : T
  result : Bool
  deriving Repr

structure Result (T : Type u) where
  length : Nat
  reversed : Bool
  events : List (Event T)
  deriving Repr

/-- The direction has already been read from the first two elements. -/
def scan (less : T → T → Bool) (direction : Bool) (index : Nat)
    (previous : T) : List T → Result T
  | [] => ⟨index, direction, []⟩
  | current :: rest =>
      let answer := less current previous
      let event := Event.mk index (index - 1) current previous answer
      if answer = direction then
        let next := scan less direction (index + 1) current rest
        { next with events := event :: next.events }
      else
        ⟨index, direction, [event]⟩

/-- The initial comparison is performed once and always belongs to the trace. -/
def detect (less : T → T → Bool) : List T → Result T
  | [] => ⟨0, false, []⟩
  | [_first] => ⟨1, false, []⟩
  | first :: second :: rest =>
      let direction := less second first
      let next := scan less direction 2 second rest
      { next with events := Event.mk 1 0 second first direction :: next.events }

/-- Independent list specification of the accepted continuation. This is not
used to define the operational scan or its comparison trace. -/
def segment (less : T → T → Bool) (direction : Bool) (previous : T) : List T → List T
  | [] => []
  | current :: rest =>
      if less current previous = direction then
        current :: segment less direction current rest
      else []

@[simp] theorem scan_reversed (less : T → T → Bool) (direction : Bool)
    (index : Nat) (previous : T) (unread : List T) :
    (scan less direction index previous unread).reversed = direction := by
  induction unread generalizing index previous with
  | nil => rfl
  | cons current rest ih =>
      by_cases h : less current previous = direction <;> simp [scan, h, ih]

theorem scan_length (less : T → T → Bool) (direction : Bool)
    (index : Nat) (previous : T) (unread : List T) :
    (scan less direction index previous unread).length =
      index + (segment less direction previous unread).length := by
  induction unread generalizing index previous with
  | nil => simp [scan, segment]
  | cons current rest ih =>
      by_cases h : less current previous = direction <;>
        simp [scan, segment, h, ih, Nat.add_assoc, Nat.add_comm]

theorem segment_length_le (less : T → T → Bool) (direction : Bool)
    (previous : T) (unread : List T) :
    (segment less direction previous unread).length ≤ unread.length := by
  induction unread generalizing previous with
  | nil => rfl
  | cons current rest ih =>
      by_cases h : less current previous = direction <;> simp [segment, h, ih]

theorem segment_eq_take (less : T → T → Bool) (direction : Bool)
    (previous : T) (unread : List T) :
    segment less direction previous unread =
      unread.take (segment less direction previous unread).length := by
  induction unread generalizing previous with
  | nil => rfl
  | cons current rest ih =>
      by_cases h : less current previous = direction <;>
        simp [segment, h, ← ih]

theorem scan_length_bounds (less : T → T → Bool) (direction : Bool)
    (index : Nat) (previous : T) (unread : List T) :
    index ≤ (scan less direction index previous unread).length ∧
      (scan less direction index previous unread).length ≤ index + unread.length := by
  rw [scan_length]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (segment_length_le less direction previous unread) index⟩

theorem detect_length_le (less : T → T → Bool) (entries : List T) :
    (detect less entries).length ≤ entries.length := by
  cases entries with
  | nil => rfl
  | cons first tail => cases tail with
    | nil => rfl
    | cons second rest =>
        simpa only [detect, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (scan_length_bounds less (less second first) 2 second rest).2

theorem detect_length_ge_two (less : T → T → Bool) (entries : List T)
    (h : 2 ≤ entries.length) : 2 ≤ (detect less entries).length := by
  cases entries with
  | nil => simp at h
  | cons first tail => cases tail with
    | nil => simp at h
    | cons second rest => exact (scan_length_bounds less (less second first) 2 second rest).1

theorem detect_length_pos (less : T → T → Bool) (entries : List T)
    (h : 0 < entries.length) : 0 < (detect less entries).length := by
  cases entries with
  | nil => simp at h
  | cons first tail => cases tail with
    | nil => simp [detect]
    | cons second rest =>
        have := detect_length_ge_two less (first :: second :: rest) (by simp)
        omega

theorem detect_short (less : T → T → Bool) (entries : List T)
    (h : entries.length < 2) : detect less entries = ⟨entries.length, false, []⟩ := by
  cases entries with
  | nil => rfl
  | cons first tail => cases tail with
    | nil => rfl
    | cons second rest => simp only [List.length_cons] at h; omega

@[simp] theorem detect_reversed_cons_cons (less : T → T → Bool)
    (first second : T) (rest : List T) :
    (detect less (first :: second :: rest)).reversed = less second first := by
  simp only [detect, scan_reversed]

theorem detect_prefix_cons_cons (less : T → T → Bool) (first second : T) (rest : List T) :
    (first :: second :: rest).take (detect less (first :: second :: rest)).length =
      first :: second :: segment less (less second first) second rest := by
  simp only [detect, scan_length]
  rw [show 2 + (segment less (less second first) second rest).length =
    ((segment less (less second first) second rest).length + 1) + 1 by omega]
  simp only [List.take_succ_cons, ← segment_eq_take]

/-- Every accepted adjacent comparison has the chosen answer. -/
theorem segment_chain (less : T → T → Bool) (direction : Bool)
    (previous : T) (unread : List T) :
    (previous :: segment less direction previous unread).IsChain
      (fun a b => less b a = direction) := by
  induction unread generalizing previous with
  | nil => simp [segment]
  | cons current rest ih =>
      by_cases h : less current previous = direction
      · simp [segment, h, ih]
      · simp [segment, h]

theorem segment_eq_self_of_chain (less : T → T → Bool) (direction : Bool)
    (previous : T) (unread : List T)
    (h : (previous :: unread).IsChain (fun a b => less b a = direction)) :
    segment less direction previous unread = unread := by
  induction unread generalizing previous with
  | nil => rfl
  | cons current rest ih =>
      obtain ⟨hc, ht⟩ := List.isChain_cons_cons.mp h
      simp only [segment, hc, ite_true, ih current ht]

/-- Any full input with the first comparison's uniform direction is detected
as one run, independently of whether the callback is an ordering. -/
theorem detect_full_of_chain (less : T → T → Bool) (direction : Bool)
    (entries : List T) (hlen : 2 ≤ entries.length)
    (h : entries.IsChain (fun a b => less b a = direction)) :
    (detect less entries).length = entries.length ∧
      (detect less entries).reversed = direction := by
  cases entries with
  | nil => simp at hlen
  | cons first tail => cases tail with
    | nil => simp at hlen
    | cons second rest =>
        obtain ⟨hc, ht⟩ := List.isChain_cons_cons.mp h
        simp only [detect, hc, scan_length, scan_reversed,
          segment_eq_self_of_chain less direction second rest ht, List.length_cons]
        constructor
        · omega
        · trivial

/-- The returned prefix has uniform adjacent decisions, even for callbacks
that are not order relations. -/
theorem detect_prefix_chain (less : T → T → Bool) (entries : List T) :
    (entries.take (detect less entries).length).IsChain
      (fun a b => less b a = (detect less entries).reversed) := by
  cases entries with
  | nil => simp [detect]
  | cons first tail => cases tail with
    | nil => simp [detect]
    | cons second rest =>
        rw [detect_prefix_cons_cons, detect_reversed_cons_cons, List.isChain_cons_cons]
        exact ⟨rfl, segment_chain less (less second first) second rest⟩

/-- The first excluded element gives the opposite answer. The second read
uses the predecessor in `previous :: unread`, including the empty-extension case. -/
theorem segment_boundary (less : T → T → Bool) (direction : Bool)
    (previous : T) (unread : List T)
    (h : (segment less direction previous unread).length < unread.length) :
    ∃ current predecessor,
      unread[(segment less direction previous unread).length]? = some current ∧
      (previous :: unread)[(segment less direction previous unread).length]? = some predecessor ∧
      less current predecessor ≠ direction := by
  induction unread generalizing previous with
  | nil => simp [segment] at h
  | cons next rest ih =>
      by_cases hc : less next previous = direction
      · have ht : (segment less direction next rest).length < rest.length := by
          simpa only [segment, hc, ite_true, List.length_cons, Nat.add_lt_add_iff_right] using h
        simpa only [segment, hc, ite_true, List.length_cons, List.getElem?_cons_succ] using ih next ht
      · exact ⟨next, previous, by simp [segment, hc], by simp [segment, hc], hc⟩

/-- Maximality is witnessed at the first excluded adjacent pair; that pair's
comparison is included in the trace although the current value is excluded. -/
theorem detect_boundary (less : T → T → Bool) (entries : List T)
    (h : (detect less entries).length < entries.length) :
    ∃ current previous,
      entries[(detect less entries).length]? = some current ∧
      entries[(detect less entries).length - 1]? = some previous ∧
      less current previous ≠ (detect less entries).reversed := by
  cases entries with
  | nil => simp [detect] at h
  | cons first tail => cases tail with
    | nil => simp [detect] at h
    | cons second rest =>
        have ht : (segment less (less second first) second rest).length < rest.length := by
          simp only [detect, scan_length, List.length_cons] at h
          omega
        obtain ⟨current, previous, hc, hp, hn⟩ :=
          segment_boundary less (less second first) second rest ht
        refine ⟨current, previous, ?_, ?_, ?_⟩
        · simp only [detect, scan_length]
          rw [show 2 + (segment less (less second first) second rest).length =
            ((segment less (less second first) second rest).length + 1) + 1 by omega]
          simpa only [List.getElem?_cons_succ] using hc
        · simp only [detect, scan_length]
          rw [show 2 + (segment less (less second first) second rest).length - 1 =
            (segment less (less second first) second rest).length + 1 by omega]
          simpa only [List.getElem?_cons_succ] using hp
        · simpa only [detect_reversed_cons_cons] using hn

/-- No longer input prefix can keep the chosen adjacent direction. -/
theorem detect_maximal (less : T → T → Bool) (entries : List T) (count : Nat)
    (hbound : count ≤ entries.length)
    (hchain : (entries.take count).IsChain
      (fun a b => less b a = (detect less entries).reversed)) :
    count ≤ (detect less entries).length := by
  by_contra h
  have hlt : (detect less entries).length < count := by omega
  have hs : (detect less entries).length < entries.length := by omega
  have hn : 0 < entries.length := by omega
  have hp := detect_length_pos less entries hn
  obtain ⟨current, previous, hc, hv, hdiff⟩ := detect_boundary less entries hs
  obtain ⟨_, ec⟩ := List.getElem_of_getElem? hc
  obtain ⟨_, ev⟩ := List.getElem_of_getElem? hv
  have hi : (detect less entries).length - 1 + 1 < (entries.take count).length := by
    simp only [List.length_take]
    omega
  have hr := hchain.getElem ((detect less entries).length - 1) hi
  have he : (detect less entries).length - 1 + 1 = (detect less entries).length := by omega
  simp only [List.getElem_take, he] at hr
  rw [ec, ev] at hr
  exact hdiff hr

/-- Reverse exactly the detected prefix when its first comparison was strict. -/
def orientedPrefix (less : T → T → Bool) (entries : List T) : List T :=
  if (detect less entries).reversed then
    (entries.take (detect less entries).length).reverse
  else entries.take (detect less entries).length

theorem orientedPrefix_perm (less : T → T → Bool) (entries : List T) :
    (orientedPrefix less entries).Perm (entries.take (detect less entries).length) := by
  unfold orientedPrefix
  split
  · exact List.reverse_perm _
  · exact List.Perm.refl _

@[simp] theorem orientedPrefix_length (less : T → T → Bool) (entries : List T) :
    (orientedPrefix less entries).length = (detect less entries).length := by
  rw [(orientedPrefix_perm less entries).length_eq, List.length_take,
    Nat.min_eq_left (detect_length_le less entries)]

/-- All adjacent comparisons, before applying the source's stop condition. -/
def adjacentEvents (less : T → T → Bool) (index : Nat) (previous : T) :
    List T → List (Event T)
  | [] => []
  | current :: rest =>
      Event.mk index (index - 1) current previous (less current previous) ::
        adjacentEvents less (index + 1) current rest

@[simp] theorem adjacentEvents_length (less : T → T → Bool) (index : Nat)
    (previous : T) (unread : List T) :
    (adjacentEvents less index previous unread).length = unread.length := by
  induction unread generalizing index previous with
  | nil => rfl
  | cons current rest ih => simp [adjacentEvents, ih]

/-- A stopped scan includes exactly one unsuccessful boundary comparison. -/
theorem scan_events_eq_take (less : T → T → Bool) (direction : Bool) (index : Nat)
    (previous : T) (unread : List T) :
    (scan less direction index previous unread).events =
      (adjacentEvents less index previous unread).take
        (min ((segment less direction previous unread).length + 1) unread.length) := by
  induction unread generalizing index previous with
  | nil => simp [scan, adjacentEvents]
  | cons current rest ih =>
      by_cases h : less current previous = direction
      · simp only [scan, segment, adjacentEvents, h, ite_true, List.length_cons]
        rw [ih]
        rw [show min ((segment less direction current rest).length + 1 + 1) (rest.length + 1) =
          min ((segment less direction current rest).length + 1) rest.length + 1 by omega]
        rfl
      · simp [scan, segment, adjacentEvents, h]

theorem scan_comparisons (less : T → T → Bool) (direction : Bool) (index : Nat)
    (previous : T) (unread : List T) :
    (scan less direction index previous unread).events.length =
      min ((segment less direction previous unread).length + 1) unread.length := by
  rw [scan_events_eq_take, List.length_take, adjacentEvents_length,
    Nat.min_eq_left (Nat.min_le_right _ _)]

theorem detect_comparisons (less : T → T → Bool) (entries : List T) :
    (detect less entries).events.length = min (detect less entries).length (entries.length - 1) := by
  cases entries with
  | nil => simp [detect]
  | cons first tail => cases tail with
    | nil => simp [detect]
    | cons second rest =>
        simp only [detect, List.length_cons, scan_comparisons, scan_length]
        omega

/-- The complete sequence of adjacent observations before early stopping. -/
def allAdjacent (less : T → T → Bool) : List T → List (Event T)
  | [] => []
  | first :: rest => adjacentEvents less 1 first rest

/-- The entire observed trace is the initial segment of the independent
adjacent-comparison specification, including a rejected boundary when present. -/
theorem detect_events_eq_take (less : T → T → Bool) (entries : List T) :
    (detect less entries).events =
      (allAdjacent less entries).take (min (detect less entries).length (entries.length - 1)) := by
  cases entries with
  | nil => rfl
  | cons first tail => cases tail with
    | nil => rfl
    | cons second rest =>
        simp only [detect, allAdjacent, adjacentEvents, scan_length, scan_events_eq_take,
          List.length_cons]
        rw [show min (2 + (segment less (less second first) second rest).length)
            (rest.length + 1 + 1 - 1) =
          min ((segment less (less second first) second rest).length + 1) rest.length + 1 by omega]
        rfl

theorem detect_comparisons_full (less : T → T → Bool) (entries : List T)
    (h : (detect less entries).length = entries.length) :
    (detect less entries).events.length = entries.length - 1 := by
  rw [detect_comparisons, h, Nat.min_eq_right (Nat.sub_le _ _)]

theorem detect_comparisons_stopped (less : T → T → Bool) (entries : List T)
    (h : (detect less entries).length < entries.length) :
    (detect less entries).events.length = (detect less entries).length := by
  rw [detect_comparisons, Nat.min_eq_left (by omega)]

namespace Event

/-- The observation reads exactly adjacent initialized input elements and
records the callback result in its actual argument order. -/
def Valid (less : T → T → Bool) (entries : List T) (event : Event T) : Prop :=
  event.previousIndex + 1 = event.currentIndex ∧ event.currentIndex < entries.length ∧
    entries[event.currentIndex]? = some event.current ∧
    entries[event.previousIndex]? = some event.previous ∧
    event.result = less event.current event.previous

end Event

theorem adjacentEvents_valid (less : T → T → Bool) (front : List T)
    (previous : T) (unread : List T) :
    ∀ event ∈ adjacentEvents less (front.length + 1) previous unread,
      event.Valid less (front ++ previous :: unread) := by
  induction unread generalizing front previous with
  | nil => simp [adjacentEvents]
  | cons current rest ih =>
      intro event he
      simp only [adjacentEvents, List.mem_cons] at he
      rcases he with rfl | he
      · simp [Event.Valid]
      · have hr := ih (front ++ [previous]) current event
          (by simpa only [List.length_append, List.length_singleton] using he)
        simpa only [List.append_assoc, List.singleton_append] using hr

theorem scan_events_valid (less : T → T → Bool) (direction : Bool)
    (front : List T) (previous : T) (unread : List T) :
    ∀ event ∈ (scan less direction (front.length + 1) previous unread).events,
      event.Valid less (front ++ previous :: unread) := by
  intro event he
  rw [scan_events_eq_take] at he
  exact adjacentEvents_valid less front previous unread event (List.mem_of_mem_take he)

theorem detect_events_valid (less : T → T → Bool) (entries : List T) :
    ∀ event ∈ (detect less entries).events, event.Valid less entries := by
  cases entries with
  | nil => simp [detect]
  | cons first tail => cases tail with
    | nil => simp [detect]
    | cons second rest =>
        intro event he
        simp only [detect, List.mem_cons] at he
        rcases he with rfl | he
        · simp [Event.Valid]
        · simpa only [List.singleton_append] using
            scan_events_valid less (less second first) [first] second rest event he

section Keys

variable {K : Type v} [LinearOrder K]

/-- Nondecreasing inputs are detected in their entirety and left unreversed. -/
theorem detect_sorted (key : T → K) (entries : List T)
    (h : entries.Pairwise (fun a b => key a ≤ key b)) :
    (detect (RustInsertionSort.keyLess key) entries).length = entries.length ∧
      (detect (RustInsertionSort.keyLess key) entries).reversed = false := by
  by_cases hn : 2 ≤ entries.length
  · apply detect_full_of_chain _ false entries hn
    apply h.isChain.imp
    intro a b hab
    simp [RustInsertionSort.keyLess, not_lt_of_ge hab]
  · have ht : entries.length < 2 := by omega
    simp only [detect_short _ entries ht, and_self]

/-- A full strictly decreasing input is detected as one reversed run. -/
theorem detect_strictDescending (key : T → K) (entries : List T)
    (hlen : 2 ≤ entries.length) (h : entries.Pairwise (fun a b => key b < key a)) :
    (detect (RustInsertionSort.keyLess key) entries).length = entries.length ∧
      (detect (RustInsertionSort.keyLess key) entries).reversed = true := by
  apply detect_full_of_chain _ true entries hlen
  apply h.isChain.imp
  intro a b hab
  simp [RustInsertionSort.keyLess, hab]

theorem detect_prefix_sorted (key : T → K) (entries : List T)
    (h : (detect (RustInsertionSort.keyLess key) entries).reversed = false) :
    (entries.take (detect (RustInsertionSort.keyLess key) entries).length).Pairwise
      (fun a b => key a ≤ key b) := by
  let _ : IsTrans T (fun a b => key a ≤ key b) := ⟨fun _ _ _ => le_trans⟩
  apply List.isChain_iff_pairwise.mp
  apply (detect_prefix_chain (RustInsertionSort.keyLess key) entries).imp
  intro a b hab
  rw [h] at hab
  exact le_of_not_gt (by simpa [RustInsertionSort.keyLess] using hab)

theorem detect_prefix_strictDescending (key : T → K) (entries : List T)
    (h : (detect (RustInsertionSort.keyLess key) entries).reversed = true) :
    (entries.take (detect (RustInsertionSort.keyLess key) entries).length).Pairwise
      (fun a b => key b < key a) := by
  let _ : IsTrans T (fun a b => key b < key a) := ⟨fun _ _ _ hab hbc => lt_trans hbc hab⟩
  apply List.isChain_iff_pairwise.mp
  apply (detect_prefix_chain (RustInsertionSort.keyLess key) entries).imp
  intro a b hab
  rw [h] at hab
  simpa [RustInsertionSort.keyLess] using hab

theorem orientedPrefix_sorted (key : T → K) (entries : List T) :
    (orientedPrefix (RustInsertionSort.keyLess key) entries).Pairwise
      (fun a b => key a ≤ key b) := by
  unfold orientedPrefix
  split
  next h =>
    rw [List.pairwise_reverse]
    exact (detect_prefix_strictDescending key entries h).imp (fun hab => le_of_lt hab)
  next h =>
    exact detect_prefix_sorted key entries (Bool.eq_false_iff.mpr h)

/-- Filtering a strict key sequence to one key leaves at most one occurrence,
so reversing that sequence cannot change the filtered occurrence order. -/
theorem reverse_filter_key_of_strictDescending (key : T → K) (wanted : K)
    (entries : List T) (h : entries.Pairwise (fun a b => key b < key a)) :
    entries.reverse.filter (fun x => decide (key x = wanted)) =
      entries.filter (fun x => decide (key x = wanted)) := by
  rw [List.filter_reverse]
  have hp := h.filter (fun x => decide (key x = wanted))
  have hm : ∀ x ∈ entries.filter (fun x => decide (key x = wanted)), key x = wanted := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  generalize he : entries.filter (fun x => decide (key x = wanted)) = selected at hp hm ⊢
  cases selected with
  | nil => rfl
  | cons first rest => cases rest with
    | nil => rfl
    | cons second tail =>
        have hlt := (List.pairwise_cons.mp hp).1 second (by simp)
        have hf := hm first (by simp)
        have hs := hm second (by simp)
        rw [hf, hs] at hlt
        exact False.elim ((lt_irrefl wanted) hlt)

theorem orientedPrefix_filter_key (key : T → K) (wanted : K) (entries : List T) :
    (orientedPrefix (RustInsertionSort.keyLess key) entries).filter
        (fun x => decide (key x = wanted)) =
      (entries.take (detect (RustInsertionSort.keyLess key) entries).length).filter
        (fun x => decide (key x = wanted)) := by
  unfold orientedPrefix
  split
  next h =>
    exact reverse_filter_key_of_strictDescending key wanted _
      (detect_prefix_strictDescending key entries h)
  next => rfl

end Keys

end RegexRel.RustRunDetection
