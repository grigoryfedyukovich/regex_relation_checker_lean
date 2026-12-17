module

public import RegexRel.RustMergeReplay
public import RegexRel.RustDriftRunWord

@[expose] public section

/-!
# The conditional driftsort logical-merge caller

The caller either joins two deferred descriptors without touching the input,
or prepares its unflagged halves and invokes the numeric merge replay. The
quicksort implementation is an explicit pure successful-call interface. Its
capacity, recursion-limit and absent-ancestor arguments remain observable.
True flags require a separate ordered-input invariant; false flags do not
assert that the corresponding input is mathematically unordered. A source
slice split additionally requires the decoded midpoint to be in bounds.
-/

namespace RegexRel.RustLogicalMerge

universe u
variable {T : Type u}

/-- Scratch capacity, recursion limit, ancestor pivot and input slice.
The pure comparator is captured by this residual quicksort interface. -/
abbrev QuickSortFn (T : Type u) := Nat → Nat → Option T → List T → List T

/-- Natural-indexed form of `2 * (v.len() | 1).ilog2()`. -/
def quickLimit (length : Nat) : Nat := 2 * Nat.log2 (length ||| 1)

@[simp] theorem quickLimit_zero : quickLimit 0 = 0 := by decide

@[simp] theorem quickLimit_one : quickLimit 1 = 0 := by decide

def stableSort (quicksort : QuickSortFn T) (scratchLength : Nat) (entries : List T) : List T :=
  quicksort scratchLength (quickLimit entries.length) none entries

theorem stableSort_call (quicksort : QuickSortFn T) (scratchLength : Nat) (entries : List T) :
    stableSort quicksort scratchLength entries =
      quicksort scratchLength (quickLimit entries.length) none entries := rfl

def physical (scratchLength length : Nat) (leftSorted rightSorted : Bool) : Bool :=
  !decide (length ≤ scratchLength) || leftSorted || rightSorted

theorem physical_eq_false_iff (scratchLength length : Nat) (leftSorted rightSorted : Bool) :
    physical scratchLength length leftSorted rightSorted = false ↔
      length ≤ scratchLength ∧ leftSorted = false ∧ rightSorted = false := by
  cases leftSorted <;> cases rightSorted <;> simp [physical]

theorem physical_eq_true_iff (scratchLength length : Nat) (leftSorted rightSorted : Bool) :
    physical scratchLength length leftSorted rightSorted = true ↔
      scratchLength < length ∨ leftSorted = true ∨ rightSorted = true := by
  cases leftSorted <;> cases rightSorted <;> simp [physical]

def prepare (quicksort : QuickSortFn T) (scratchLength : Nat) (sorted : Bool)
    (entries : List T) : List T :=
  if sorted then entries else stableSort quicksort scratchLength entries

@[simp] theorem prepare_true (quicksort : QuickSortFn T) (scratchLength : Nat) (entries : List T) :
    prepare quicksort scratchLength true entries = entries := rfl

@[simp] theorem prepare_false (quicksort : QuickSortFn T) (scratchLength : Nat) (entries : List T) :
    prepare quicksort scratchLength false entries = stableSort quicksort scratchLength entries := rfl

def prepared (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) : List T :=
  prepare quicksort scratchLength leftSorted (entries.take mid) ++
    prepare quicksort scratchLength rightSorted (entries.drop mid)

@[simp] theorem prepared_both_sorted (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (entries : List T) : prepared quicksort scratchLength mid true true entries = entries := by
  simp [prepared]

inductive Action where
  | quickSort (start length limit : Nat)
  | merge (mid : Nat)
  deriving DecidableEq, Repr

/-- Exact call order in the physical branch. The midpoint bound makes these
slice lengths equal to the corresponding `take` and `drop` lengths. -/
def requests (length mid : Nat) (leftSorted rightSorted : Bool) : List Action :=
  (if leftSorted then [] else [.quickSort 0 mid (quickLimit mid)]) ++
    (if rightSorted then [] else [.quickSort mid (length - mid) (quickLimit (length - mid))]) ++
      [.merge mid]

theorem requests_ne_nil (length mid : Nat) (leftSorted rightSorted : Bool) :
    requests length mid leftSorted rightSorted ≠ [] := by
  cases leftSorted <;> cases rightSorted <;> simp [requests]

theorem requests_length (length mid : Nat) (leftSorted rightSorted : Bool) :
    (requests length mid leftSorted rightSorted).length =
      (if leftSorted then 0 else 1) + (if rightSorted then 0 else 1) + 1 := by
  cases leftSorted <;> cases rightSorted <;> rfl

theorem requests_last (length mid : Nat) (leftSorted rightSorted : Bool) :
    (requests length mid leftSorted rightSorted).getLast? = some (.merge mid) := by
  cases leftSorted <;> cases rightSorted <;> rfl

/-- There is exactly one merge request, after any quicksort requests. -/
theorem requests_merge_filter (length mid : Nat) (leftSorted rightSorted : Bool) :
    (requests length mid leftSorted rightSorted).filter
      (fun action => match action with | .merge _ => true | .quickSort _ _ _ => false) =
      [.merge mid] := by
  cases leftSorted <;> cases rightSorted <;> rfl

def Action.Bounded (length : Nat) : Action → Prop
  | .quickSort start count _ => start + count ≤ length
  | .merge mid => mid ≤ length

theorem requests_bounded (length mid : Nat) (leftSorted rightSorted : Bool)
    (hmid : mid ≤ length) :
    ∀ action ∈ requests length mid leftSorted rightSorted, Action.Bounded length action := by
  cases leftSorted <;> cases rightSorted <;>
    simp [requests, Action.Bounded, hmid, Nat.add_sub_of_le hmid]

structure Result (T : Type u) where
  output : List T
  length : Nat
  sorted : Bool
  actions : List Action

def run (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) : Result T :=
  if physical scratchLength entries.length leftSorted rightSorted then
    ⟨RustMergeReplay.run less scratchLength mid
      (prepared quicksort scratchLength mid leftSorted rightSorted entries),
      entries.length, true, requests entries.length mid leftSorted rightSorted⟩
  else ⟨entries, entries.length, false, []⟩

theorem run_physical (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T)
    (h : physical scratchLength entries.length leftSorted rightSorted = true) :
    run less quicksort scratchLength mid leftSorted rightSorted entries =
      ⟨RustMergeReplay.run less scratchLength mid
        (prepared quicksort scratchLength mid leftSorted rightSorted entries),
        entries.length, true, requests entries.length mid leftSorted rightSorted⟩ := by
  simp [run, h]

theorem run_lazy (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T)
    (h : physical scratchLength entries.length leftSorted rightSorted = false) :
    run less quicksort scratchLength mid leftSorted rightSorted entries =
      ⟨entries, entries.length, false, []⟩ := by
  simp [run, h]

@[simp] theorem run_length (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    (run less quicksort scratchLength mid leftSorted rightSorted entries).length = entries.length := by
  unfold run
  split <;> rfl

@[simp] theorem run_sorted (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    (run less quicksort scratchLength mid leftSorted rightSorted entries).sorted =
      physical scratchLength entries.length leftSorted rightSorted := by
  unfold run
  split <;> simp_all

theorem run_actions (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    (run less quicksort scratchLength mid leftSorted rightSorted entries).actions =
      if physical scratchLength entries.length leftSorted rightSorted then
        requests entries.length mid leftSorted rightSorted else [] := by
  unfold run
  split <;> rfl

theorem run_unsorted_iff (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength mid : Nat)
    (leftSorted rightSorted : Bool) (entries : List T) :
    (run less quicksort scratchLength mid leftSorted rightSorted entries).sorted = false ↔
      entries.length ≤ scratchLength ∧ leftSorted = false ∧ rightSorted = false := by
  rw [run_sorted, physical_eq_false_iff]

theorem run_both_sorted (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength mid : Nat) (entries : List T) :
    run less quicksort scratchLength mid true true entries =
      ⟨RustMergeReplay.run less scratchLength mid entries, entries.length, true, [.merge mid]⟩ := by
  simp [run, physical, requests]

theorem run_actions_empty_iff (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T) :
    (run less quicksort scratchLength mid leftSorted rightSorted entries).actions = [] ↔
      physical scratchLength entries.length leftSorted rightSorted = false := by
  rw [run_actions]
  cases hp : physical scratchLength entries.length leftSorted rightSorted <;>
    simp [requests_ne_nil]

theorem run_actions_bounded (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T)
    (hmid : mid ≤ entries.length) :
    ∀ action ∈ (run less quicksort scratchLength mid leftSorted rightSorted entries).actions,
      Action.Bounded entries.length action := by
  rw [run_actions]
  split
  · exact requests_bounded _ _ _ _ hmid
  · simp

theorem run_action_count_le (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength mid : Nat) (leftSorted rightSorted : Bool) (entries : List T) :
    (run less quicksort scratchLength mid leftSorted rightSorted entries).actions.length ≤ 3 := by
  rw [run_actions]
  split
  · rw [requests_length]
    cases leftSorted <;> cases rightSorted <;> decide
  · decide

theorem run_both_sorted_independent (less : T → T → Bool)
    (first second : QuickSortFn T) (scratchLength mid : Nat) (entries : List T) :
    run less first scratchLength mid true true entries =
      run less second scratchLength mid true true entries := by
  rw [run_both_sorted, run_both_sorted]

def Result.word (result : Result T) : RustDriftRunWord.Run :=
  RustDriftRunWord.encode result.length result.sorted

/-- The right decoded length is not inspected by this source helper. -/
def runPacked (less : T → T → Bool) (quicksort : QuickSortFn T) (scratchLength : Nat)
    (left right : RustDriftRunWord.Run) (entries : List T) : Result T :=
  run less quicksort scratchLength (RustDriftRunWord.len left).toNat
    (RustDriftRunWord.sorted left) (RustDriftRunWord.sorted right) entries

def DescriptorsConsistent (left right : RustDriftRunWord.Run) (entries : List T) : Prop :=
  (RustDriftRunWord.len left).toNat + (RustDriftRunWord.len right).toNat = entries.length

theorem descriptors_mid_bound (left right : RustDriftRunWord.Run) (entries : List T)
    (h : DescriptorsConsistent left right entries) :
    (RustDriftRunWord.len left).toNat ≤ entries.length := by
  unfold DescriptorsConsistent at h
  omega

/-- The source never reads the right length; consistency is a caller premise. -/
theorem runPacked_right_length_irrelevant (less : T → T → Bool)
    (quicksort : QuickSortFn T) (scratchLength : Nat)
    (left right other : RustDriftRunWord.Run) (entries : List T)
    (h : RustDriftRunWord.sorted right = RustDriftRunWord.sorted other) :
    runPacked less quicksort scratchLength left right entries =
      runPacked less quicksort scratchLength left other entries := by
  simp only [runPacked, h]

theorem runPacked_encode (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength leftLength rightLength : Nat) (leftSorted rightSorted : Bool)
    (entries : List T) (hl : leftLength < USize.size / 2) (hr : rightLength < USize.size / 2) :
    runPacked less quicksort scratchLength
      (RustDriftRunWord.encode leftLength leftSorted)
      (RustDriftRunWord.encode rightLength rightSorted) entries =
      run less quicksort scratchLength leftLength leftSorted rightSorted entries := by
  simp only [runPacked, RustDriftRunWord.encode_len_toNat _ _ hl,
    RustDriftRunWord.encode_sorted _ _ hl, RustDriftRunWord.encode_sorted _ _ hr]

theorem runPacked_word_len (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength : Nat) (left right : RustDriftRunWord.Run) (entries : List T)
    (hfit : entries.length < USize.size / 2) :
    (RustDriftRunWord.len
      (runPacked less quicksort scratchLength left right entries).word).toNat = entries.length := by
  simp only [Result.word, runPacked, run_length]
  exact RustDriftRunWord.encode_len_toNat _ _ hfit

theorem runPacked_word_sorted (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength : Nat) (left right : RustDriftRunWord.Run) (entries : List T)
    (hfit : entries.length < USize.size / 2) :
    RustDriftRunWord.sorted (runPacked less quicksort scratchLength left right entries).word =
      physical scratchLength entries.length
        (RustDriftRunWord.sorted left) (RustDriftRunWord.sorted right) := by
  simp only [Result.word, runPacked, run_length, run_sorted]
  exact RustDriftRunWord.encode_sorted _ _ hfit

theorem runPacked_word_raw (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength : Nat) (left right : RustDriftRunWord.Run) (entries : List T)
    (hfit : entries.length < USize.size / 2) :
    (runPacked less quicksort scratchLength left right entries).word.raw.toNat =
      2 * entries.length + if physical scratchLength entries.length
        (RustDriftRunWord.sorted left) (RustDriftRunWord.sorted right) then 1 else 0 := by
  simp only [Result.word, runPacked, run_length, run_sorted]
  exact RustDriftRunWord.encode_raw_toNat _ _ hfit

theorem runPacked_actions_bounded (less : T → T → Bool) (quicksort : QuickSortFn T)
    (scratchLength : Nat) (left right : RustDriftRunWord.Run) (entries : List T)
    (hc : DescriptorsConsistent left right entries) :
    ∀ action ∈ (runPacked less quicksort scratchLength left right entries).actions,
      Action.Bounded entries.length action := by
  exact run_actions_bounded _ _ _ _ _ _ _ (descriptors_mid_bound _ _ _ hc)

end RegexRel.RustLogicalMerge
