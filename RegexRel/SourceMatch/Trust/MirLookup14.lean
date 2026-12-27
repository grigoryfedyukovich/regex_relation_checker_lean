module

public import RegexRel.SourceMatch.Trust.MirCharsetAdmission14
public import RegexRel.RustIntervals

/-! CharSet::contains, with live receiver-derived references, the actual
captured u32 closure operand, an explicitly bounded partition index and
the guarded predecessor access. The partition primitive uses its logical
prefix contract; for a normalized input this is the sorted partition
required by the Rust standard library. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirLookup14

open MirFrame14
open MirBorrow14 (Cell Ref)
open MirNormalization14 (WordInterval Vector project)
open MirInterval14 (U32 scalarWord)
abbrev Usize := Fin (2^64)

inductive Value where
  | scalar (c : Scalar)
  | word (w : U32)
  | endpoint (i : WordInterval)
  | reference (r : Ref)
  | closure (slot : Nat)
  | index (n : Usize)
  | flag (b : Bool)

def copyable : Value → Bool
  | .closure _ => false
  | _ => true

abbrev Locals := Frame Value

/-- Closure field 0 is a reference to the actual caller local _3.
No independent scalar value is accepted by the callback. -/
def predicate (f : Locals) (capture : Nat) (i : WordInterval) : Option Bool := do
  let .word value ← f capture | none
  let child := args [Value.closure capture,.endpoint i]
  let g ← init child 3 (.word i.lo)
  let h ← init g 4 (.word value)
  let (.word a,h) ← fetch copyable h (.move 3) | none
  let (.word b,_) ← fetch copyable h (.move 4) | none
  return decide (a.val ≤ b.val)

theorem predicate_exact (f : Locals) (k : Nat) (w : U32) (i : WordInterval)
    (captured : f k = some (.word w)) :
    predicate f k i = some (decide (i.lo.val ≤ w.val)) := by
  simp [predicate,captured,args,install,empty,init,fetch,put]

theorem predicate_missing (f : Locals) (k : Nat) (i : WordInterval)
    (missing : f k = none) : predicate f k i = none := by
  simp [predicate,missing]

def partition (f : Locals) (k : Nat) : List WordInterval → Option Nat
  | [] => some 0
  | i::xs => do
    if ← predicate f k i then return (← partition f k xs)+1 else return 0

theorem partition_exact (f : Locals) (k : Nat) (w : U32) (xs : List WordInterval)
    (captured : f k = some (.word w)) :
    partition f k xs = some (RustIntervals.partitionPoint (xs.map project) w.val) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold partition
    rw [predicate_exact f k w i captured]
    by_cases h : i.lo.val ≤ w.val
    · simp [h,ih,RustIntervals.partitionPoint,RustIntervals.startPrefix,project,Nat.add_comm]
    · simp [h,RustIntervals.partitionPoint,RustIntervals.startPrefix,project]

def partitionWord (f : Locals) (items : List WordInterval) : Option Usize := do
  let .closure slot ← f 7 | none
  let n ← partition f slot items
  if h : n < 2^64 then some ⟨n,h⟩ else none

def entry (c : Scalar) (r : Ref) : Locals :=
  put (put (args [.reference r,.scalar c]) 3 (some (.word (scalarWord c)))) 7 (some (.closure 3))

theorem partition_word_exact (c : Scalar) (r : Ref) (xs : List WordInterval)
    (width : xs.length < 2^64) :
    ∃ n : Usize, partitionWord (entry c r) xs = some n ∧
      n.val = RustIntervals.partitionPoint (xs.map project) c.val := by
  have cap : entry c r 3 = some (.word (scalarWord c)) := by simp [entry]
  have bound := RustIntervals.partitionPoint_le (xs.map project) c.val
  rw [List.length_map] at bound
  let n : Usize := ⟨RustIntervals.partitionPoint (xs.map project) c.val,by omega⟩
  refine ⟨n,?_,rfl⟩
  have cl : entry c r 7 = some (.closure 3) := by simp [entry]
  unfold partitionWord
  rw [cl]
  change (partition (entry c r) 3 xs).bind (fun k => if h : k < 2^64 then some ⟨k,h⟩ else none) = some n
  rw [partition_exact _ _ _ _ cap]
  change (if h : RustIntervals.partitionPoint (xs.map project) c.val < 2^64 then some ⟨_,h⟩ else none) = some n
  rw [dif_pos (show RustIntervals.partitionPoint (xs.map project) c.val < 2^64 by omega)]

/-- bb2--bb7: check actual insertion index; form its predecessor only
on the positive branch, then read the indexed element of the same Vec. -/
def finish (xs : List WordInterval) (value : U32) (insertion : Usize) : Option Bool :=
  if insertion.val = 0 then some false
  else do
    let pred : Usize := ⟨insertion.val-1,by omega⟩
    let i ← xs[pred.val]?
    return decide (i.hi.val ≥ value.val)

theorem finish_exact (xs : List WordInterval) (value : U32) (n : Usize)
    (within : n.val ≤ xs.length) :
    finish xs value n = some (RustIntervals.containsByIndex (xs.map project) value.val n.val) := by
  by_cases h : n.val = 0
  · simp [finish,RustIntervals.containsByIndex,h]
  · have ix : n.val-1 < xs.length := by omega
    have mapped : (xs.map project)[n.val-1]? = some (project xs[n.val-1]) := by
      rw [List.getElem?_map,List.getElem?_eq_getElem ix]
      rfl
    simp only [finish,RustIntervals.containsByIndex,h,↓reduceIte,mapped,List.getElem?_eq_getElem ix]
    rfl

def body (v : Vector) (r : Ref) (c : Scalar) : Option Bool := do
  let items ← MirBorrow14.read v r
  let f := entry c r
  let n ← partitionWord f items
  let .word value ← f 3 | none
  finish items value n

theorem body_exact (v : Vector) (r : Ref) (c : Scalar) (xs : List WordInterval)
    (live : MirBorrow14.read v r = some xs) (width : xs.length < 2^64) :
    body v r c = some (RustIntervals.test (xs.map project) c) := by
  obtain ⟨n,returned,index⟩ := partition_word_exact c r xs width
  have within := RustIntervals.partitionPoint_le (xs.map project) c.val
  rw [List.length_map,← index] at within
  have val : entry c r 3 = some (.word (scalarWord c)) := by simp [entry]
  unfold body
  rw [live]
  change (partitionWord (entry c r) xs).bind (fun n => (entry c r 3).bind (fun v =>
    match v with | .word w => finish xs w n | _ => none)) = _
  rw [returned,val]
  change finish xs (scalarWord c) n = _
  rw [finish_exact xs _ n within,index]
  exact congrArg some (RustIntervals.containsByIndex_eq (xs.map project) c.val)

theorem stale_receiver (v : Vector) (r : Ref) (c : Scalar)
    (dead : MirBorrow14.read v r = none) : body v r c = none := by
  simp [body,dead]

theorem fresh_exact (owner : Nat) (xs : List WordInterval) (c : Scalar)
    (width : xs.length < 2^64) :
    body (MirBorrow14.push (MirBorrow14.fresh owner xs) .shared)
      (MirBorrow14.handle (MirBorrow14.fresh owner xs) .shared) c =
      some (RustIntervals.test (xs.map project) c) := by
  apply body_exact _ _ _ xs _ width
  exact MirBorrow14.read_new _ _

/-- A legitimately partitioned slice admits a cut with the exact
callback truth values; the standard-library partition_point contract
therefore has a unique result. -/
theorem sorted_cut (xs : List Interval) (value : Nat)
    (sorted : xs.Pairwise (fun i j => i.lo ≤ j.lo)) :
    ∃ before after, xs = before ++ after ∧
      (∀ i ∈ before, i.lo ≤ value) ∧ (∀ i ∈ after, value < i.lo) ∧
      RustIntervals.partitionPoint xs value = before.length := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp,rfl⟩
  | cons i xs ih =>
    have h := List.pairwise_cons.mp sorted
    by_cases le : i.lo ≤ value
    · obtain ⟨before,after,split,good,bad,cut⟩ := ih h.2
      refine ⟨i::before,after,by simp [split],?_,bad,?_⟩
      · intro j mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact le
        · exact good j mem
      · simp [RustIntervals.partitionPoint,RustIntervals.startPrefix,le,Nat.add_comm]
        change RustIntervals.partitionPoint xs value = before.length at cut
        change 1 + RustIntervals.partitionPoint xs value = before.length + 1
        omega
    · have tail : ∀ j ∈ i::xs, value < j.lo := by
        intro j mem
        rcases List.mem_cons.mp mem with rfl|mem
        · omega
        · have := h.1 j mem
          omega
      exact ⟨[],i::xs,rfl,by simp,tail,by simp [RustIntervals.partitionPoint,RustIntervals.startPrefix,le]⟩

theorem normalized_sorted (xs : List Interval) (norm : RustIntervals.Normalized xs) :
    xs.Pairwise (fun i j => i.lo ≤ j.lo) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have sep := List.pairwise_cons.mp norm.2
    have wf := norm.1 i (by simp)
    refine List.pairwise_cons.mpr ⟨?_,ih ⟨?_,sep.2⟩⟩
    · intro j mem
      have := sep.1 j mem
      omega
    · intro j mem
      exact norm.1 j (List.mem_cons_of_mem _ mem)

theorem normalized_membership (v : Vector) (r : Ref) (c : Scalar) (xs : List WordInterval)
    (live : MirBorrow14.read v r = some xs) (width : xs.length < 2^64)
    (norm : RustIntervals.Normalized (xs.map project)) :
    body v r c = some true ↔ ∃ i ∈ xs.map project, i.contains c = true := by
  rw [body_exact v r c xs live width,Option.some.injEq]
  exact RustIntervals.test_normalized_iff _ _ norm

end RegexRel.SourceMatch.Trust.MirLookup14
