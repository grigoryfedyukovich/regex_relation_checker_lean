module

public import RegexRel.SourceMatch.Trust.NativeGrowthPlan14
public import RegexRel.SourceMatch.Trust.NativeIntersect14
public import RegexRel.SourceMatch.Trust.NativeSubtract14

/-! Complete byte-backed calls with capacity derived from the input sizes.
The caller supplies the source words. The arena materializes them, reserves
a growth plan using only their lengths, and runs the selected pinned loop. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeGrowingCalls14

open MirNormalization14 (WordInterval project)
open NativeArenaSlots14 (first second result)
open NativeDomain14 (Slot fetch apart)
open NativeGrow14 (State)

inductive Op where
  | intersect
  | subtract
  deriving DecidableEq, Repr

def arena (left right : Nat) : NativeArena14.Space := ⟨left,right,0⟩

def upper (op : Op) (left right : Nat) : Nat :=
  match op with
  | .intersect => if left = 0 ∨ right = 0 then 0 else left+right-1
  | .subtract => left*(right+1)

def Budget (op : Op) (left right : Nat) : Prop :=
  NativeGrowthPlan14.Budget (arena left right) (upper op left right)

instance (op : Op) (left right : Nat) : Decidable (Budget op left right) := by
  unfold Budget
  infer_instance

private theorem intersect_count (left right : List WordInterval) :
    (NativeIntersect14.intersectWords left right).length ≤ left.length+right.length-1 := by
  cases left with
  | nil => simp [NativeIntersect14.intersectWords]
  | cons l ls =>
    cases right with
    | nil => simp [NativeIntersect14.intersectWords]
    | cons r rs =>
      have emits : (NativeIntersect14.commonWords l r).length ≤ 1 := by
        unfold NativeIntersect14.commonWords
        split <;> simp
      rw [NativeIntersect14.intersectWords,List.length_append]
      simp only [List.length_cons]
      by_cases advanceLeft : l.hi.val < r.hi.val
      · rw [ite_eq_left advanceLeft]
        have tail := intersect_count ls (r::rs)
        simp only [List.length_cons] at tail
        omega
      · rw [ite_eq_right advanceLeft]
        have tail := intersect_count (l::ls) rs
        simp only [List.length_cons] at tail
        omega
termination_by left.length+right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- Every iteration consumes one remaining input. With two nonempty inputs
it can consume at most the sum of lengths minus one before either is empty. -/
theorem intersect_upper (left right : List WordInterval) :
    (NativeIntersect14.intersectWords left right).length ≤ upper .intersect left.length right.length := by
  cases left with
  | nil => simp [upper,NativeIntersect14.intersectWords]
  | cons l ls =>
    cases right with
    | nil => simp [upper,NativeIntersect14.intersectWords]
    | cons r rs => simpa only [upper,List.length_cons,Nat.succ_ne_zero,false_or,ite_false] using
        intersect_count (l::ls) (r::rs)

private theorem scan_count (ending cur : MirInterval14.U32) (removed : List WordInterval) :
    (NativeSubtract14.scanWords ending cur removed).length ≤ removed.length+1 := by
  induction removed generalizing cur with
  | nil =>
    simp only [NativeSubtract14.scanWords,NativeSubtract14.finishWords,List.length_nil]
    split <;> simp
  | cons r rs ih =>
    rw [NativeSubtract14.scanWords]
    split
    · exact (ih cur).trans (by simp)
    · have first : (NativeSubtract14.beforeWords cur r).length ≤ 1 := by
        unfold NativeSubtract14.beforeWords
        split <;> simp
      have later :
          (if ending.val < (MirSubtract14.nextCursor cur r).val then []
            else NativeSubtract14.scanWords ending (MirSubtract14.nextCursor cur r) rs).length ≤ rs.length+1 := by
        split
        · simp
        · apply ih
      simp only [List.length_append,List.length_cons]
      omega

/-- Each source can emit one prefix per removal and one final remainder,
including arbitrary interval ordering and saturation at the machine bound. -/
theorem subtract_upper (left right : List WordInterval) :
    (NativeSubtract14.expected left right).length ≤ upper .subtract left.length right.length := by
  rw [← NativeSubtract14.subtractWords_length]
  induction left with
  | nil => simp [NativeSubtract14.subtractWords,upper]
  | cons l ls ih =>
    simp only [NativeSubtract14.subtractWords,upper,List.flatMap_cons,List.length_append,
      List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    have head := scan_count l.hi l.lo right
    omega

def body (op : Op) (a b : Slot) (s : State) : Option State :=
  match op with
  | .intersect => NativeIntersect14.intersect a b s
  | .subtract => NativeSubtract14.subtract a b s

def run (op : Op) (left right : List WordInterval) : Option State := do
  let layout := arena left.length right.length
  let start ← NativeGrowthPlan14.prepare layout left right (upper op left.length right.length)
  body op (first layout) (second layout) start

def graph (program : CharsetAdmission12.Program) (op : Op) (left right : List Interval) :
    Option (Except MatchRelA3Charset.SetFault (List Interval)) :=
  match op with
  | .intersect => program.intersect.val.run left right
  | .subtract => some (program.subtract.val.run left right)

structure Receipt (program : CharsetAdmission12.Program) (op : Op)
    (left right : List WordInterval) (out : State) (words : List WordInterval) : Prop where
  returned : fetch out.bytes out.slot = some words
  graphAgrees : graph program op (left.map project) (right.map project) = some (.ok (words.map project))
  preservedLeft : fetch out.bytes (first (arena left.length right.length)) = some left
  preservedRight : fetch out.bytes (second (arena left.length right.length)) = some right
  header : out.slot.place.header = (result (arena left.length right.length)).place.header
  owner : out.slot.region.owner = (result (arena left.length right.length)).region.owner
  viewOwner : out.slot.place.owner = (result (arena left.length right.length)).place.owner
  capacity : words.length ≤ out.slot.region.capacity
  bounded : words.length ≤ upper op left.length right.length

/-- A single input-size premise suffices for both allocation and execution.
All emitted words and the final allocation are determined by the run. -/
theorem run_exact (program : CharsetAdmission12.Program) {op left right}
    (budget : Budget op left.length right.length) :
    ∃ out words, run op left right = some out ∧ Receipt program op left right out words := by
  let layout := arena left.length right.length
  obtain ⟨start,prepared,slot,loadedLeft,loadedRight,empty,ready⟩ :=
    NativeGrowthPlan14.prepare_exact (s := layout) (xs := left) (ys := right)
      rfl (Nat.le_refl _) (Nat.le_refl _) budget
  have separated : apart (first layout) (second layout) ∧
      apart (first layout) start.slot ∧ apart (second layout) start.slot := by
    rw [slot]
    exact NativeArenaSlots14.separated _
  cases op with
  | intersect =>
    obtain ⟨out,ran⟩ := NativeIntersect14.attempt loadedLeft loadedRight empty separated
      (ready _ (intersect_upper left right))
    obtain ⟨got,keepLeft,keepRight⟩ := NativeIntersect14.exact loadedLeft loadedRight ran
    obtain ⟨header,owner,viewOwner⟩ := NativeIntersect14.identity ran
    have capacity := NativeIntersect14.capacity loadedLeft loadedRight ran
    have widthLeft : (left.map project).length < 2^64 := by
      have width := NativeSet14.width loadedLeft
      simp only [List.length_map]
      omega
    have widthRight : (right.map project).length < 2^64 := by
      have width := NativeSet14.width loadedRight
      simp only [List.length_map]
      omega
    refine ⟨out,NativeIntersect14.intersectWords left right,?_,got,?_,keepLeft,keepRight,
      ?_,?_,?_,capacity,intersect_upper left right⟩
    · simp [run,layout,prepared,body,ran]
    · rw [graph,program.intersect_exact,MatchRelA3Charset.pinned_intersect_exact _ _ widthLeft widthRight,
        NativeIntersect14.intersectWords_project]
    · simpa only [slot] using header
    · simpa only [slot] using owner
    · simpa only [slot] using viewOwner
  | subtract =>
    obtain ⟨out,ran,receipt⟩ := NativeSubtract14.subtract_attempt loadedLeft loadedRight empty separated
      (ready _ (subtract_upper left right))
    have bound := subtract_upper left right
    have length := NativeSubtract14.subtractWords_length left right
    refine ⟨out,NativeSubtract14.subtractWords left right,?_,receipt.returned,?_,
      receipt.left,receipt.right,?_,?_,?_,?_,length.trans_le bound⟩
    · simp [run,layout,prepared,body,ran]
    · rw [graph,program.subtract_exact,MatchRelA3Charset.pinned_subtract_exact,
        NativeSubtract14.subtractWords_project]
    · simpa only [slot] using receipt.header
    · simpa only [slot] using receipt.regionOwner
    · simpa only [slot] using receipt.viewOwner
    · exact length.trans_le receipt.capacity

structure Image (rows : List String) where
  program : CharsetAdmission12.Program
  checked : CharsetAdmission12.checkImageBodies rows Fix04.PublicPin.pinBodies = true
  decoded : CharsetAdmission12.decodeBodies Fix04.PublicPin.pinBodies = some program
  intersect : MirIntersectAdmission14.Image rows
  subtract : MirSubtractAdmission14.Image rows

def load (rows : List String) : Option (Image rows) := do
  if checked : CharsetAdmission12.checkImageBodies rows Fix04.PublicPin.pinBodies = true then
    match decoded : CharsetAdmission12.decodeBodies Fix04.PublicPin.pinBodies with
    | none => none
    | some program =>
      let intersect ← MirIntersectAdmission14.load rows
      let subtract ← MirSubtractAdmission14.load rows
      return ⟨program,checked,decoded,intersect,subtract⟩
  else none

def pinned (rows : List String) (op : Op) (left right : List WordInterval) : Option State := do
  let _ ← load rows
  run op left right

theorem pinned_exact {rows op left right} {im : Image rows} (loaded : load rows = some im)
    (budget : Budget op left.length right.length) :
    ∃ out words, pinned rows op left right = some out ∧ Receipt im.program op left right out words := by
  obtain ⟨out,words,ran,receipt⟩ := run_exact im.program budget
  exact ⟨out,words,by simp [pinned,loaded,ran],receipt⟩

theorem refuse_budget {op left right} (bad : ¬ Budget op left.length right.length) :
    run op left right = none := by
  unfold Budget at bad
  simp [run,NativeGrowthPlan14.prepare_refused (Or.inr bad)]

theorem refuse_image {rows op left right} (bad : load rows = none) :
    pinned rows op left right = none := by simp [pinned,bad]

end RegexRel.SourceMatch.Trust.NativeGrowingCalls14
