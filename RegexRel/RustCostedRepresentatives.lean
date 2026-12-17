module

public import RegexRel.RustCostedExecution

@[expose] public section

namespace RegexRel.RustCostedRepresentatives

open RustAstAdapter (CheckedSet)
open RustCostedExecution (Metered orderBoundariesCost orderBoundariesCost_exact orderBoundariesCost_bounds)

def takeStarts (value : Nat) : List Interval → Metered (List Interval)
  | [] => ⟨[],0⟩
  | first::rest =>
    if first.lo ≤ value then
      let later := takeStarts value rest
      ⟨first::later.result,1+later.work⟩
    else ⟨[],1⟩

private theorem take_starts_contract (value : Nat) (items : List Interval) :
    (takeStarts value items).result = RustIntervals.startPrefix items value ∧
    (takeStarts value items).work ≤ items.length ∧ (takeStarts value items).result.length ≤ items.length := by
  induction items with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons head tail ih =>
    by_cases goes : head.lo ≤ value
    · refine ⟨by simp [takeStarts,RustIntervals.startPrefix,List.takeWhile,goes,ih.1],?_⟩
      simp only [takeStarts,ite_eq_left goes,List.length_cons]
      exact ⟨by have h := ih.2.1; omega,Nat.succ_le_succ ih.2.2⟩
    · simp [takeStarts,RustIntervals.startPrefix,List.takeWhile,goes]

/-- The list model examines the prefix until the first start beyond the
candidate, reads the final prefix element, then tests its end. -/
def containsCost (items : List Interval) (value : Nat) : Metered Bool :=
  let starts := takeStarts value items
  match starts.result.getLast? with
  | none => ⟨false,starts.work+starts.result.length⟩
  | some interval => ⟨decide (value ≤ interval.hi),starts.work+starts.result.length+1⟩

theorem contains_contract (items : List Interval) (value : Nat) :
    (containsCost items value).result = RustIntervals.containsRaw items value ∧
    (containsCost items value).work ≤ 2*items.length+1 := by
  obtain ⟨same,work,size⟩ := take_starts_contract value items
  unfold containsCost RustIntervals.containsRaw RustIntervals.predecessor
  rw [← same]
  dsimp only
  cases (takeStarts value items).result.getLast? <;> simp <;> omega

def labelsCost (value : Nat) : List CheckedSet → Metered Bool
  | [] => ⟨false,0⟩
  | label::rest =>
    let tested := containsCost label.val value
    if tested.result then tested
    else
      let later := labelsCost value rest
      ⟨later.result,tested.work+later.work⟩

def labelLimit (labels : List CheckedSet) : Nat := 2*RustNfaOutgoing.intervals labels+labels.length

theorem label_scan_contract (value : Nat) (labels : List CheckedSet) :
    (labelsCost value labels).result = labels.any (fun label => RustIntervals.containsRaw label.val value) ∧
    (labelsCost value labels).work ≤ labelLimit labels := by
  induction labels with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons head tail ih =>
    obtain ⟨same,bounded⟩ := contains_contract head.val value
    have tailBound := ih.2
    cases test : (containsCost head.val value).result
    · constructor
      · simp [labelsCost,test,← same,ih.1]
      · simp only [labelsCost,test,Bool.false_eq_true,ite_false,labelLimit,RustNfaOutgoing.intervals,
          List.map_cons,List.sum_cons,List.length_cons] at tailBound ⊢
        omega
    · constructor
      · simp [labelsCost,test,← same]
      · simp only [labelsCost,test,ite_true,labelLimit,RustNfaOutgoing.intervals,List.map_cons,List.sum_cons,List.length_cons]
        omega

def dedupAfter (prior : Nat) : List Nat → Metered (List Nat)
  | [] => ⟨[],0⟩
  | first::rest =>
    if first == prior then
      let next := dedupAfter prior rest
      ⟨next.result,next.work+1⟩
    else
      let next := dedupAfter first rest
      ⟨first::next.result,next.work+1⟩

private theorem dedup_after_contract (prior : Nat) (items : List Nat) :
    (dedupAfter prior items).result = RustNormalization.dedupTail (· == ·) prior items ∧
    (dedupAfter prior items).work = items.length := by
  induction items generalizing prior with
  | nil => exact ⟨rfl,rfl⟩
  | cons head tail ih =>
    cases same : (head == prior) <;> simp [dedupAfter,RustNormalization.dedupTail,same,ih]

def dedupCost : List Nat → Metered (List Nat)
  | [] => ⟨[],0⟩
  | first::rest =>
    let later := dedupAfter first rest
    ⟨first::later.result,later.work⟩

theorem dedup_contract (items : List Nat) :
    (dedupCost items).result = RustNormalization.dedupAdjacent (· == ·) items ∧
    (dedupCost items).work = items.length-1 := by
  cases items with
  | nil => exact ⟨rfl,rfl⟩
  | cons head tail =>
    obtain ⟨same,work⟩ := dedup_after_contract head tail
    simp [dedupCost,RustNormalization.dedupAdjacent,same,work]

def tests (labels : List CheckedSet) (value : Nat) : Metered Bool :=
  (⟨decide (IsScalar value),1⟩ : Metered Bool).andThen (fun _ => labelsCost value labels)

private theorem tests_contract (labels : List CheckedSet) (value : Nat) :
    (tests labels value).result =
      (decide (IsScalar value) && labels.any (fun label => RustIntervals.containsRaw label.val value)) ∧
    (tests labels value).work ≤ 1+labelLimit labels := by
  obtain ⟨same,work⟩ := label_scan_contract value labels
  exact ⟨by simp [tests,Metered.andThen_result,same],Metered.andThen_bound (Nat.le_refl _) (fun _ => work)⟩

def filterCost (labels : List CheckedSet) : List Nat → Metered (List Nat)
  | [] => ⟨[],0⟩
  | first::rest =>
    let current := tests labels first
    let later := filterCost labels rest
    ⟨if current.result then first::later.result else later.result,current.work+later.work⟩

theorem filter_contract (labels : List CheckedSet) (items : List Nat) :
    (filterCost labels items).result = items.filter
      (fun n => decide (IsScalar n) && labels.any (fun label => RustIntervals.containsRaw label.val n)) ∧
    (filterCost labels items).work ≤ items.length*(1+labelLimit labels) := by
  induction items with
  | nil => simp [filterCost]
  | cons first rest ih =>
    obtain ⟨same,work⟩ := tests_contract labels first
    refine ⟨by simp only [filterCost,List.filter_cons,same,ih.1],?_⟩
    have total := Nat.add_le_add work ih.2
    simpa [filterCost,Nat.add_mul,Nat.add_comm] using total

/-- Meter boundary emission, endpoint ordering, adjacent deduplication
and the scalar and interval filter of the logical representative builder. -/
def representativesCost (labels : List CheckedSet) : Metered (List Nat) :=
  let raw := RustNfaRepresentatives.raw labels
  let ordered := orderBoundariesCost raw
  let deduped := dedupCost ordered.result
  let filtered := filterCost labels deduped.result
  ⟨filtered.result,raw.length+ordered.work+deduped.work+filtered.work⟩

theorem representative_generation_result_and_work (labels : List CheckedSet) :
    let count := (RustNfaRepresentatives.raw labels).length
    (representativesCost labels).result = RustNfaRepresentatives.representatives labels ∧
    (representativesCost labels).work ≤ count+count*count+(count-1)+count*(1+labelLimit labels) := by
  dsimp only
  let raw := RustNfaRepresentatives.raw labels
  let ordered := orderBoundariesCost raw
  let deduped := dedupCost ordered.result
  obtain ⟨orderLength,orderWork⟩ := orderBoundariesCost_bounds raw
  obtain ⟨dedupExact,dedupWork⟩ := dedup_contract ordered.result
  obtain ⟨filteredExact,filterWork⟩ := filter_contract labels deduped.result
  have dedupSize : deduped.result.length ≤ raw.length := by
    change (dedupCost ordered.result).result.length ≤ raw.length
    rw [dedupExact,← orderLength]
    exact (RustDebugFullNormalize.dedupAdjacent_sublist (· == ·) ordered.result).length_le
  constructor
  · simp only [representativesCost,RustNfaRepresentatives.representatives,RustNfaRepresentatives.sortedBoundaries]
    rw [← orderBoundariesCost_exact raw,← dedupExact,← filteredExact]
  · have bound := filterWork.trans (Nat.mul_le_mul_right _ dedupSize)
    change raw.length+ordered.work+deduped.work+(filterCost labels deduped.result).work ≤ _
    change deduped.work = _ at dedupWork
    rw [dedupWork,orderLength]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left orderWork _) _) bound

end RegexRel.RustCostedRepresentatives
