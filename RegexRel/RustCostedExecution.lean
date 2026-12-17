module

public import RegexRel.RustCostedResources

@[expose] public section

namespace RegexRel.RustCostedExecution

open RustSearchMachine RustSearchRegion
open RustSearchResources (fanout)
open RustSearchSideEnvelope (keyCells)
open RustCostedResources (keyPayload)

/-- A logical execution and the number of charged operations it performed. -/
structure Metered (α : Type) where
  result : α
  work : Nat

namespace Metered

def andThen (first : Metered Bool) (later : Unit → Metered Bool) : Metered Bool :=
  if first.result then
    let next := later ()
    ⟨next.result, first.work + next.work⟩
  else first

def negate (tested : Metered Bool) : Metered Bool := ⟨!tested.result, tested.work⟩

theorem andThen_result (first : Metered Bool) (later : Unit → Metered Bool) :
    (andThen first later).result = (first.result && (later ()).result) := by
  cases h : first.result <;> simp [andThen, h]

theorem andThen_bound {first : Metered Bool} {later : Unit → Metered Bool} {a b : Nat}
    (before : first.work ≤ a) (after : first.result = true → (later ()).work ≤ b) :
    (andThen first later).work ≤ a + b := by
  cases test : first.result with
  | false => exact (by simpa [andThen, test] using before.trans (Nat.le_add_right a b))
  | true => simpa [andThen, test] using Nat.add_le_add before (after test)

def all {α : Type} (test : α → Metered Bool) : List α → Metered Bool
  | [] => ⟨true, 0⟩
  | item :: rest => andThen (test item) (fun _ => all test rest)

theorem all_result {α : Type} (test : α → Metered Bool) (items : List α) :
    (all test items).result = items.all (fun item => (test item).result) := by
  induction items with
  | nil => rfl
  | cons head rest ih => simp [all, andThen_result, ih]

theorem all_bound {α : Type} (test : α → Metered Bool) (items : List α) (width : Nat)
    (each : ∀ item ∈ items, (test item).work ≤ width) :
    (all test items).work ≤ items.length * width := by
  induction items with
  | nil => simp [all]
  | cons head rest ih =>
    have first := each head (List.mem_cons_self)
    have remaining := ih (fun item member => each item (List.mem_cons_of_mem _ member))
    have bound := andThen_bound (later := fun _ => all test rest) first (fun _ => remaining)
    simpa only [all, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using bound

def pairs {α : Type} (test : α → α → Metered Bool) : List α → Metered Bool
  | [] => ⟨true, 0⟩
  | head :: rest => andThen (all (test head) rest) (fun _ => pairs test rest)

theorem pairs_result {α : Type} (test : α → α → Metered Bool) (rel : α → α → Prop)
    (testExact : ∀ a b, (test a b).result = true ↔ rel a b) (items : List α) :
    (pairs test items).result = true ↔ items.Pairwise rel := by
  induction items with
  | nil => simp [pairs]
  | cons head rest ih =>
    simp [pairs, andThen_result, all_result, Bool.and_eq_true, List.all_eq_true,
      List.pairwise_cons, testExact, ih]

theorem pairs_bound {α : Type} (test : α → α → Metered Bool) (items : List α)
    (width cost : Nat) (fits : items.length ≤ width)
    (each : ∀ a ∈ items, ∀ b ∈ items, (test a b).work ≤ cost) :
    (pairs test items).work ≤ items.length * (width * cost) := by
  induction items with
  | nil => simp [pairs]
  | cons head rest ih =>
    have short : rest.length ≤ width := by simp only [List.length_cons] at fits; omega
    have first := (all_bound (test head) rest cost
      (fun item member => each head List.mem_cons_self item (List.mem_cons_of_mem _ member))).trans
      (Nat.mul_le_mul_right cost short)
    have remaining := ih short (fun a am b bm =>
      each a (List.mem_cons_of_mem _ am) b (List.mem_cons_of_mem _ bm))
    have bound := andThen_bound (later := fun _ => pairs test rest) first (fun _ => remaining)
    simpa only [pairs, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using bound

end Metered

private theorem sameBool (a b : Bool) (equivalent : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Each recursive equality test charges one comparison of scalar indices
or one list-end test. It stops at the first decisive difference. -/
def compareIndices : List Nat → List Nat → Metered Bool
  | [], [] => ⟨true, 1⟩
  | a :: tail, b :: rest =>
    if a = b then
      let next := compareIndices tail rest
      ⟨next.result, 1 + next.work⟩
    else ⟨false, 1⟩
  | _, _ => ⟨false, 1⟩

theorem compareIndices_exact (a b : List Nat) :
    (compareIndices a b).result = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareIndices]
  | cons head tail ih =>
    cases b with
    | nil => simp [compareIndices]
    | cons other rest =>
      by_cases equal : head = other <;> simp [compareIndices, equal, ih]

theorem compareIndices_bound (a b : List Nat) : (compareIndices a b).work ≤ a.length + 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareIndices]
  | cons head tail ih =>
    cases b with
    | nil => simp [compareIndices]
    | cons other rest =>
      have next := ih rest
      by_cases equal : head = other <;> simp [compareIndices, equal] <;> omega

def compareKey : (query : Query) → Key query → Key query → Metered Bool
  | .single _, a, b => compareIndices a b
  | .product _ _ _, (a, b), (c, d) =>
    (compareIndices a c).andThen (fun _ => compareIndices b d)

theorem compareKey_exact (query : Query) (first second : Key query) :
    (compareKey query first second).result = true ↔ first = second := by
  cases query with
  | single => exact compareIndices_exact first second
  | product =>
    obtain ⟨a, b⟩ := first
    obtain ⟨c, d⟩ := second
    simp [compareKey, Metered.andThen_result, compareIndices_exact, Bool.and_eq_true]

theorem compareKey_bound (query : Query) (first second : Key query) :
    (compareKey query first second).work ≤ keyCells query first + 2 := by
  cases query with
  | single => exact (compareIndices_bound first second).trans (by simp [keyCells])
  | product =>
    obtain ⟨a, b⟩ := first
    obtain ⟨c, d⟩ := second
    have bound := Metered.andThen_bound (later := fun _ => compareIndices b d) (compareIndices_bound a c)
      (fun _ => compareIndices_bound b d)
    change ((compareIndices a c).andThen (fun _ => compareIndices b d)).work ≤ a.length + b.length + 2
    omega

def memberCost {query : Query} (cover : List (Key query)) (key : Key query) : Metered Bool :=
  (Metered.all (fun candidate => (compareKey query candidate key).negate) cover).negate

theorem memberCost_exact {query : Query} (cover : List (Key query)) (key : Key query) :
    (memberCost cover key).result = true ↔ key ∈ cover := by
  have absent : (Metered.all (fun candidate => (compareKey query candidate key).negate) cover).result =
      true ↔ key ∉ cover := by
    rw [Metered.all_result, List.all_eq_true]
    constructor
    · intro misses member
      have missed := misses key member
      change (!(compareKey query key key).result) = true at missed
      rw [(compareKey_exact query key key).mpr rfl] at missed
      cases missed
    · intro misses candidate member
      change (!(compareKey query candidate key).result) = true
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro equal
      exact misses ((compareKey_exact query candidate key).mp equal ▸ member)
  change (!(Metered.all (fun candidate => (compareKey query candidate key).negate) cover).result) =
    true ↔ key ∈ cover
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact (not_congr absent).trans not_not

private theorem member_cells {query : Query} (cover : List (Key query))
    (key : Key query) (member : key ∈ cover) : keyCells query key ≤ keyPayload cover := by
  induction cover with
  | nil => cases member
  | cons head rest ih =>
    change keyCells query key ≤ keyCells query head + keyPayload rest
    rcases List.mem_cons.mp member with rfl | inTail
    · exact Nat.le_add_right _ _
    · exact (ih inTail).trans (Nat.le_add_left _ _)

theorem memberCost_bound {query : Query} (cover : List (Key query)) (key : Key query) (width : Nat)
    (fits : ∀ candidate ∈ cover, keyCells query candidate ≤ width) :
    (memberCost cover key).work ≤ cover.length * (width + 2) := by
  apply Metered.all_bound
  intro candidate member
  exact (compareKey_bound query candidate key).trans (Nat.add_le_add_right (fits candidate member) _)

def duplicateCost {query : Query} : List (Key query) → Metered Bool :=
  Metered.pairs (fun target candidate => (compareKey query candidate target).negate)

theorem duplicateCost_exact {query : Query} (cover : List (Key query)) :
    (duplicateCost cover).result = true ↔ cover.Nodup := by
  unfold duplicateCost List.Nodup
  apply Metered.pairs_result
  intro a b
  simp [Metered.negate, Bool.not_eq_true', Bool.eq_false_iff, compareKey_exact, ne_comm]

theorem duplicateCost_bound {query : Query} (cover : List (Key query)) :
    (duplicateCost cover).work ≤ cover.length * (cover.length * (keyPayload cover + 2)) := by
  apply Metered.pairs_bound _ cover _ _ (Nat.le_refl _)
  intro a _ b member
  exact (compareKey_bound query b a).trans (Nat.add_le_add_right (member_cells cover b member) _)

/-- The pairwise index-order check faithfully reflects the existing external
validity predicate, including its comparisons between nonadjacent indices. -/
def validateSubset (count : Nat) (ids : List Nat) : Metered Bool :=
  (Metered.pairs (fun a b => ⟨decide (a < b), 1⟩) ids).andThen
    (fun _ => Metered.all (fun id => ⟨decide (id < count), 1⟩) ids)

theorem validateSubset_exact (count : Nat) (ids : List Nat) :
    (validateSubset count ids).result = RustNfaSubset.checkExternal count ids := by
  have ordered := Metered.pairs_result (fun (a b : Nat) => ⟨decide (a < b), 1⟩) (· < ·)
    (fun a b => by change decide (a < b) = true ↔ a < b; simp) ids
  apply sameBool
  simp [validateSubset, Metered.andThen_result, Metered.all_result,
    RustNfaSubset.checkExternal, Bool.and_eq_true, ordered]

theorem validateSubset_bound (count : Nat) (ids : List Nat) (width : Nat)
    (fits : ids.length ≤ width) :
    (validateSubset count ids).work ≤ ids.length * (width + 1) := by
  have order := Metered.pairs_bound (fun (a b : Nat) => ⟨decide (a < b), 1⟩) ids width 1 fits
    (fun _ _ _ _ => Nat.le_refl _)
  have range := Metered.all_bound (fun id => ⟨decide (id < count), 1⟩) ids 1
    (fun _ _ => Nat.le_refl _)
  simpa only [validateSubset, Nat.mul_add, Nat.mul_one] using
    Metered.andThen_bound (later := fun _ => Metered.all (fun id => ⟨decide (id < count), 1⟩) ids)
      order (fun _ => range)

def validateKey : (query : Query) → Key query → Metered Bool
  | .single nfa, key => validateSubset nfa.states.length key
  | .product _ left right, (a, b) =>
    (validateSubset left.states.length a).andThen (fun _ => validateSubset right.states.length b)

theorem validateKey_exact (query : Query) (key : Key query) :
    (validateKey query key).result = validKey query key := by
  cases query with
  | single => exact validateSubset_exact _ _
  | product =>
    obtain ⟨a, b⟩ := key
    simp [validateKey, Metered.andThen_result, validateSubset_exact, validKey]

theorem validateKey_bound (query : Query) (key : Key query) (width : Nat)
    (fits : keyCells query key ≤ width) :
    (validateKey query key).work ≤ keyCells query key * (width + 1) := by
  cases query with
  | single => exact validateSubset_bound _ _ width fits
  | product _ left right =>
    obtain ⟨a, b⟩ := key
    change a.length + b.length ≤ width at fits
    have leftBound := validateSubset_bound left.states.length a width (by omega)
    have rightBound := validateSubset_bound right.states.length b width (by omega)
    simpa only [validateKey, keyCells, Nat.add_mul] using
      Metered.andThen_bound (later := fun _ => validateSubset right.states.length b)
        leftBound (fun _ => rightBound)

def optionMemberCost {query : Query} (cover : List (Key query)) : Option (Key query) → Metered Bool
  | none => ⟨false, 0⟩
  | some key => memberCost cover key

theorem optionMemberCost_exact {query : Query} (cover : List (Key query)) (result : Option (Key query)) :
    (optionMemberCost cover result).result = checkMember cover result := by
  cases result with
  | none => rfl
  | some key => exact sameBool _ _ (by simp [optionMemberCost, checkMember, memberCost_exact])

def membershipLimit {query : Query} (cover : List (Key query)) : Nat :=
  cover.length * (keyPayload cover + 2)

theorem optionMemberCost_bound {query : Query} (cover : List (Key query)) (value : Option (Key query)) :
    (optionMemberCost cover value).work ≤ membershipLimit cover := by
  cases value with
  | none => exact Nat.zero_le _
  | some key => exact memberCost_bound cover key _ (member_cells cover)

/-- Checker control work counts comparisons of encoded indices, list-end
tests in key equality, and one invocation each of start, outgoing labels,
representative generation and transition. The work inside those four
subroutines uses separate units and is outside this control budget. -/
def invokeMember {query : Query} (cover : List (Key query)) (value : Option (Key query)) : Metered Bool :=
  let tested := optionMemberCost cover value
  ⟨tested.result, 1 + tested.work⟩

def rowCost {query : Query} (profile : Profile query) (cover : List (Key query))
    (key : Key query) : Metered Bool :=
  match RustSearchExpand.outgoing query key with
  | none => ⟨false, 1⟩
  | some labels =>
    let checked := Metered.all (fun letter => invokeMember cover (step query profile key letter))
      (RustSearchExpand.representatives labels)
    ⟨checked.result, 2 + checked.work⟩

theorem rowCost_exact {query : Query} (profile : Profile query) (cover : List (Key query))
    (key : Key query) : (rowCost profile cover key).result = checkRow profile cover key := by
  unfold rowCost checkRow
  cases RustSearchExpand.outgoing query key <;>
    simp [Metered.all_result, invokeMember, optionMemberCost_exact]

theorem rowCost_bound {query : Query} (profile : Profile query) (cover : List (Key query))
    (key : Key query) (valid : Valid query key) :
    (rowCost profile cover key).work ≤ 2 + fanout query * (1 + membershipLimit cover) := by
  cases gathered : RustSearchExpand.outgoing query key with
  | none => simp [rowCost, gathered] <;> omega
  | some labels =>
    have observed := (RustSearchExpand.length_bound labels).trans
      (RustSearchResources.outgoing_bound query key labels valid gathered)
    have scan := Metered.all_bound
      (fun letter => invokeMember cover (step query profile key letter))
      (RustSearchExpand.representatives labels) (1 + membershipLimit cover) (fun letter _ =>
        Nat.add_le_add_left (optionMemberCost_bound cover (step query profile key letter)) _)
    have size := scan.trans (Nat.mul_le_mul_right _ observed)
    simpa only [rowCost, gathered] using Nat.add_le_add_left size 2

def coverCost {query : Query} (profile : Profile query) (cover : List (Key query)) : Metered Bool :=
  (Metered.all (validateKey query) cover).andThen (fun _ =>
    (duplicateCost cover).andThen (fun _ =>
      (invokeMember cover (start query profile)).andThen (fun _ =>
        (memberCost cover (dead query)).andThen (fun _ =>
          Metered.all (rowCost profile cover) cover))))

theorem coverCost_exact {query : Query} (profile : Profile query) (cover : List (Key query)) :
    (coverCost profile cover).result = checkCover profile cover := by
  apply sameBool
  simp [coverCost, checkCover, Metered.andThen_result, Metered.all_result, validateKey_exact,
    rowCost_exact, invokeMember, optionMemberCost_exact, Bool.and_eq_true, and_assoc,
    duplicateCost_exact, memberCost_exact]

def coverControlLimit {query : Query} (cover : List (Key query)) : Nat :=
  let width := keyPayload cover
  let n := cover.length
  let lookup := membershipLimit cover
  n * (width * (width + 1)) +
    (n * lookup + ((1 + lookup) + (lookup + n * (2 + fanout query * (1 + lookup)))))

theorem coverCost_bound {query : Query} (profile : Profile query) (cover : List (Key query)) :
    (coverCost profile cover).work ≤ coverControlLimit cover := by
  unfold coverCost coverControlLimit
  apply Metered.andThen_bound
  · apply Metered.all_bound
    intro key member
    have width := member_cells cover key member
    exact (validateKey_bound query key _ width).trans (Nat.mul_le_mul_right _ width)
  · intro valid
    have wellFormed : ∀ key ∈ cover, Valid query key := by
      simpa [Metered.all_result, List.all_eq_true, validateKey_exact, valid_key_iff] using valid
    apply Metered.andThen_bound (duplicateCost_bound cover)
    intro _
    apply Metered.andThen_bound
    · exact Nat.add_le_add_left (optionMemberCost_bound cover (start query profile)) 1
    · intro _
      apply Metered.andThen_bound (memberCost_bound cover (dead query) _ (member_cells cover))
      intro _
      exact Metered.all_bound _ cover _ (fun key member =>
        rowCost_bound profile cover key (wellFormed key member))

/-- A complete cover check can return a verdict after preflight accepts the
proved control bound. Refusal carries no checker verdict. The budget covers
the metered traversal. Preflight's input-size scan and the internals of the
four backend invocations charged by that traversal are outside this budget. -/
def checkCoverWithControlBudget {query : Query} (profile : Profile query)
    (cover : List (Key query)) (budget : Nat) : Option Bool :=
  if coverControlLimit cover ≤ budget then some (coverCost profile cover).result else none

theorem budgeted_cover_complete {query : Query} (profile : Profile query)
    (cover : List (Key query)) (budget : Nat) :
    checkCoverWithControlBudget profile cover budget =
      if coverControlLimit cover ≤ budget then some (checkCover profile cover) else none := by
  simp only [checkCoverWithControlBudget, coverCost_exact]

theorem budgeted_cover_acceptance {query : Query} (profile : Profile query)
    (cover : List (Key query)) (budget : Nat)
    (accepted : checkCoverWithControlBudget profile cover budget = some true) :
    CoverSpec profile cover ∧ (coverCost profile cover).work ≤ budget := by
  rw [budgeted_cover_complete] at accepted
  split at accepted
  · rename_i room
    exact ⟨(checkCover_iff profile cover).mp (Option.some.inj accepted),
      (coverCost_bound profile cover).trans room⟩
  · cases accepted

theorem empty_cover_control_work {query : Query} (profile : Profile query) :
    RustCostedResources.checkerOperations ([] : List (Key query)) = 0 ∧
      (coverCost profile []).work = 1 ∧ (coverCost profile []).result = false := by
  cases initial : start query profile <;>
    simp [RustCostedResources.checkerOperations, RustCostedResources.lookup,
      keyPayload, coverCost, Metered.all, Metered.pairs, Metered.andThen,
      Metered.negate, duplicateCost, invokeMember, initial, optionMemberCost, memberCost]

/-- Exact endpoint comparisons in the insertion used by representative
ordering, including the unsuccessful comparisons preceding each insertion. -/
def insertBoundaryCost (boundary : Nat) : List Nat → Metered (List Nat)
  | [] => ⟨[boundary], 0⟩
  | first :: rest =>
    if boundary ≤ first then ⟨boundary :: first :: rest, 1⟩
    else
      let inserted := insertBoundaryCost boundary rest
      ⟨first :: inserted.result, 1 + inserted.work⟩

theorem insertBoundaryCost_exact (boundary : Nat) (items : List Nat) :
    (insertBoundaryCost boundary items).result = RustNfaRepresentatives.insertBoundary boundary items := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    by_cases ordered : boundary ≤ first <;>
      simp [insertBoundaryCost, RustNfaRepresentatives.insertBoundary, ordered, ih]

theorem insertBoundaryCost_bounds (boundary : Nat) (items : List Nat) :
    (insertBoundaryCost boundary items).result.length = items.length + 1 ∧
      (insertBoundaryCost boundary items).work ≤ items.length := by
  induction items with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons first rest ih =>
    by_cases ordered : boundary ≤ first
    · constructor
      · simp [insertBoundaryCost, ordered]
      · simp [insertBoundaryCost, ordered] <;> omega
    · constructor
      · simp [insertBoundaryCost, ordered, ih.1]
      · have remaining := ih.2
        simp [insertBoundaryCost, ordered] <;> omega

def orderBoundariesCost : List Nat → Metered (List Nat)
  | [] => ⟨[], 0⟩
  | first :: rest =>
    let sorted := orderBoundariesCost rest
    let inserted := insertBoundaryCost first sorted.result
    ⟨inserted.result, sorted.work + inserted.work⟩

theorem orderBoundariesCost_exact (items : List Nat) :
    (orderBoundariesCost items).result = RustNfaRepresentatives.sortBoundaries items := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    simp only [orderBoundariesCost, RustNfaRepresentatives.sortBoundaries, insertBoundaryCost_exact, ih]

theorem orderBoundariesCost_bounds (items : List Nat) :
    (orderBoundariesCost items).result.length = items.length ∧
      (orderBoundariesCost items).work ≤ items.length * items.length := by
  induction items with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons first rest ih =>
    have inserted := insertBoundaryCost_bounds first (orderBoundariesCost rest).result
    rw [ih.1] at inserted
    refine ⟨inserted.1, ?_⟩
    change (orderBoundariesCost rest).work + (insertBoundaryCost first (orderBoundariesCost rest).result).work
      ≤ (rest.length + 1) * (rest.length + 1)
    apply (Nat.add_le_add ih.2 inserted.2).trans
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

private theorem rawBoundaryCount (labels : List RustAstAdapter.CheckedSet) :
    (RustNfaRepresentatives.raw labels).length = 2 + 2 * RustNfaOutgoing.intervals labels := by
  have endpoints (items : List Interval) :
      (items.flatMap fun i => [i.lo, i.hi + 1]).length = 2 * items.length := by
    induction items with
    | nil => rfl
    | cons first rest ih => simp [ih]; omega
  have total : ((labels.map Subtype.val : List (List Interval)).flatten).length =
      RustNfaOutgoing.intervals labels := by
    induction labels with
    | nil => rfl
    | cons first rest ih => simp [RustNfaOutgoing.intervals] at ih ⊢
  unfold RustNfaRepresentatives.raw RustIntervals.rawBoundaries
  simp only [List.length_cons, endpoints, total]
  omega

/-- Representative generation with the insertion-sort comparisons exposed.
Interval tests and adjacent duplicate comparisons use the existing routines. -/
def representativesWithOrderCost (labels : List RustAstAdapter.CheckedSet) : Metered (List Nat) :=
  let sorted := orderBoundariesCost (RustNfaRepresentatives.raw labels)
  let deduped := RustNormalization.dedupAdjacent (· == ·) sorted.result
  ⟨deduped.filter (fun n => decide (IsScalar n) && labels.any
    (fun label => RustIntervals.containsRaw label.val n)), sorted.work⟩

theorem representatives_order_cost (labels : List RustAstAdapter.CheckedSet) :
    (representativesWithOrderCost labels).result = RustNfaRepresentatives.representatives labels ∧
      (representativesWithOrderCost labels).work ≤
        (2 + 2 * RustNfaOutgoing.intervals labels) * (2 + 2 * RustNfaOutgoing.intervals labels) := by
  constructor
  · simp only [representativesWithOrderCost, RustNfaRepresentatives.representatives,
      RustNfaRepresentatives.sortedBoundaries, orderBoundariesCost_exact]
  · have bound := (orderBoundariesCost_bounds (RustNfaRepresentatives.raw labels)).2
    simpa only [representativesWithOrderCost, rawBoundaryCount] using bound

theorem representative_order_envelope (query : Query) (key : Key query)
    (labels : List RustAstAdapter.CheckedSet) (valid : Valid query key)
    (collected : RustSearchExpand.outgoing query key = some labels) :
    (representativesWithOrderCost labels).work ≤
      RustCostedResources.representatives (RustCostedResources.querySize query) := by
  have endpoints : fanout query = 2 + 2 * (RustCostedResources.querySize query).intervals := by
    cases query <;> rfl
  have bound := RustSearchResources.outgoing_bound query key labels valid collected
  have compares := (representatives_order_cost labels).2
  have first := compares.trans (Nat.mul_le_mul bound bound)
  have extra : fanout query ≤ fanout query + (RustCostedResources.querySize query).intervals + 1 := by
    omega
  have second := first.trans (Nat.mul_le_mul_left (fanout query) extra)
  unfold RustCostedResources.representatives
  rw [← endpoints]
  exact second.trans (Nat.le_add_left _ _)

end RegexRel.RustCostedExecution
