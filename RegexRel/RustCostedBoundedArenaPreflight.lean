module

public import RegexRel.RustCostedBuilderPreflightBudget

@[expose] public section

namespace RegexRel.RustCostedBoundedArenaPreflight

open RustNfaArena
open RustAstAdapter (CheckedSet Expr)
open RustIntervals (WellFormed Separated)
open RustCostedExecution (Metered)
open RustCostedPlanner (planCost plan_cost_contract)
open RustCostedBuilderRouting (preflightCost builder_preflight_result_exact)
open RustNfaCompile (BuildEnvelope)

/-- A label scan stops at the first endpoint outside the supported range. -/
def scanLabel (ceiling : Nat) : List Interval → Metered Bool
  | [] => ⟨true,0⟩
  | interval::tail =>
    if interval.hi ≤ ceiling then
      let rest := scanLabel ceiling tail
      ⟨rest.result,1+rest.work⟩
    else ⟨false,1⟩

theorem label_scan_result_exact (ceiling : Nat) (intervals : List Interval) :
    (scanLabel ceiling intervals).result = intervals.all (fun entry => decide (entry.hi ≤ ceiling)) := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
    by_cases fits : first.hi ≤ ceiling <;> simp [scanLabel,fits,ih]

private theorem label_scan_work_capacity (ceiling lower : Nat) (intervals : List Interval)
    (fits : lower ≤ ceiling+1)
    (ordered : Separated intervals)
    (aligned : ∀ interval ∈ intervals, lower ≤ interval.lo ∧ interval.lo ≤ interval.hi) :
    (scanLabel ceiling intervals).work + lower ≤ ceiling+2 := by
  induction intervals generalizing lower with
  | nil => simp [scanLabel]; omega
  | cons first tail ih =>
    by_cases good : first.hi ≤ ceiling
    · have firstFits := aligned first List.mem_cons_self
      obtain ⟨before,tailOrdered⟩ := List.pairwise_cons.mp ordered
      have tailAligned : ∀ interval ∈ tail, first.hi+1 ≤ interval.lo ∧ interval.lo ≤ interval.hi :=
        fun interval member => ⟨before interval member,(aligned interval (List.mem_cons_of_mem _ member)).2⟩
      have bound := ih (first.hi+1) (by omega) tailOrdered tailAligned
      simp only [scanLabel,ite_eq_left good]
      omega
    · simp only [scanLabel,ite_eq_right good]
      omega

theorem label_scan_bounded_even_on_rejection (label : CheckedSet) :
    (scanLabel 0x10FFFF label.val).work ≤ 0x110001 := by
  simpa using label_scan_work_capacity 0x10FFFF 0 label.val (by decide) label.property.2
    (fun interval member => ⟨Nat.zero_le _,label.property.1 interval member⟩)

/-- Ordered short-circuit scan. The associated work includes one item visit
and the work of its local predicate. -/
def scanAll {α : Type} (check : α → Metered Bool) : List α → Metered Bool
  | [] => ⟨true,0⟩
  | first::rest =>
    let seen := check first
    if seen.result then
      let tail := scanAll check rest
      ⟨tail.result,1+seen.work+tail.work⟩
    else ⟨false,1+seen.work⟩

theorem scan_all_result_exact {α : Type} (check : α → Metered Bool) (items : List α) :
    (scanAll check items).result = items.all (fun item => (check item).result) := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    cases made : (check first).result <;> simp [scanAll,made,ih]

private theorem scan_all_work_sum {α : Type} (check : α → Metered Bool) (weight : α → Nat)
    (items : List α) (fits : ∀ item ∈ items, 1 + (check item).work ≤ weight item) :
    (scanAll check items).work ≤ (items.map weight).sum := by
  induction items with
  | nil => simp [scanAll]
  | cons first rest ih =>
    have head := fits first List.mem_cons_self
    have tail := ih fun item member => fits item (List.mem_cons_of_mem _ member)
    cases made : (check first).result <;> simp only [scanAll,made,Bool.false_eq_true,↓reduceIte,
      List.map_cons,List.sum_cons] <;> omega

def scanTransition (states : Nat) (edge : Transition) : Metered Bool :=
  if edge.target < states then
    let label := scanLabel 0x10FFFF edge.label.val
    ⟨label.result,1+label.work⟩
  else ⟨false,1⟩

def scanRow (states : Nat) (row : State) : Metered Bool :=
  if row.epsilon.all (fun target => decide (target < states)) then
    let edges := scanAll (scanTransition states) row.transitions
    ⟨edges.result,row.epsilon.length+edges.work⟩
  else ⟨false,row.epsilon.length⟩

theorem row_scan_result_exact (states : Nat) (row : State) :
    (scanRow states row).result =
      ((row.epsilon.all fun target => decide (target < states)) &&
        (row.transitions.all fun edge => decide (edge.target < states) && labelAdmitted edge.label)) := by
  cases seen : row.epsilon.all (fun target => decide (target < states)) with
  | false => simp [scanRow,seen]
  | true =>
    simp only [scanRow,seen,↓reduceIte,Bool.true_and,scan_all_result_exact]
    congr 1
    funext edge
    by_cases fits : edge.target < states <;>
      simp [scanTransition,fits,label_scan_result_exact,labelAdmitted]

private theorem row_scan_work_bound (states : Nat) (row : State) :
    (scanRow states row).work ≤ 0x110003 * (row.epsilon.length+row.transitions.length) := by
  have edges := scan_all_work_sum (scanTransition states) (fun _ => 0x110003) row.transitions
    (by
      intro edge _
      have bound := label_scan_bounded_even_on_rejection edge.label
      by_cases fits : edge.target < states
      · simp only [scanTransition,ite_eq_left fits]
        omega
      · simp [scanTransition,fits])
  have uniform (items : List Transition) :
      (items.map fun _ => (0x110003 : Nat)).sum = 0x110003 * items.length := by
    induction items with
    | nil => simp
    | cons first rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
      omega
  rw [uniform] at edges
  cases considered : row.epsilon.all (fun target => decide (target < states)) <;>
    simp only [scanRow,considered,Bool.false_eq_true,↓reduceIte,Nat.mul_add] <;> omega

def sizeAdmitted (resources : Resources) (arena : Arena) : Prop :=
  arena.length ≤ resources.stateSlots ∧ arena.length ≤ resources.wordMax

instance (resources : Resources) (arena : Arena) : Decidable (sizeAdmitted resources arena) :=
  inferInstanceAs (Decidable (arena.length ≤ resources.stateSlots ∧ arena.length ≤ resources.wordMax))

/-- The modeled arena residency has a constant-time outer length lookup.
Only an in-budget row vector is visited to check the total lengths of the
edge vectors. Targets and labels are visited only after that size gate. -/
def guardedArenaCost (resources : Resources) (arena : Arena) : Metered Bool :=
  if sizeAdmitted resources arena then
    if edgeCount arena ≤ resources.edgeSlots then
      let scanned := scanAll (scanRow arena.length) arena
      ⟨scanned.result,4+arena.length+scanned.work⟩
    else ⟨false,4+arena.length⟩
  else ⟨false,4⟩

theorem guarded_arena_result_exact (resources : Resources) (arena : Arena) :
    (guardedArenaCost resources arena).result = checkArena resources arena := by
  by_cases states : sizeAdmitted resources arena
  · change arena.length ≤ resources.stateSlots ∧ arena.length ≤ resources.wordMax at states
    by_cases edges : edgeCount arena ≤ resources.edgeSlots
    · simp [guardedArenaCost,sizeAdmitted,checkArena,states.1,states.2,edges,
        scan_all_result_exact,row_scan_result_exact]
    · simp [guardedArenaCost,sizeAdmitted,checkArena,states.1,states.2,edges]
  · unfold sizeAdmitted at states
    simp only [guardedArenaCost,sizeAdmitted,ite_eq_right states,checkArena]
    have refused : ¬ (arena.length ≤ resources.stateSlots ∧ arena.length ≤ resources.wordMax ∧
        edgeCount arena ≤ resources.edgeSlots) := fun all => states ⟨all.1,all.2.1⟩
    simp [refused]

private theorem row_budget_sum (arena : Arena) :
    (arena.map fun row => 1+0x110003*(row.epsilon.length+row.transitions.length)).sum =
      arena.length + 0x110003*edgeCount arena := by
  induction arena with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [edgeCount,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

def boundedArenaBudget (resources : Resources) : Nat :=
  4 + 2 * resources.stateSlots + 0x110003 * resources.edgeSlots

theorem guarded_arena_work_uniform (resources : Resources) (arena : Arena) :
    (guardedArenaCost resources arena).work ≤ boundedArenaBudget resources := by
  by_cases states : sizeAdmitted resources arena
  · have capacity := states.1
    by_cases edges : edgeCount arena ≤ resources.edgeSlots
    · have scanned := scan_all_work_sum (scanRow arena.length)
        (fun row => 1+0x110003*(row.epsilon.length+row.transitions.length)) arena
        (fun row _ => Nat.add_le_add_left (row_scan_work_bound _ row) _)
      rw [row_budget_sum] at scanned
      simp only [guardedArenaCost,ite_eq_left states,ite_eq_left edges,boundedArenaBudget]
      omega
    · simp only [guardedArenaCost,ite_eq_left states,ite_eq_right edges,boundedArenaBudget]
      omega
  · simp only [guardedArenaCost,ite_eq_right states,boundedArenaBudget]
    omega

def boundedPreflight (resources : Resources) (arena : Arena) (expr : Expr) (fuel : Nat) : Metered Bool :=
  let planned := planCost resources.wordMax expr
  let scanned := guardedArenaCost resources arena
  ⟨decide (planned.result.admitted = true ∧ planned.result.depth ≤ fuel ∧
      scanned.result = true ∧ BuildEnvelope resources arena expr),
    planned.work + scanned.work⟩

theorem bounded_preflight_exact_and_uniform (resources : Resources) (arena : Arena) (expr : Expr) (fuel : Nat) :
    (boundedPreflight resources arena expr fuel).result = (preflightCost resources arena expr fuel).result ∧
      (boundedPreflight resources arena expr fuel).work ≤ (planCost resources.wordMax expr).work +
        boundedArenaBudget resources := by
  unfold boundedPreflight
  constructor
  · simp [preflightCost,guarded_arena_result_exact]
  · exact Nat.add_le_add_left (guarded_arena_work_uniform resources arena) _

end RegexRel.RustCostedBoundedArenaPreflight
