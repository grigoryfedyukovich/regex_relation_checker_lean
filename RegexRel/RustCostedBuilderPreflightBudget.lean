module

public import RegexRel.RustCostedBuilderRouting

@[expose] public section

namespace RegexRel.RustCostedBuilderPreflightBudget

open RustAstAdapter (CheckedSet Expr)
open RustNfaArena
open RustIntervals (WellFormed Separated)
open RustCostedPlanner (planCost plan_cost_contract nodeWork)
open RustSourceCandidates (subexprs)
open RustCostedBuilderRouting (arenaGuardWork preflightCost)

/-- Each separated, well-formed closed interval occupies at least one
code point. This uses the raw Unicode endpoint range, including the
surrogate gap that a stored interval may cross. -/
private theorem ordered_interval_length (intervals : List Interval) (lower ceiling : Nat)
    (fits : lower ≤ ceiling+1) (ordered : Separated intervals)
    (within : ∀ interval ∈ intervals, lower ≤ interval.lo ∧ interval.lo ≤ interval.hi ∧ interval.hi ≤ ceiling) :
    intervals.length + lower ≤ ceiling+1 := by
  induction intervals generalizing lower with
  | nil => simpa using fits
  | cons first tail ih =>
    have hb := within first List.mem_cons_self
    obtain ⟨headBefore,tailOrdered⟩ := List.pairwise_cons.mp ordered
    have tailWithin : ∀ interval ∈ tail, first.hi+1 ≤ interval.lo ∧
        interval.lo ≤ interval.hi ∧ interval.hi ≤ ceiling := by
      intro interval member
      exact ⟨headBefore _ member,(within _ (List.mem_cons_of_mem _ member)).2⟩
    have bound := ih (first.hi+1) (by omega) tailOrdered tailWithin
    simp only [List.length_cons]
    omega

theorem unicode_label_length_bound (label : CheckedSet) (admitted : labelAdmitted label = true) :
    label.val.length ≤ 0x110000 := by
  unfold labelAdmitted at admitted
  have upper := List.all_eq_true.mp admitted
  have fit : ∀ interval ∈ label.val, 0 ≤ interval.lo ∧ interval.lo ≤ interval.hi ∧ interval.hi ≤ 0x10FFFF :=
    fun interval member => ⟨Nat.zero_le _,label.property.1 interval member,
      of_decide_eq_true (upper interval member)⟩
  simpa using ordered_interval_length label.val 0 0x10FFFF (by decide) label.property.2 fit

private theorem row_label_scan_bound (transitions : List Transition)
    (admitted : ∀ edge ∈ transitions, labelAdmitted edge.label = true) :
    (transitions.map fun edge => edge.label.val.length).sum ≤ 0x110000 * transitions.length := by
  induction transitions with
  | nil => simp
  | cons first tail ih =>
    have firstBound := unicode_label_length_bound first.label (admitted first List.mem_cons_self)
    have tailBound := ih (fun edge member => admitted edge (List.mem_cons_of_mem _ member))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem arena_label_scan_bound (arena : Arena)
    (admitted : ∀ row ∈ arena, ∀ edge ∈ row.transitions, labelAdmitted edge.label = true) :
    (arena.map fun row => (row.transitions.map fun edge => edge.label.val.length).sum).sum ≤
      0x110000 * edgeCount arena := by
  induction arena with
  | nil => simp [edgeCount]
  | cons first rest ih =>
    have firstBound := row_label_scan_bound first.transitions (admitted first List.mem_cons_self)
    have restBound := ih (fun row member => admitted row (List.mem_cons_of_mem _ member))
    simp only [edgeCount,List.map_cons,List.sum_cons,Nat.mul_add] at restBound ⊢
    omega

def arenaGuardBudget (resources : Resources) : Nat :=
  4 + resources.stateSlots + (2 + 0x110000) * resources.edgeSlots

theorem well_formed_arena_guard_work_bound (resources : Resources) (arena : Arena)
    (wf : ArenaWF resources arena) : arenaGuardWork arena ≤ arenaGuardBudget resources := by
  have labels := arena_label_scan_bound arena wf.labels
  have states := wf.stateSlots
  have edges := wf.edgeSlots
  simp only [arenaGuardWork,arenaGuardBudget,Nat.add_mul]
  omega

theorem well_formed_builder_preflight_cost_bound (resources : Resources) (arena : Arena) (expr : Expr)
    (fuel : Nat) (wf : ArenaWF resources arena) :
    (preflightCost resources arena expr fuel).work ≤
      ((subexprs expr).map nodeWork).sum + arenaGuardBudget resources := by
  change (planCost resources.wordMax expr).work + arenaGuardWork arena ≤ _
  rw [(plan_cost_contract resources.wordMax expr).2]
  exact Nat.add_le_add_left (well_formed_arena_guard_work_bound resources arena wf) _

end RegexRel.RustCostedBuilderPreflightBudget
