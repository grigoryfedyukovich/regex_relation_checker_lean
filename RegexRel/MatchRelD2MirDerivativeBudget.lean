module

public import RegexRel.MatchRelD1MirCallKeyBudget
public import RegexRel.MatchRelD2MirDerivativeConstruct

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustResidualMatch (brzozowski)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD2MirDerivative (Control collect callKeys recursiveMemo recursive_frame_normal
  normal_call_smaller recursiveMemoWithConstructs recursive_resolution_with_constructs_exact)
open MatchRelD2MirDerivativeCaptured (captured)

theorem derivative_collect_budget (calls : PrivateMemo brzozowski Memo)
    (keys : List Reg) (c : Scalar) (memo : Memo)
    (budget : ∀ key ∈ keys, ∀ table : Memo, (calls.resolve table key c).2.length ≤ table.length + sizeOf key) :
    (collect calls c keys memo).2.length ≤ memo.length + measure keys := by
  induction keys generalizing memo with
  | nil => exact le_rfl
  | cons key rest ih =>
    have first := budget key List.mem_cons_self memo
    have later := ih (calls.resolve memo key c).2
      (fun child present => budget child (List.mem_cons_of_mem _ present))
    simp only [collect,measure_cons]
    omega

theorem derivative_miss_budget (control : Control) (calls : PrivateMemo brzozowski Memo)
    (key : Reg) (c : Scalar) (memo : Memo)
    (budget : ∀ child ∈ callKeys key, ∀ table : Memo,
      (calls.resolve table child c).2.length ≤ table.length + sizeOf child) :
    (control.computeMiss calls memo key c).2.length ≤ memo.length + measure (callKeys key) := by
  cases key with
  | null | eps | atom => exact le_rfl
  | star inner =>
    simpa [Control.computeMiss,callKeys,measure] using budget inner (by simp [callKeys]) memo
  | alt parts => exact derivative_collect_budget calls parts c memo budget
  | concat parts =>
    cases parts with
    | nil => exact le_rfl
    | cons head rest =>
      have first := budget head (by simp [callKeys]) memo
      by_cases branch : nullable head = true
      · have next := budget (Reg.mkConcat rest) (by simp [callKeys,branch]) (calls.resolve memo head c).2
        simp only [Control.computeMiss,callKeys,branch,ite_true,measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · have inactive := Bool.eq_false_iff.mpr branch
        simpa only [Control.computeMiss,callKeys,inactive,Bool.false_eq_true,ite_false,
          measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using first

/-- Starting from any memo, a normalized derivative adds at most the
size of its key. A lookup hit skips the current insertion and all children. -/
theorem recursive_derivative_budget (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    ((recursiveMemo hash).resolve memo key c).2.length ≤ memo.length + sizeOf key := by
  rw [recursive_frame_normal hash memo key c normal]
  by_cases hit : RustResidualCache.lookup hash (key,c) memo = none
  · have below (child : Reg) (present : child ∈ callKeys key) (table : Memo) :=
      recursive_derivative_budget hash child (normal_call_smaller normal present).1 c table
    have computed := derivative_miss_budget captured (recursiveMemo hash) key c memo below
    have size := additive_call_measure key normal
    simp only [Control.run,hit,List.length_cons]
    omega
  · cases detected : RustResidualCache.lookup hash (key,c) memo with
    | none => exact (hit detected).elim
    | some value =>
      simp only [Control.run,detected,captured,ite_true]
      omega
termination_by sizeOf key
decreasing_by exact (normal_call_smaller normal present).2

theorem checked_derivative_budget (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    ((recursiveMemoWithConstructs hash).resolve memo key c).2.length ≤ memo.length + sizeOf key := by
  rw [recursive_resolution_with_constructs_exact]
  exact recursive_derivative_budget hash key normal c memo

end RegexRel.MatchRelD1MirCallKeyBudget
