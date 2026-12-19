module

public import RegexRel.MatchRelD1MirCallKeyBudget
public import RegexRel.MatchRelD3MirRawInspect

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustAntimirovSearch (NormalReg NormalForm norm_concat_children)
open MatchRelD2MirDerivative (callKeys normal_call_smaller)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirPartial (Control RecursiveCalls collect normalizedSuffix concat_suffix_exact pinnedControl)
open MatchRelD3MirRawConstruct (computeRaw runRaw rawRecursiveCalls raw_recursive_frame_exact inspectedMemo
  rawFormWithAllConstructs)
open MatchRelD2MirRegLeaves (captured_nullable_exact)

theorem partial_collect_budget (calls : RecursiveCalls FormMemo) (keys : List Reg) (c : Scalar)
    (normal : ∀ key ∈ keys, key.Normal) (memo : FormMemo)
    (budget : ∀ child : NormalReg, child.val ∈ keys → ∀ table : FormMemo,
      (calls.call table child c).2.length ≤ table.length + sizeOf child.val) :
    (collect calls c keys normal memo).2.length ≤ memo.length + measure keys := by
  induction keys generalizing memo with
  | nil => exact le_rfl
  | cons head rest ih =>
    let key : NormalReg := ⟨head,normal head List.mem_cons_self⟩
    have first := budget key List.mem_cons_self memo
    have next := ih (fun child present => normal child (List.mem_cons_of_mem _ present))
      (calls.call memo key c).2 (fun child present => budget child (List.mem_cons_of_mem _ present))
    simp only [collect,measure_cons]
    change (collect calls c rest _ (calls.call memo key c).2).2.length ≤ _
    change (calls.call memo key c).2.length ≤ memo.length + sizeOf head at first
    omega

theorem partial_miss_budget (control : Control) (calls : RecursiveCalls FormMemo)
    (key : NormalReg) (c : Scalar) (memo : FormMemo)
    (budget : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ table : FormMemo,
      (calls.call table child c).2.length ≤ table.length + sizeOf child.val) :
    (computeRaw control calls memo key c).2.length ≤ memo.length + measure (callKeys key.val) := by
  obtain ⟨key,normal⟩ := key
  cases key with
  | null | eps | atom => exact le_rfl
  | star inner =>
    simpa [computeRaw,callKeys,measure] using
      budget ⟨inner,RustAntimirovSearch.norm_star_body _ normal⟩ (by simp [callKeys]) memo
  | alt parts => exact partial_collect_budget calls parts c _ memo budget
  | concat parts =>
    cases parts with
    | nil => exact le_rfl
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let firstKey : NormalReg := ⟨head,children head List.mem_cons_self⟩
      let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
      have tailKey : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
      have first := budget firstKey (by simp [callKeys,firstKey]) memo
      change (calls.call memo firstKey c).2.length ≤ memo.length + sizeOf head at first
      by_cases branch : nullable head = true
      · have next := budget tail (by simp [callKeys,branch,tailKey]) (calls.call memo firstKey c).2
        rw [tailKey] at next
        simp only [computeRaw,captured_nullable_exact,callKeys,branch,ite_true,measure,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        change (calls.call (calls.call memo firstKey c).2 tail c).2.length ≤ _
        omega
      · have inactive := Bool.eq_false_iff.mpr branch
        simpa only [computeRaw,captured_nullable_exact,callKeys,inactive,Bool.false_eq_true,ite_false,
          measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using first

theorem recursive_partial_budget (hash : TermKey → UInt64) (key : NormalReg) (c : Scalar) (memo : FormMemo) :
    ((rawRecursiveCalls hash).call memo key c).2.length ≤ memo.length + sizeOf key.val := by
  rw [raw_recursive_frame_exact]
  cases hit : RustResidualCache.lookup hash (key,c) memo with
  | some found =>
    simp only [runRaw,hit]
    omega
  | none =>
    have below (child : NormalReg) (present : child.val ∈ callKeys key.val) (table : FormMemo) :=
      recursive_partial_budget hash child c table
    have computed := partial_miss_budget pinnedControl (rawRecursiveCalls hash) key c memo below
    have size := additive_call_measure key.val key.property
    simp only [runRaw,hit,List.length_cons]
    omega
termination_by sizeOf key.val
decreasing_by exact (normal_call_smaller key.property present).2

/-- The actual form resolver has an additive temporary memo bound
over its member keys, irrespective of sharing or prior cache contents. -/
theorem checked_partial_budget (hash : TermKey → UInt64) (form : NormalForm) (c : Scalar) (memo : FormMemo) :
    ((inspectedMemo hash).resolve memo form c).2.length ≤ memo.length + measure form.val := by
  exact partial_collect_budget (rawRecursiveCalls hash) form.val c form.property memo
    (fun child _ table => recursive_partial_budget hash child c table)

end RegexRel.MatchRelD1MirCallKeyBudget
