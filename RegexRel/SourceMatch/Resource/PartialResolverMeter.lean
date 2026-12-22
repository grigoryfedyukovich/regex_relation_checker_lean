module

public import RegexRel.SourceMatch.Resource.PartialPlanMeter

/-! Count each reached private memo row, same-bucket equality, raw branch
and constructor invocation. The memo is threaded through earlier siblings
and the nullable suffix before inserting the new plan. -/

public section
namespace RegexRel.SourceMatch.Resource.PartialResolverMeter

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalReg NormalForm Plan emptyCursor norm_concat_children norm_alt_children norm_star_body)
open RustResidualCache (Entry lookup)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirPartial (RecursiveCalls collect normalizedSuffix concat_suffix_exact pinnedControl)
open MatchRelD3MirRawConstruct (computeRaw runRaw rawRecursiveCalls raw_recursive_frame_exact
  inspectedMemo rawFormWithAllConstructs capturedRaw empty singleton thenAll union many)
open MatchRelD2MirDerivative (callKeys normal_call_smaller)
open MatchRelD2MirRegLeaves (capturedNullable captured_nullable_exact)
open MatchRelD3MirDag (flattenWithThen flattenCallsWithThen flatten_calls_with_then_eq captured_flatten_exact)
open PartialWork

def probe (same : K → K → Bool) (hash : K → UInt64) (key : K)
    (attempt : Nat) (rowStage equalStage : Stage) : List (Entry K V) → Meter (Option V)
  | [] => pure none
  | row :: tail => do
    charge attempt rowStage
    if row.bucket = hash key then
      charge attempt equalStage
      if same row.key key then return some row.value
    probe same hash key attempt rowStage equalStage tail

theorem probe_cost (same : K → K → Bool) (hash : K → UInt64) (key : K)
    (attempt : Nat) (rowStage equalStage : Stage) (rows : List (Entry K V)) :
    ∃ n, HasCost (probe same hash key attempt rowStage equalStage rows)
      ((rows.find? fun row => row.bucket == hash key && same row.key key).map Entry.value) n := by
  induction rows with
  | nil => exact ⟨0,HasCost.pure none⟩
  | cons row tail ih =>
    unfold probe
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    simp only [List.find?_cons]
    by_cases bucket : row.bucket = hash key
    · simp only [bucket,beq_self_eq_true,Bool.true_and,ite_true]
      apply HasCost.then ⟨1,HasCost.charge _ _⟩
      cases eq : same row.key key with
      | false => simpa [eq] using ih
      | true => simpa [eq] using ⟨0,HasCost.pure (some row.value)⟩
    · have mismatch : (row.bucket == hash key) = false := by simpa using bucket
      simpa only [bucket,mismatch,Bool.false_and,ite_false,Bool.false_eq_true] using ih

private theorem lookup_projection [DecidableEq K] (hash : K → UInt64) (key : K)
    (rows : List (Entry K V)) :
    (rows.find? fun row => row.bucket == hash key && decide (row.key = key)).map Entry.value =
      lookup hash key rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    by_cases agrees : row.bucket = hash key ∧ row.key = key
    · simp [lookup,agrees]
    · simp [lookup,agrees,ih]

private def gather (c : Scalar) :
    (keys : List Reg) → (good : ∀ r ∈ keys, r.Normal) →
    (∀ k : NormalReg, k.val ∈ keys → FormMemo → Meter (Plan × FormMemo)) →
    FormMemo → Meter (List Plan × FormMemo)
  | [], _, _, memo => pure ([],memo)
  | k :: ks, good, call, memo => do
    let (p,stored) ← call ⟨k,good k List.mem_cons_self⟩ List.mem_cons_self memo
    let (ps,final) ← gather c ks (fun r h => good r (List.mem_cons_of_mem _ h))
      (fun r h => call r (List.mem_cons_of_mem _ h)) stored
    return (p :: ps,final)

private theorem gather_cost (calls : RecursiveCalls FormMemo) (c : Scalar)
    (keys : List Reg) (good : ∀ r ∈ keys, r.Normal)
    (call : ∀ k : NormalReg, k.val ∈ keys → FormMemo → Meter (Plan × FormMemo))
    (known : ∀ k member memo, ∃ n, HasCost (call k member memo) (calls.call memo k c) n)
    (memo : FormMemo) :
    ∃ n, HasCost (gather c keys good call memo) (collect calls c keys good memo) n := by
  induction keys generalizing memo with
  | nil => exact ⟨0,HasCost.pure _⟩
  | cons k ks ih =>
    rw [gather,collect]
    apply HasCost.then (known _ List.mem_cons_self _)
    apply HasCost.then (ih _ _ (fun k h => known k (List.mem_cons_of_mem _ h)) _)
    exact ⟨0,HasCost.pure _⟩

private def rawMiss (attempt : Nat) (memo : FormMemo) (key : NormalReg) (scalar : Scalar)
    (call : ∀ child : NormalReg, child.val ∈ callKeys key.val →
      FormMemo → Meter (Plan × FormMemo)) : Meter (Plan × FormMemo) :=
  match h : key.val with
  | .null | .eps => pure (empty,memo)
  | .atom ranges => do
    if Reg.label ranges scalar = pinnedControl.atomMatchesWhen then
      charge attempt .rawConstructor
      return (singleton capturedRaw ⟨.eps,.eps⟩,memo)
    else return (empty,memo)
  | .concat [] => pure (empty,memo)
  | .concat (head :: rest) => do
    let children := norm_concat_children (head :: rest) (h ▸ key.property)
    let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
    let (first,stored) ← call ⟨head,children head List.mem_cons_self⟩
      (by simp [h,callKeys]) memo
    charge attempt .rawConstructor
    let branch := thenAll capturedRaw first tail
    if nullable : capturedNullable head = true then
      let (next,final) ← call tail
        (by
          have value : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
          simp [h,callKeys,value,← captured_nullable_exact,nullable]) stored
      charge attempt .rawConstructor
      return (union capturedRaw branch next,final)
    else return (branch,stored)
  | .alt parts => do
    let (plans,stored) ← gather scalar parts (norm_alt_children _ (h ▸ key.property))
      (fun child member => call child (by simpa [h,callKeys] using member)) memo
    charge attempt .rawConstructor
    return (many capturedRaw plans,stored)
  | .star inner => do
    let normal : (Reg.star inner).Normal := h ▸ key.property
    let (p,stored) ← call ⟨inner,norm_star_body _ normal⟩ (by simp [h,callKeys]) memo
    charge attempt .rawConstructor
    return (thenAll capturedRaw p ⟨.star inner,normal⟩,stored)

private theorem raw_miss_cost (attempt : Nat) (calls : RecursiveCalls FormMemo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar)
    (call : ∀ child : NormalReg, child.val ∈ callKeys key.val →
      FormMemo → Meter (Plan × FormMemo))
    (known : ∀ k member memo, ∃ n, HasCost (call k member memo) (calls.call memo k scalar) n) :
    ∃ n, HasCost (rawMiss attempt memo key scalar call)
      (computeRaw pinnedControl calls memo key scalar) n := by
  obtain ⟨r,normal⟩ := key
  cases r with
  | null | eps => exact ⟨0,HasCost.pure _⟩
  | atom ranges =>
    rw [rawMiss,computeRaw]
    by_cases test : Reg.label ranges scalar = pinnedControl.atomMatchesWhen
    · simp only [test,ite_true]
      apply HasCost.then ⟨1,HasCost.charge _ _⟩
      exact ⟨0,HasCost.pure _⟩
    · simp only [test,ite_false]
      exact ⟨0,HasCost.pure _⟩
  | alt parts =>
    rw [rawMiss,computeRaw]
    apply HasCost.then (gather_cost calls scalar _ _ _ (fun k h => known k _) _)
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    exact ⟨0,HasCost.pure _⟩
  | star inner =>
    rw [rawMiss,computeRaw]
    apply HasCost.then (known _ _ _)
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    exact ⟨0,HasCost.pure _⟩
  | concat parts =>
    cases parts with
    | nil => exact ⟨0,HasCost.pure _⟩
    | cons head rest =>
      rw [rawMiss,computeRaw]
      apply HasCost.then (known _ _ _)
      apply HasCost.then ⟨1,HasCost.charge _ _⟩
      by_cases nullable : capturedNullable head = true
      · simp only [nullable,dite_true,ite_true]
        apply HasCost.then (known _ _ _)
        apply HasCost.then ⟨1,HasCost.charge _ _⟩
        exact ⟨0,HasCost.pure _⟩
      · have dead : capturedNullable head = false := Bool.eq_false_iff.mpr nullable
        simp only [dead,Bool.false_eq_true,dite_false,ite_false]
        exact ⟨0,HasCost.pure _⟩

def term (hash : TermKey → UInt64) (attempt : Nat) (memo : FormMemo)
    (key : NormalReg) (scalar : Scalar) : Meter (Plan × FormMemo) := do
  charge attempt .termCall
  let cacheKey := (key,scalar)
  let cached ← probe (fun x y => decide (x = y)) hash cacheKey attempt .memoProbe .memoEquality memo
  match cached with
  | some plan => return (plan,memo)
  | none =>
    charge attempt .rawBranch
    let (plan,stored) ← rawMiss attempt memo key scalar
      (fun child _ table => term hash attempt table child scalar)
    charge attempt .memoInsert
    return (plan,⟨hash cacheKey,cacheKey,plan⟩ :: stored)
termination_by sizeOf key.val
decreasing_by exact (normal_call_smaller key.property ‹child.val ∈ callKeys key.val›).2

theorem term_cost (hash : TermKey → UInt64) (attempt : Nat) (memo : FormMemo)
    (key : NormalReg) (scalar : Scalar) :
    ∃ n, HasCost (term hash attempt memo key scalar) ((rawRecursiveCalls hash).call memo key scalar) n := by
  rw [term,raw_recursive_frame_exact,runRaw]
  apply HasCost.then ⟨1,HasCost.charge _ _⟩
  have price := probe_cost (fun x y => decide (x = y)) hash (key,scalar)
    attempt .memoProbe .memoEquality memo
  rw [lookup_projection] at price
  apply HasCost.then price
  cases lookup hash (key,scalar) memo with
  | some plan => exact ⟨0,HasCost.pure (plan,memo)⟩
  | none =>
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    apply HasCost.then (raw_miss_cost attempt (rawRecursiveCalls hash) memo key scalar _
      (fun child member table => term_cost hash attempt table child scalar))
    apply HasCost.then ⟨1,HasCost.charge _ _⟩
    exact ⟨0,HasCost.pure _⟩
termination_by sizeOf key.val
decreasing_by exact (normal_call_smaller key.property ‹child.val ∈ callKeys key.val›).2

def resolve (hash : TermKey → UInt64) (attempt : Nat) (memo : FormMemo)
    (form : NormalForm) (c : Scalar) : Meter (NormalForm × FormMemo) := do
  let (plans,stored) ← gather c form.val form.property (fun child _ table => term hash attempt table child c) memo
  charge attempt .group
  let grouped := many capturedRaw plans
  let built ← PartialPlanMeter.build attempt grouped emptyCursor
  charge attempt .flatten
  let next : NormalForm := ⟨MatchRelD3MirOrder.flatten MatchRelD3MirOrder.capturedOrder
    flattenCallsWithThen (built.after.graph,built.root),by
      intro owner present
      rw [flatten_calls_with_then_eq,captured_flatten_exact,RustPartialDag.flattenEager,
        RustPartialDag.render_mem] at present
      exact (RustPartialDag.eager_good built.after.graph built.root).2 owner present⟩
  return (next,stored)

theorem resolve_cost (hash : TermKey → UInt64) (attempt : Nat) (memo : FormMemo)
    (form : NormalForm) (c : Scalar) :
    ∃ n, HasCost (resolve hash attempt memo form c) ((inspectedMemo hash).resolve memo form c) n := by
  change ∃ n, HasCost _ (rawFormWithAllConstructs _ _ memo form c) n
  rw [resolve,rawFormWithAllConstructs]
  apply HasCost.then (gather_cost (rawRecursiveCalls hash) c _ _ _
    (fun k _ table => term_cost hash attempt table k c) _)
  apply HasCost.then ⟨1,HasCost.charge _ _⟩
  apply HasCost.then ⟨_,PartialPlanMeter.build_cost _ _ _⟩
  apply HasCost.then ⟨1,HasCost.charge _ _⟩
  exact ⟨0,HasCost.pure _⟩

end RegexRel.SourceMatch.Resource.PartialResolverMeter
