module

public import RegexRel.MatchRelD1MirMemoWorkerBudget
public import RegexRel.MatchRelD1MirResidualResources

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalReg)
open RustResidualMatch (Model)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD2MirDerivative (Control recursiveMemo recursiveMemoWithConstructs recursive_frame_normal
  recursive_resolution_with_constructs_exact)
open MatchRelD2MirDerivativeCaptured (captured)
open MatchRelD3MirRawConstruct (rawRecursiveCalls raw_recursive_frame_exact runRaw)
open MatchRelD1MirResidualLayouts (FitsTable memoStride table_request_bound table_index_word)

theorem solved_derivative_has_row (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    let answered := (recursiveMemo hash).resolve memo key c
    RustResidualCache.lookup hash (key,c) answered.2 = some answered.1 := by
  dsimp only
  rw [recursive_frame_normal hash memo key c normal]
  cases found : RustResidualCache.lookup hash (key,c) memo with
  | some value => simp only [Control.run,found,captured,ite_true]
  | none => simp [Control.run,found,RustResidualCache.lookup]

/-- Identical shared structural keys at the same scalar perform a
lookup after their first evaluation, with no repeated insertion. -/
theorem shared_derivative_no_second_write (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    let solved := (recursiveMemoWithConstructs hash).resolve memo key c
    (recursiveMemoWithConstructs hash).resolve solved.2 key c = solved := by
  dsimp only
  rw [recursive_resolution_with_constructs_exact]
  let first := (recursiveMemo hash).resolve memo key c
  change (recursiveMemo hash).resolve first.2 key c = first
  rw [recursive_frame_normal hash first.2 key c normal]
  have hit : RustResidualCache.lookup hash (key,c) first.2 = some first.1 :=
    solved_derivative_has_row hash key normal c memo
  simp only [Control.run,hit,captured,ite_true]

theorem solved_partial_has_row (hash : TermKey → UInt64) (key : NormalReg)
    (c : Scalar) (memo : FormMemo) :
    let answered := (rawRecursiveCalls hash).call memo key c
    RustResidualCache.lookup hash (key,c) answered.2 = some answered.1 := by
  dsimp only
  rw [raw_recursive_frame_exact]
  cases found : RustResidualCache.lookup hash (key,c) memo with
  | some value => simp only [runRaw,found]
  | none => simp [runRaw,found,RustResidualCache.lookup]

theorem shared_partial_no_second_write (hash : TermKey → UInt64) (key : NormalReg)
    (c : Scalar) (memo : FormMemo) :
    let solved := (rawRecursiveCalls hash).call memo key c
    (rawRecursiveCalls hash).call solved.2 key c = solved := by
  let solved := (rawRecursiveCalls hash).call memo key c
  change (rawRecursiveCalls hash).call solved.2 key c = solved
  rw [raw_recursive_frame_exact hash solved.2 key c]
  have hit : RustResidualCache.lookup hash (key,c) solved.2 = some solved.1 :=
    solved_partial_has_row hash key c memo
  simp only [runRaw,hit]

/-- Scalar positions supply a finite list of key-size requirements. A
uniform cap need only hold on this reachable route. -/
def routeWeights (m : Model K) (weight : K → Nat) (key : K) : List Scalar → List Nat
  | [] => []
  | c :: rest => weight key :: routeWeights m weight (m.step key c) rest

theorem route_weights_length (m : Model K) (weight : K → Nat) (key : K) (word : List Scalar) :
    (routeWeights m weight key word).length = word.length := by
  induction word generalizing key with
  | nil => rfl
  | cons c rest ih => simp only [routeWeights,List.length_cons,ih]

theorem route_charge_sum (m : Model K) (weight : K → Nat) (key : K) (word : List Scalar) :
    routeCharge m weight key word = (routeWeights m weight key word).sum := by
  induction word generalizing key with
  | nil => rfl
  | cons c rest ih => simp only [routeCharge,routeWeights,List.sum_cons,ih]

theorem finite_route_uniform (m : Model K) (weight : K → Nat) (key : K) (word : List Scalar) (bound : Nat)
    (fit : ∀ amount ∈ routeWeights m weight key word, amount ≤ bound) :
    routeCharge m weight key word ≤ word.length * bound := by
  induction word generalizing key with
  | nil => simp [routeCharge]
  | cons c rest ih =>
    have head : weight key ≤ bound := fit _ List.mem_cons_self
    have restFits := ih (m.step key c) (fun amount positive => fit amount (List.mem_cons_of_mem _ positive))
    simp only [routeCharge,List.length_cons,Nat.succ_mul]
    omega

/-- Compose a route-based workload ceiling with a concrete reservation
policy. Overhead and allocation success remain library contracts. -/
theorem memo_policy_from_route (m : Model K) (worker : MatchRelD1MirInit.Worker) (weight : K → Nat)
    (key : K) (word : List Scalar) (bound rows initialRows requested overhead : Nat)
    (bucketsFor overheadFor : Nat → Nat)
    (routeFits : ∀ amount ∈ routeWeights m weight key word, amount ≤ bound)
    (used : rows ≤ initialRows + routeCharge m weight key word)
    (policy : ∀ peak, rows ≤ peak → requested ≤ bucketsFor peak ∧ overhead ≤ overheadFor peak)
    (signed : FitsTable (memoStride worker) (bucketsFor (initialRows + word.length * bound))
      (overheadFor (initialRows + word.length * bound))) :
    FitsTable (memoStride worker) requested overhead := by
  have upper := finite_route_uniform m weight key word bound routeFits
  have request := policy (initialRows + word.length * bound) (by omega)
  exact table_request_bound signed request.1 request.2

end RegexRel.MatchRelD1MirCallKeyBudget
