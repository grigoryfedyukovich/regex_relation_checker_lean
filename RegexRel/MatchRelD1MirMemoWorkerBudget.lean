module

public import RegexRel.MatchRelD1MirMemoRouteBudget

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualMatch (Model keyAt seed start_good brzozowski)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD1MirIntern (Callees Laws)
open MatchRelD1MirInit (Worker EdgeKey TwoResult executeTwoMaps twoSeed two_seed_projection
  live_seed_exact walk_two_preserves captured_initialize_rep edge_empty)
open MatchRelD3MirAntimirov (Config)
open MatchSource (Samples)

theorem actual_two_maps_memo_budget [DecidableEq K] (m : Model K)
    (worker : Worker) (inner : Callees K M) (innerLaws : Laws inner) (innerFresh : M)
    (noInner : ∀ key, inner.get innerFresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none)
    (ops : PrivateMemo m MemoType) (amount : MemoType → Nat) (weight : K → Nat) (keyOK : K → Prop)
    (preserve : ∀ key c, keyOK key → keyOK (m.step key c))
    (charge : ∀ memo key c, keyOK key → amount (ops.resolve memo key c).2 ≤ amount memo + weight key)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : MemoType)
    (normal : keyOK start) (valid : ops.Valid memo) (out : TwoResult K M T MemoType)
    (ran : executeTwoMaps m worker inner innerFresh outer outerFresh (fun key => [key]) ops
      cfg samples input start memo = .ok out) :
    amount out.memo ≤ amount memo + routeCharge m weight start (sourceWord input) := by
  let singleton : K → List K := fun key => [key]
  let initial := twoSeed worker inner innerFresh outerFresh singleton start
  have innerRep := (captured_initialize_rep worker inner innerLaws innerFresh noInner singleton
    (fun _ => rfl) start).2
  have outerRep := edge_empty outer outerFresh noOuter
  obtain ⟨edges,_,_,compared⟩ := walk_two_preserves m worker inner innerLaws outer outerLaws ops worker.loopImage
    cfg samples (sourceWord input) initial [] memo 0 innerRep outerRep out ran
  change MatchRelD3MirAntimirov.walkImage m ops worker.loopImage cfg samples (sourceWord input)
    ((twoSeed worker inner innerFresh outerFresh singleton start).project []).model memo 0 =
      .ok (out.project edges).model at compared
  rw [two_seed_projection,live_seed_exact worker inner innerFresh singleton (fun _ => rfl) start] at compared
  exact walk_memo_charge m ops amount weight keyOK preserve charge worker.loopImage cfg samples (sourceWord input)
    (seed start) memo 0 start (out.project edges).model (start_good m start) rfl normal valid compared

noncomputable def derivativeRouteCharge (key : Reg) (input : String) : Nat :=
  routeCharge brzozowski sizeOf key (sourceWord input)

noncomputable def partialRouteCharge (form : NormalForm) (input : String) : Nat :=
  routeCharge MatchRelD3MirRawConstruct.inspectedModel (fun key => measure key.val) form (sourceWord input)

theorem actual_derivative_memo_budget (hash : MemoKey → UInt64)
    (inner : Callees Reg M) (laws : Laws inner) (fresh : M) (absent : ∀ key, inner.get fresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none)
    (cfg : Config) (samples : Samples) (input : String) (start : Reg) (normal : start.Normal)
    (out : TwoResult Reg M T Memo)
    (ran : executeTwoMaps brzozowski .brzozowski inner fresh outer outerFresh (fun key => [key])
      (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash) cfg samples input start [] = .ok out) :
    out.memo.length ≤ derivativeRouteCharge start input := by
  have valid : (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash).Valid [] := by
    intro row present
    cases present
  simpa only [List.length_nil,Nat.zero_add,derivativeRouteCharge] using
    actual_two_maps_memo_budget brzozowski .brzozowski inner laws fresh absent outer outerLaws outerFresh noOuter
    (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash) List.length sizeOf Reg.Normal
    (fun key c h => RustResidualFrontier.derive_normal _ key h)
    (fun memo key c h => checked_derivative_budget hash key h c memo)
    cfg samples input start [] normal valid out ran

theorem actual_partial_memo_budget (hash : TermKey → UInt64)
    (inner : Callees NormalForm M) (laws : Laws inner) (fresh : M) (absent : ∀ key, inner.get fresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none)
    (cfg : Config) (samples : Samples) (input : String) (start : NormalForm)
    (out : TwoResult NormalForm M T FormMemo)
    (ran : executeTwoMaps MatchRelD3MirRawConstruct.inspectedModel .antimirov inner fresh outer outerFresh
      (fun key => [key]) (MatchRelD3MirRawConstruct.inspectedMemo hash) cfg samples input start [] = .ok out) :
    out.memo.length ≤ partialRouteCharge start input := by
  have valid : (MatchRelD3MirRawConstruct.inspectedMemo hash).Valid [] := by
    intro row present
    cases present
  simpa only [List.length_nil,Nat.zero_add,partialRouteCharge] using
    actual_two_maps_memo_budget MatchRelD3MirRawConstruct.inspectedModel .antimirov inner laws fresh absent
    outer outerLaws outerFresh noOuter (MatchRelD3MirRawConstruct.inspectedMemo hash) List.length
    (fun key : NormalForm => measure key.val) (fun _ => True) (fun _ _ _ => trivial)
    (fun memo key c _ => checked_partial_budget hash key c memo)
    cfg samples input start [] trivial valid out ran

end RegexRel.MatchRelD1MirCallKeyBudget
