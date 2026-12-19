module

public import RegexRel.MatchRelD1MirMemoRetention

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualMatch (Model State Good keyAt)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Image Config Result walkImage)
open MatchSource (Samples)
open MatchRelD1MirIntern (Callees Laws Rep)
open MatchRelD1MirInit (Worker TwoMaps EdgeKey EdgeRep TwoResult walkTwo walk_two_preserves)

theorem route_zero (m : Model K) (key : K) (word : List Scalar) :
    routeCharge m (fun _ => 0) key word = 0 := by
  induction word generalizing key with
  | nil => rfl
  | cons c rest ih => simp only [routeCharge,Nat.zero_add,ih]

/-- Every suffix of a successful walk can only increase memo occupancy
when each checked callback retains its old entries. This gives a bound on
any already reached loop header from the final census and route ceiling. -/
theorem walk_memo_size_monotone {K Memo : Type} [DecidableEq K] (m : Model K)
    (ops : PrivateMemo m Memo) (rows : Memo → Nat) (keyOK : K → Prop)
    (preserve : ∀ key c, keyOK key → keyOK (m.step key c))
    (grow : ∀ memo key c, keyOK key → rows memo ≤ rows (ops.resolve memo key c).2)
    (image : Image) (cfg : Config) (samples : Samples) (word : List Scalar)
    (s : State K) (memo : Memo) (polls : Nat) (current : K) (out : Result K Memo)
    (good : Good m s) (present : keyAt s s.current = some current)
    (normal : keyOK current) (valid : ops.Valid memo)
    (ran : walkImage m ops image cfg samples word s memo polls = .ok out) :
    rows memo ≤ rows out.memo := by
  let inverse := fun table => rows memo - rows table
  have step (table : Memo) (key : K) (c : Scalar) (goodKey : keyOK key) :
      inverse (ops.resolve table key c).2 ≤ inverse table + 0 := by
    simpa only [inverse,Nat.add_zero] using Nat.sub_le_sub_left (grow table key c goodKey) (rows memo)
  have reached := walk_memo_charge m ops inverse (fun _ => 0) keyOK preserve step
    image cfg samples word s memo polls current out good present normal valid ran
  simp only [inverse,route_zero,Nat.sub_self,Nat.add_zero] at reached
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero reached)

theorem two_maps_memo_size_monotone {K Inner Outer Memo : Type} [DecidableEq K] (m : Model K)
    (worker : Worker) (inner : Callees K Inner) (innerLaws : Laws inner)
    (outer : Callees EdgeKey Outer) (outerLaws : Laws outer) (ops : PrivateMemo m Memo)
    (rows : Memo → Nat) (keyOK : K → Prop)
    (preserve : ∀ key c, keyOK key → keyOK (m.step key c))
    (grow : ∀ memo key c, keyOK key → rows memo ≤ rows (ops.resolve memo key c).2)
    (image : Image) (cfg : Config) (samples : Samples) (word : List Scalar) (s : TwoMaps K Inner Outer)
    (edges : List RustResidualMatch.Edge) (memo : Memo) (polls : Nat) (current : K)
    (innerOK : Rep inner s.store) (outerOK : EdgeRep outer s.outer edges)
    (good : Good m (s.project edges).model) (present : keyAt (s.project edges).model s.current = some current)
    (normal : keyOK current) (valid : ops.Valid memo)
    (out : TwoResult K Inner Outer Memo)
    (ran : walkTwo m worker inner outer ops image cfg samples word s memo polls = .ok out) :
    rows memo ≤ rows out.memo := by
  obtain ⟨next,_,_,compared⟩ := walk_two_preserves m worker inner innerLaws outer outerLaws ops image cfg
    samples word s edges memo polls innerOK outerOK out ran
  exact walk_memo_size_monotone m ops rows keyOK preserve grow image cfg samples word
    (s.project edges).model memo polls current (out.project next).model good present normal valid compared

end RegexRel.MatchRelD1MirCallKeyBudget
