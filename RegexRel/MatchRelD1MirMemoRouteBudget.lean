module

public import RegexRel.MatchRelD2MirDerivativeBudget
public import RegexRel.MatchRelD3MirPartialBudget
public import RegexRel.MatchRelD1MirTwoMapsBackend

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualMatch (Model State Good advance advances keyAt lookup seed start_good)
open MatchRelD2MemoWalk (PrivateMemo advanceWith advance_with_exact)
open MatchRelD3MirAntimirov (Image Config Result walkImage done attempt pollExpired attempt_projects)
open MatchSource (Samples)

/-- Sum structural memo charges along the residual route. An actual run
may stop early or skip an entire charge on an outer/cache hit. -/
def routeCharge (m : Model K) (weight : K → Nat) (key : K) : List Scalar → Nat
  | [] => 0
  | c :: rest => weight key + routeCharge m weight (m.step key c) rest

theorem route_charge_uniform (m : Model K) (weight : K → Nat) (bound : Nat) (word : List Scalar)
    (key : K) (bounded : ∀ key, weight key ≤ bound) :
    routeCharge m weight key word ≤ word.length * bound := by
  induction word generalizing key with
  | nil => simp [routeCharge]
  | cons c rest ih =>
    rw [routeCharge,List.length_cons,Nat.succ_mul]
    have first := bounded key
    have later := ih (m.step key c)
    omega

theorem attempt_memo_charge {K Memo : Type} [DecidableEq K] {m : Model K}
    (ops : PrivateMemo m Memo) (amount : Memo → Nat) (weight : K → Nat)
    (cfg : Config) (s : State K) (current : K) (c : Scalar) (memo : Memo)
    (present : keyAt s s.current = some current)
    (cost : amount (ops.resolve memo current c).2 ≤ amount memo + weight current)
    (step : Option (State K)) (updated : Memo) (executed : attempt ops cfg.cap s c memo = .ok (step,updated)) :
    amount updated ≤ amount memo + weight current := by
  rw [attempt] at executed
  cases hit : lookup s.current c s.cache with
  | some id =>
    simp only [hit,Except.ok.injEq,Prod.mk.injEq] at executed
    rw [← executed.2]
    omega
  | none =>
    simp only [hit,present] at executed
    cases admitted : MatchRelD1MirIntern.runInterner MatchRelD1MirInternCaptured.antimirov
      s.states (ops.resolve memo current c).1 cfg.cap with
    | none =>
      simp only [admitted,Except.ok.injEq,Prod.mk.injEq] at executed
      simpa only [← executed.2] using cost
    | some pair =>
      cases pair
      simp only [admitted,Except.ok.injEq,Prod.mk.injEq] at executed
      simpa only [← executed.2] using cost

theorem done_memo_eq (m : Model K) (image : Image) (s : State K) (memo : Memo) (polls : Nat)
    (out : Result K Memo) (ran : done m image s memo polls = .ok out) : out.memo = memo := by
  unfold done at ran
  cases known : keyAt s s.current with
  | none => simp [known] at ran
  | some key =>
    simp only [known,Except.ok.injEq] at ran
    exact (congrArg Result.memo ran).symm

/-- The whole loop's memo-growth bound follows the semantic current key
through both a cache hit and a successful newly installed transition. -/
theorem walk_memo_charge {K Memo : Type} [DecidableEq K] (m : Model K) (ops : PrivateMemo m Memo)
    (amount : Memo → Nat) (weight : K → Nat) (keyOK : K → Prop)
    (preserve : ∀ key c, keyOK key → keyOK (m.step key c))
    (charge : ∀ memo key c, keyOK key → amount (ops.resolve memo key c).2 ≤ amount memo + weight key)
    (image : Image) (cfg : Config) (samples : Samples) (word : List Scalar)
    (s : State K) (memo : Memo) (polls : Nat) (current : K) (out : Result K Memo)
    (good : Good m s) (present : keyAt s s.current = some current)
    (normal : keyOK current) (valid : ops.Valid memo)
    (ran : walkImage m ops image cfg samples word s memo polls = .ok out) :
    amount out.memo ≤ amount memo + routeCharge m weight current word := by
  induction word generalizing s memo polls current with
  | nil =>
    rw [walkImage] at ran
    simp only [done_memo_eq m image s memo polls out ran,routeCharge,Nat.add_zero,le_refl]
  | cons c rest ih =>
    rw [walkImage] at ran
    simp only [routeCharge]
    by_cases expired : pollExpired image samples cfg.deadline polls = true
    · simp only [expired,ite_true,Except.ok.injEq] at ran
      subst out
      simp only
      omega
    · simp only [ite_eq_right expired] at ran
      by_cases fit : s.generated + image.increment ≤ cfg.wordMax
      · simp only [fit,ite_true] at ran
        let charged := {s with generated := s.generated + image.increment}
        have known : keyAt charged charged.current = some current := present
        have attempted := attempt_projects ops cfg.cap charged c memo current known
        have exactMove := advance_with_exact ops cfg.cap charged c memo valid
        cases moved : advanceWith ops cfg.cap charged c memo with
        | mk next updated =>
          have observed := attempted.trans (congrArg Except.ok moved)
          have transition : next = advance m cfg.cap charged c ∧ ops.Valid updated := by
            simpa only [moved] using exactMove
          have within := attempt_memo_charge ops amount weight cfg charged current c memo known
            (charge memo current c normal) next updated observed
          change ((attempt ops cfg.cap charged c memo) >>= _) = .ok out at ran
          rw [observed] at ran
          simp only [Bind.bind,Except.bind] at ran
          cases next with
          | none =>
            simp only [Pure.pure,Except.pure,Except.ok.injEq] at ran
            subst out
            simp only
            omega
          | some target =>
            have ⟨targetGood,targetKnown,_,_⟩ := (advances m cfg.cap charged current c good known).2 target
              transition.1.symm
            simp only [targetKnown] at ran
            by_cases dead : (m.dead (m.step current c) == image.deadWhen) = true
            · simp only [dead,ite_true] at ran
              rw [done_memo_eq m image target updated (polls + 1) out ran]
              omega
            · simp only [ite_eq_right dead] at ran
              have restBound := ih target updated (polls + 1) (m.step current c) targetGood targetKnown
                (preserve current c normal) transition.2 ran
              omega
      · simp [fit] at ran

end RegexRel.MatchRelD1MirCallKeyBudget
