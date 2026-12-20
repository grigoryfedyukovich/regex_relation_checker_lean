module

public import RegexRel.MatchRelG3Execution
public import RegexRel.MatchRelD3MirPartialBudget
public import RegexRel.MatchRelD2MirFromExprRefinement

/-!
# Observation of the two private memo implementations

The decoded RawForm constructors can eliminate subtrees. Therefore a
comparison of memo contents would be too strong. We prove equality after
forgetting only that private table. The public state vector, transition
table, current index, counters, faults, and clock cursor are all retained.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open MatchRelD3MirAntimirov (Config Fault Result captured walkImage attempt done pollExpired
  attempt_projects captured_done)
open MatchRelD2MemoWalk (PrivateMemo advanceWith advance_with_exact)
open RustAntimirovSearch (NormalForm sourceForm)
open RustResidualMatch (State Report Good antimirov seed keyAt advance advances start_good)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirRawConstruct (checkedMemo)
open MatchRelG3Execution (frontier)
open MatchSource (Samples)

abbrev Exit := Result NormalForm FormMemo
abbrev Table := PrivateMemo antimirov FormMemo

section
variable {K M : Type} [DecidableEq K] {m : RustResidualMatch.Model K}

def observe (x : Except Fault (Result K M)) : Except Fault (Report K × Nat) :=
  x.map fun out => (out.report,out.polls)

theorem projected_step (ops : PrivateMemo m M) (cap : Nat) (state : State K) (c : Scalar)
    (memo : M) (key : K) (current : keyAt state state.current = some key)
    (ok : ops.Valid memo) :
    ∃ memo', attempt ops cap state c memo = .ok (advance m cap state c,memo') ∧
      ops.Valid memo' := by
  obtain ⟨eq,valid⟩ := advance_with_exact ops cap state c memo ok
  exact ⟨_, by rw [attempt_projects ops cap state c memo key current, ← eq],valid⟩

omit [DecidableEq K] in
theorem finish_observe (state : State K) (memo : M) (polls : Nat) (key : K)
    (current : keyAt state state.current = some key) :
    observe (done m captured state memo polls) =
      .ok (RustResidualMatch.finish m state,polls) := by
  rw [(captured_done m state memo polls key current).1]; rfl

theorem observe_step (a : PrivateMemo m M) (cfg : Config) (samples : Samples)
    (c : Scalar) (cs : List Scalar) (state : State K) (l : M) (polls : Nat)
    (u : M) (step : Option (State K))
    (attempted : attempt a cfg.cap {state with generated := state.generated + 1} c l = .ok (step,u)) :
    observe (walkImage m a captured cfg samples (c::cs) state l polls) =
    if pollExpired captured samples cfg.deadline polls then .ok (⟨.timeout,state⟩,polls+1)
    else if state.generated + 1 ≤ cfg.wordMax then
      match (generalizing := false) step with
      | none => .ok (⟨.stateLimit,{state with generated := state.generated + 1}⟩,polls+1)
      | some next =>
        match keyAt next next.current with
        | none => .error .absentState
        | some key =>
          if m.dead key == captured.deadWhen then observe (done m captured next u (polls+1))
          else observe (walkImage m a captured cfg samples cs next u (polls+1))
    else .error .arithmeticOverflow := by
  rw [walkImage]
  simp only [show captured.increment = 1 from rfl, attempted, Bind.bind, Except.bind]
  split
  · rfl
  · split
    · cases step with
      | none => rfl
      | some next =>
        simp only
        cases keyAt next next.current with
        | none => rfl
        | some key => simp only; split <;> rfl
    · rfl

theorem memo_agree (a b : PrivateMemo m M) (cfg : Config) (samples : Samples) (word : List Scalar)
    (state : State K) (l r : M) (polls : Nat) (key : K)
    (good : Good m state) (current : keyAt state state.current = some key)
    (left : a.Valid l) (right : b.Valid r) :
    observe (walkImage m a captured cfg samples word state l polls) =
    observe (walkImage m b captured cfg samples word state r polls) := by
  induction word generalizing state l r polls key with
  | nil =>
    rw [walkImage,walkImage,finish_observe state l polls key current,finish_observe state r polls key current]
  | cons c cs ih =>
    let charged := {state with generated := state.generated + 1}
    have here : keyAt charged charged.current = some key := current
    obtain ⟨u, hu, vu⟩ := projected_step a cfg.cap charged c l key here left
    obtain ⟨v, hv, vv⟩ := projected_step b cfg.cap charged c r key here right
    rw [observe_step a _ _ _ _ _ _ _ u _ hu,observe_step b _ _ _ _ _ _ _ v _ hv]
    split
    · rfl
    · split
      · cases step : advance m cfg.cap charged c with
        | none => rfl
        | some next =>
          obtain ⟨safe,found,_⟩ := (advances m cfg.cap charged key c good here).2 next step
          simp only [found]
          split
          · rw [finish_observe _ u _ _ found,finish_observe _ v _ _ found]
          · exact ih next u v (polls+1) _ safe found vu vv
      · rfl

end

theorem checked_agree (hash : TermKey → UInt64) (cfg : Config) (samples : Samples)
    (word : List Scalar) (start : NormalForm) :
    observe (walkImage antimirov (checkedMemo hash) captured cfg samples word (seed start) [] 0) =
    observe (walkImage antimirov (frontier hash) captured cfg samples word (seed start) [] 0) :=
  memo_agree _ _ _ _ _ _ _ _ _ start (start_good _ _) rfl
    (by intro entry found; cases found) (by intro entry found; cases found)

end RegexRel.SourceMatch.Anti
