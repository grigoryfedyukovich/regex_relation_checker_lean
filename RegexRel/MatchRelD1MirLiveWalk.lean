module

public import RegexRel.MatchRelD1MirLiveStore

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model Stop keyAt)
open MatchRelD1MirIntern (Callees Laws Rep)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config Fault Result pollExpired walkImage done attempt)
open MatchSource (Samples)

structure LiveResult (K M Memo : Type) where
  stop : Stop
  live : Live K M
  memo : Memo
  polls : Nat

def LiveResult.model (result : LiveResult K M Memo) : Result K Memo :=
  ⟨⟨result.stop,result.live.model⟩,result.memo,result.polls⟩

def finishLive (m : Model K) (image : MatchRelD3MirAntimirov.Image) (state : Live K M) (memo : Memo) (polls : Nat) :
    Except Fault (LiveResult K M Memo) :=
  match keyAt state.model state.current with
  | none => .error .absentState
  | some key => .ok ⟨.decided (m.accept key == image.nullableWhen),state,memo,polls⟩

def LiveAgrees {K M Memo : Type} [DecidableEq K] (ops : Callees K M)
    (live : Except Fault (LiveResult K M Memo)) (modeled : Except Fault (Result K Memo)) : Prop :=
  live.map LiveResult.model = modeled ∧
    ∀ result, live = .ok result → Rep ops result.live.store

theorem finish_live_exact {K M Memo : Type} [DecidableEq K] (m : Model K) (image : MatchRelD3MirAntimirov.Image)
    (ops : Callees K M) (s : Live K M) (memo : Memo) (polls : Nat) (rep : Rep ops s.store) :
    LiveAgrees ops (finishLive m image s memo polls) (done m image s.model memo polls) := by
  have current : s.model.current = s.current := rfl
  cases present : keyAt s.model s.current with
  | none => simp [LiveAgrees,finishLive,done,current,present,Except.map]
  | some key =>
    simp only [LiveAgrees,finishLive,done,current,present,Except.map,LiveResult.model,eq_self,Except.ok.injEq,true_and]
    intro result same
    subst result
    exact rep

/-- Run the checked timed control over a carried map and ordered vector.
A successful result retains that actual store in its internal trace. -/
def walkLive {K M Memo : Type} [DecidableEq K] (m : Model K)
    (worker : Worker) (ops : Callees K M) (resolve : PrivateMemo m Memo)
    (image : MatchRelD3MirAntimirov.Image) (cfg : Config) (samples : Samples) :
    List Scalar → Live K M → Memo → Nat → Except Fault (LiveResult K M Memo)
  | [], state, memo, polls => finishLive m image state memo polls
  | c :: cs, state, memo, polls =>
    if pollExpired image samples cfg.deadline polls then
      .ok ⟨.timeout,state,memo,polls + 1⟩
    else
      let nextCount := state.generated + image.increment
      if nextCount ≤ cfg.wordMax then do
        let charged := {state with generated := nextCount}
        let moved ← advanceLive worker ops resolve cfg.cap charged c memo
        if moved.installed then
          match keyAt moved.after.model moved.after.current with
          | none => .error .absentState
          | some key =>
            if m.dead key == image.deadWhen then finishLive m image moved.after moved.memo (polls + 1)
            else walkLive m worker ops resolve image cfg samples cs moved.after moved.memo (polls + 1)
        else return ⟨.stateLimit,moved.after,moved.memo,polls + 1⟩
      else .error .arithmeticOverflow

/-- The persistent map is carried through every reached attempt. Its
inverse-index relation is preserved at every successful projected stop.
All timing and counter-abort decisions agree independently of the map. -/
theorem live_walk_exact {K M Memo : Type} [DecidableEq K] (m : Model K)
    (worker : Worker) (ops : Callees K M) (laws : Laws ops) (resolve : PrivateMemo m Memo)
    (image : MatchRelD3MirAntimirov.Image) (cfg : Config) (samples : Samples) (word : List Scalar)
    (state : Live K M) (memo : Memo) (polls : Nat) (rep : Rep ops state.store) :
    LiveAgrees ops (walkLive m worker ops resolve image cfg samples word state memo polls)
      (walkImage m resolve image cfg samples word state.model memo polls) := by
  induction word generalizing state memo polls with
  | nil => exact finish_live_exact m image ops state memo polls rep
  | cons c cs ih =>
    rw [walkLive,walkImage]
    by_cases expired : pollExpired image samples cfg.deadline polls = true
    · simp only [expired,ite_true,LiveAgrees,Except.map,LiveResult.model,eq_self,Except.ok.injEq,true_and]
      intro result same
      subst result
      exact rep
    · have inTime : pollExpired image samples cfg.deadline polls = false := Bool.eq_false_iff.mpr expired
      simp only [inTime,Bool.false_eq_true,ite_false,
        show state.model.generated = state.generated from rfl]
      by_cases space : state.generated + image.increment ≤ cfg.wordMax
      · simp only [space,ite_true]
        let charged := {state with generated := state.generated + image.increment}
        have exactMove := advance_live_exact worker ops laws resolve cfg.cap charged c memo rep
        cases ran : advanceLive worker ops resolve cfg.cap charged c memo with
        | error fault =>
          have compared : attempt resolve cfg.cap charged.model c memo = .error fault := by
            simpa only [ran,Except.map] using exactMove.1.symm
          have model : attempt resolve cfg.cap {state.model with generated := state.generated + image.increment}
              c memo = .error fault := compared
          simp only [model,Bind.bind,Except.bind,LiveAgrees,Except.map,eq_self,reduceCtorEq,
            false_implies,implies_true,and_self]
        | ok move =>
          have safe := exactMove.2 move ran
          have compared : attempt resolve cfg.cap charged.model c memo = .ok move.model := by
            simpa only [ran,Except.map] using exactMove.1.symm
          have model : attempt resolve cfg.cap {state.model with generated := state.generated + image.increment}
              c memo = .ok move.model := compared
          simp only [model,Bind.bind,Except.bind]
          cases installed : move.installed
          · simp only [installed,Move.model,Bool.false_eq_true,ite_false,LiveAgrees,
              Pure.pure,Except.pure,Except.map,Except.ok.injEq]
            refine ⟨?_,?_⟩
            · rw [safe.2 installed]
              rfl
            · intro result same
              subst result
              exact safe.1
          · simp only [installed,Move.model,ite_true,
              show move.after.model.current = move.after.current from rfl]
            cases found : keyAt move.after.model move.after.current with
            | none => simp [LiveAgrees,Except.map]
            | some key =>
              by_cases dead : (m.dead key == image.deadWhen) = true
              · simpa only [dead,ite_true] using finish_live_exact m image ops move.after move.memo (polls + 1) safe.1
              · have continuing : (m.dead key == image.deadWhen) = false := Bool.eq_false_iff.mpr dead
                simpa only [continuing,Bool.false_eq_true,ite_false] using ih move.after move.memo (polls + 1) safe.1
      · simp only [ite_eq_right space,LiveAgrees,Except.map,eq_self,reduceCtorEq,false_implies,
          implies_true,and_self]

end RegexRel.MatchRelD1MirInit
