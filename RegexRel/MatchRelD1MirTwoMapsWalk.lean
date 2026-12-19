module

public import RegexRel.MatchRelD1MirTwoMapsStep

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model Stop Edge keyAt)
open MatchRelD1MirIntern (Callees Laws Rep)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config Fault pollExpired)
open MatchSource (Samples)

structure TwoResult (K M T Memo : Type) where
  stop : Stop
  live : TwoMaps K M T
  memo : Memo
  polls : Nat

def TwoResult.project (result : TwoResult K M T Memo) (edges : List Edge) : LiveResult K M Memo :=
  ⟨result.stop,result.live.project edges,result.memo,result.polls⟩

def TwoAgrees (outer : Callees EdgeKey T) (physical : Except Fault (TwoResult K M T Memo))
    (live : Except Fault (LiveResult K M Memo)) : Prop :=
  match physical with
  | .error fault => live = .error fault
  | .ok out => ∃ edges, EdgeRep outer out.live.outer edges ∧ live = .ok (out.project edges)

def finishTwo (m : Model K) (image : MatchRelD3MirAntimirov.Image) (s : TwoMaps K M T) (memo : Memo) (polls : Nat) :
    Except Fault (TwoResult K M T Memo) :=
  match s.store.states[s.current]? with
  | none => .error .absentState
  | some key => .ok ⟨.decided (m.accept key == image.nullableWhen),s,memo,polls⟩

theorem finish_two_exact (m : Model K) (outer : Callees EdgeKey T) (image : MatchRelD3MirAntimirov.Image)
    (s : TwoMaps K M T) (edges : List Edge) (memo : Memo) (polls : Nat)
    (valid : EdgeRep outer s.outer edges) :
    TwoAgrees outer (finishTwo m image s memo polls) (finishLive m image (s.project edges) memo polls) := by
  unfold finishTwo finishLive
  simp only [TwoMaps.project,Live.model,keyAt]
  cases s.store.states[s.current]? with
  | none => rfl
  | some key => exact ⟨edges,valid,rfl⟩

/-- Execute the timed loop without an edge-list projection. Both maps
are returned at all normal exits, including timeout and cap exhaustion. -/
def walkTwo (m : Model K) (worker : Worker) (inner : Callees K M) (outer : Callees EdgeKey T)
    (resolve : PrivateMemo m Memo) (image : MatchRelD3MirAntimirov.Image) (cfg : Config) (samples : Samples) :
    List Scalar → TwoMaps K M T → Memo → Nat → Except Fault (TwoResult K M T Memo)
  | [],s,memo,polls => finishTwo m image s memo polls
  | c :: cs,s,memo,polls =>
    if pollExpired image samples cfg.deadline polls then
      .ok ⟨.timeout,s,memo,polls + 1⟩
    else
      let nextCount := s.generated + image.increment
      if nextCount ≤ cfg.wordMax then do
        let charged := {s with generated := nextCount}
        let move ← advanceTwoMaps worker inner outer resolve cfg.cap charged c memo
        if move.installed then
          match move.after.store.states[move.after.current]? with
          | none => .error .absentState
          | some key =>
            if m.dead key == image.deadWhen then finishTwo m image move.after move.memo (polls + 1)
            else walkTwo m worker inner outer resolve image cfg samples cs move.after move.memo (polls + 1)
        else return ⟨.stateLimit,move.after,move.memo,polls + 1⟩
      else .error .arithmeticOverflow

theorem walk_two_exact [DecidableEq K] (m : Model K) (worker : Worker) (inner : Callees K M)
    (outer : Callees EdgeKey T) (laws : Laws outer) (resolve : PrivateMemo m Memo)
    (image : MatchRelD3MirAntimirov.Image) (cfg : Config) (samples : Samples) (word : List Scalar)
    (s : TwoMaps K M T) (edges : List Edge) (memo : Memo) (polls : Nat)
    (valid : EdgeRep outer s.outer edges) :
    TwoAgrees outer (walkTwo m worker inner outer resolve image cfg samples word s memo polls)
      (walkLive m worker inner resolve image cfg samples word (s.project edges) memo polls) := by
  induction word generalizing s edges memo polls with
  | nil => exact finish_two_exact m outer image s edges memo polls valid
  | cons c cs ih =>
    rw [walkTwo,walkLive]
    by_cases expired : pollExpired image samples cfg.deadline polls = true
    · simp only [expired,ite_true]
      exact ⟨edges,valid,rfl⟩
    · have inTime := Bool.eq_false_iff.mpr expired
      simp only [inTime,Bool.false_eq_true,ite_false,
        show (s.project edges).generated = s.generated from rfl]
      by_cases fits : s.generated + image.increment ≤ cfg.wordMax
      · simp only [fits,ite_true]
        let charged := {s with generated := s.generated + image.increment}
        have step := advance_two_maps_exact worker inner outer laws resolve cfg.cap charged edges c memo valid
        cases actual : advanceTwoMaps worker inner outer resolve cfg.cap charged c memo with
        | error fault =>
          rw [actual] at step
          change advanceLive worker inner resolve cfg.cap
            {(s.project edges) with generated := s.generated + image.increment} c memo = .error fault at step
          rw [step]
          rfl
        | ok move =>
          rw [actual] at step
          obtain ⟨next,nextValid,projected⟩ := step
          change advanceLive worker inner resolve cfg.cap
            {(s.project edges) with generated := s.generated + image.increment} c memo =
              .ok (move.project next) at projected
          rw [projected]
          simp only [Bind.bind,Except.bind]
          cases installed : move.installed
          · simp only [installed,TwoMove.project,Bool.false_eq_true,ite_false]
            exact ⟨next,nextValid,rfl⟩
          · simp only [installed,TwoMove.project,ite_true,TwoMaps.project,Live.model,keyAt]
            cases found : move.after.store.states[move.after.current]? with
            | none => rfl
            | some key =>
              by_cases dead : (m.dead key == image.deadWhen) = true
              · simp only [dead,ite_true]
                exact finish_two_exact m outer image move.after next move.memo (polls + 1) nextValid
              · have continuing := Bool.eq_false_iff.mpr dead
                simp only [continuing,Bool.false_eq_true,ite_false]
                exact ih move.after next move.memo (polls + 1) nextValid
      · simp only [fits,ite_false]
        rfl

/-- Two-map execution preserves both map representations at each normal
terminal state and inherits the exact projected control and data result. -/
theorem walk_two_preserves [DecidableEq K] (m : Model K) (worker : Worker) (inner : Callees K M)
    (innerLaws : Laws inner) (outer : Callees EdgeKey T) (outerLaws : Laws outer)
    (resolve : PrivateMemo m Memo) (image : MatchRelD3MirAntimirov.Image) (cfg : Config) (samples : Samples)
    (word : List Scalar) (s : TwoMaps K M T) (edges : List Edge) (memo : Memo) (polls : Nat)
    (innerOK : Rep inner s.store) (outerOK : EdgeRep outer s.outer edges)
    (out : TwoResult K M T Memo)
    (ran : walkTwo m worker inner outer resolve image cfg samples word s memo polls = .ok out) :
    ∃ next, Rep inner out.live.store ∧ EdgeRep outer out.live.outer next ∧
      MatchRelD3MirAntimirov.walkImage m resolve image cfg samples word (s.project edges).model memo polls =
        .ok (out.project next).model := by
  have physical := walk_two_exact m worker inner outer outerLaws resolve image cfg samples word s edges memo polls outerOK
  rw [ran] at physical
  obtain ⟨next,outerRep,projected⟩ := physical
  have live := live_walk_exact m worker inner innerLaws resolve image cfg samples word
    (s.project edges) memo polls innerOK
  exact ⟨next,live.2 _ projected,outerRep,by simpa only [projected,Except.map] using live.1.symm⟩

end RegexRel.MatchRelD1MirInit
