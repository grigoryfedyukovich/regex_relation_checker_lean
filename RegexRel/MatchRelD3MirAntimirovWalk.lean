module

public import RegexRel.MatchRelD3MirAntimirovCaptured

@[expose] public section
namespace RegexRel.MatchRelD3MirAntimirov

open MatchSource (Samples clock nanos asNanos limits residualPolls)
open RustResidualMatch
open MatchRelD2MemoWalk (PrivateMemo advanceWith advance_with_exact)

theorem captured_poll_expired (samples : Samples) (d i : Nat) :
    pollExpired captured samples d i = decide (d ≤ clock samples i) := by
  change (decide (asNanos d ≤ nanos samples i) == true) = _
  have equivalent : asNanos d ≤ nanos samples i ↔ d ≤ clock samples i := by
    exact (MatchSource.poll_boundary d (nanos samples i)).symm
  by_cases late : d ≤ clock samples i
  · simp [late,equivalent]
  · simp [late,equivalent]

theorem attempt_projects {K Memo : Type} [DecidableEq K] {m : Model K}
    (ops : PrivateMemo m Memo) (cap : Nat) (state : State K) (c : Scalar)
    (memo : Memo) (key : K) (current : keyAt state state.current = some key) :
    attempt ops cap state c memo = .ok (advanceWith ops cap state c memo) := by
  cases hit : lookup state.current c state.cache with
  | some id => simp only [attempt,advanceWith,hit]
  | none =>
    cases resolved : ops.resolve memo key c with
    | mk candidate memo' =>
      simp only [attempt,advanceWith,hit,current,resolved,
        MatchRelD1MirIntern.runInterner_exact _ MatchRelD1MirInternCaptured.antimirov_control]
      cases intern state.states candidate cap with
      | none => rfl
      | some result => cases result; rfl

theorem captured_done {K Memo : Type} (m : Model K)
    (s : State K) (memo : Memo) (polls : Nat) (k : K)
    (current : keyAt s s.current = some k) :
    done m captured s memo polls = .ok ⟨finish m s,memo,polls⟩ ∧
      residualPolls (finish m s) = s.generated := by
  simp [done,finish,current,captured,residualPolls]

/-- Simulate the decoded CFG from any reachable loop header. Successful
runs include the precise first stop, installed states, transition table,
charge count, cache validity and number of read polls. -/
theorem captured_walk_exact {K Memo : Type} [DecidableEq K] (m : Model K)
    (ops : PrivateMemo m Memo) (cfg : Config) (samples : Samples) (word : List Scalar)
    (state : State K) (memo : Memo) (key : K) (good : Good m state)
    (current : keyAt state state.current = some key) (valid : ops.Valid memo)
    (wordFits : state.generated + word.length ≤ cfg.wordMax) :
    let report := walk m (limits cfg.cap cfg.deadline samples) word state
    ∃ updated, walkImage m ops captured cfg samples word state memo state.generated =
      .ok ⟨report,updated,residualPolls report⟩ ∧ ops.Valid updated := by
  induction word generalizing state memo key with
  | nil =>
    have finished := captured_done m state memo state.generated key current
    exact ⟨memo,by rw [walkImage,walk,finished.2]; exact finished.1,valid⟩
  | cons c cs ih =>
    by_cases late : cfg.deadline ≤ clock samples state.generated
    · exact ⟨memo,by simp [walkImage,walk,captured_poll_expired,limits,late,residualPolls],valid⟩
    · let charged := {state with generated := state.generated + 1}
      have grow : state.generated + 1 ≤ cfg.wordMax := by
        simp only [List.length_cons] at wordFits
        omega
      have chargedCurrent : keyAt charged charged.current = some key := current
      have projected := advance_with_exact ops cfg.cap charged c memo valid
      generalize outcome : advanceWith ops cfg.cap charged c memo = pair
      obtain ⟨candidate,memo'⟩ := pair
      have update : candidate = advance m cfg.cap charged c ∧ ops.Valid memo' := by
        simpa only [outcome] using projected
      have attemptEq := (attempt_projects ops cfg.cap charged c memo key chargedCurrent).trans
        (congrArg Except.ok outcome)
      simp only [walkImage,captured_poll_expired,late,decide_false,Bool.false_eq_true,ite_false,
        show captured.increment = 1 from rfl,grow,ite_true,walk,limits]
      rw [attemptEq, ← update.1]
      cases candidate with
      | none => exact ⟨memo',rfl,update.2⟩
      | some next =>
        have facts := (advances m cfg.cap charged key c good chargedCurrent).2 next update.1.symm
        obtain ⟨nextGood,arrived,_,counted⟩ := facts
        have generated : next.generated = state.generated + 1 := counted
        have nextFits : next.generated + cs.length ≤ cfg.wordMax := by
          simp only [List.length_cons] at wordFits
          omega
        simp only [Bind.bind,Except.bind,arrived,show captured.deadWhen = true from rfl,beq_true]
        cases m.dead (m.step key c)
        · simp only [Bool.false_eq_true,ite_false]
          rw [← generated]
          exact ih next memo' (m.step key c) nextGood arrived update.2 nextFits
        · simp only [ite_true]
          have finished := captured_done m next memo' (state.generated + 1) (m.step key c) arrived
          exact ⟨memo',by rw [finished.2,generated]; exact finished.1,update.2⟩

end RegexRel.MatchRelD3MirAntimirov
