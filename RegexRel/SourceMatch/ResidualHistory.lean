module

public import RegexRel.SourceMatch.ResidualStep

/-!
The execution history witnesses the actual charged prefix. At a direct
timeout there is an extra failed poll but no corresponding cache access.
The final refusal, when present, is a charged transition in the history.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirInit
open RustResidualMatch (Model)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config Fault pollExpired)
open MatchSource (Samples)

variable {K T : Type} {m : Model K} {inner : Key K} {outer : Key EdgeKey}
  {ops : PrivateMemo m T} {cap : Nat} {s t : State K} {a b : T}

inductive History (inner : Key K) (outer : Key EdgeKey) (ops : PrivateMemo m T) (cap : Nat) :
    State K → T → List Scalar → State K → T → Prop where
  | nil (s : State K) (a : T) : History inner outer ops cap s a [] s a
  | cons {s t : State K} {a b : T} {c : Scalar} {cs : List Scalar} {move : Move K T}
      (step : Action inner outer ops cap s a c move)
      (suffix : History inner outer ops cap move.after move.memo cs t b) :
      History inner outer ops cap s a (c :: cs) t b

theorem History.count {word : List Scalar}
    (h : History inner outer ops cap s a word t b) :
    t.generated = s.generated + word.length := by
  induction h with
  | nil => rfl
  | cons step _ ih =>
    cases step <;> simp only [ih,charge,addEdge,installFresh,List.length_cons] <;> omega

theorem finished {worker : Worker} {out : Result K T} {polls : Nat}
    (h : finishTwo m worker.loopImage s a polls = .ok out) : out.live = s ∧ out.memo = a := by
  unfold finishTwo at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl,rfl⟩

theorem history_of_walk (worker : Worker) (inner : Key K) (outer : Key EdgeKey)
    (ops : PrivateMemo m T) (cfg : Config) (samples : Samples) (word : List Scalar)
    (s : State K) (memo : T) (polls : Nat) (out : Result K T)
    (ran : walkTwo m worker inner.operations outer.operations ops worker.loopImage cfg samples word
        s memo polls = .ok out) :
    ∃ used unused, word = used ++ unused ∧
      History inner outer ops cfg.cap s memo used out.live out.memo := by
  induction word generalizing s memo polls with
  | nil =>
    rw [walkTwo] at ran
    obtain ⟨live,same⟩ := finished ran
    rw [live,same]
    exact ⟨[],[],rfl,.nil ..⟩
  | cons c cs ih =>
    rw [walkTwo] at ran
    split at ran
    · cases ran
      exact ⟨[],c :: cs,rfl,.nil ..⟩
    · have increment : worker.loopImage.increment = 1 := by cases worker <;> rfl
      simp only [increment] at ran
      split at ran
      · cases advanced : advanceTwoMaps worker inner.operations outer.operations ops cfg.cap
            (charge s) c memo with
        | error fault =>
          unfold charge at advanced
          simp only [advanced,Bind.bind,Except.bind] at ran
          cases ran
        | ok move =>
          have step := (action_iff worker inner outer ops cfg.cap s memo c move).mp advanced
          unfold charge at advanced
          simp only [advanced,Bind.bind,Except.bind] at ran
          split at ran
          · split at ran
            · cases ran
            · split at ran
              · obtain ⟨live,same⟩ := finished ran
                rw [live,same]
                exact ⟨[c],cs,rfl,.cons step (.nil ..)⟩
              · obtain ⟨used,unused,eq,tail⟩ := ih _ _ _ ran
                exact ⟨c :: used,unused,congrArg (List.cons c) eq,.cons step tail⟩
          · cases ran
            exact ⟨[c],cs,rfl,.cons step (.nil ..)⟩
      · cases ran

end RegexRel.SourceMatch.Residual
