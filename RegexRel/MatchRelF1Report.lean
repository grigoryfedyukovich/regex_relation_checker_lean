module

public import RegexRel.MatchReport

@[expose] public section
namespace RegexRel.MatchRelF1

open MatchJSON MatchReport

/-- The error pair contains the claimed and replayed membership bits.
An unavailable modeled replay leaves the outer option empty. -/
def publish (p : Parameters) (subject : String) (worker : RawResult) (validationMs : Nat)
    (replay : Unit → Option (Bool × Nat)) : Option (Except (Bool × Bool) Record) :=
  match claim worker.code with
  | none => some (.ok (fromOutcome p subject worker))
  | some claimed => do
    let (actual, _) ← replay ()
    if actual = claimed then
      return .ok (afterCheck p subject worker validationMs)
    else
      return .error (claimed, actual)

/-- The published report is determined by the worker's claim and the independent
replay bit. A replay counter is retained as evidence of the replay result. -/
inductive Observable (p : Parameters) (subject : String) (worker : RawResult)
    (validationMs : Nat) (replay : Unit → Option (Bool × Nat)) :
    Option (Except (Bool × Bool) Record) → Prop
  | skipped (skip : claim worker.code = none) :
      Observable p subject worker validationMs replay (some (.ok (fromOutcome p subject worker)))
  | accepted (claimed : Bool) (steps : Nat) (claimMatches : claim worker.code = some claimed)
      (verified : replay () = some (claimed, steps)) :
      Observable p subject worker validationMs replay
        (some (.ok (afterCheck p subject worker validationMs)))
  | conflict (claimed actual : Bool) (steps : Nat) (claimMatches : claim worker.code = some claimed)
      (verified : replay () = some (actual, steps)) (disagrees : actual ≠ claimed) :
      Observable p subject worker validationMs replay (some (.error (claimed, actual)))
  | unavailable (claimed : Bool) (claimMatches : claim worker.code = some claimed)
      (missing : replay () = none) :
      Observable p subject worker validationMs replay none

theorem public_report_exact (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (replay : Unit → Option (Bool × Nat)) (result : Option (Except (Bool × Bool) Record)) :
    Observable p s r v replay result ↔ publish p s r v replay = result := by
  constructor
  · intro observable
    cases observable with
    | skipped skip => simp [publish, skip]
    | accepted _ _ claimed verified => simp [publish, claimed, verified]
    | conflict _ _ _ claimed verified different => simp [publish, claimed, verified, different]
    | unavailable _ claimed missing => simp [publish, claimed, missing]
  · rintro rfl
    cases claimMatches : claim r.code with
    | none =>
      rw [show publish p s r v replay = some (.ok (fromOutcome p s r)) by
        simp [publish, claimMatches]]
      exact .skipped claimMatches
    | some claimed =>
      cases observed : replay () with
      | none =>
        rw [show publish p s r v replay = none by simp [publish, claimMatches, observed]]
        exact .unavailable claimed claimMatches observed
      | some measurement =>
        obtain ⟨actual, steps⟩ := measurement
        by_cases same : actual = claimed
        · subst actual
          rw [show publish p s r v replay = some (.ok (afterCheck p s r v)) by
            simp [publish, claimMatches, observed]]
          exact .accepted claimed steps claimMatches observed
        · rw [show publish p s r v replay = some (.error (claimed, actual)) by
            simp [publish, claimMatches, observed, same]]
          exact .conflict claimed actual steps claimMatches observed same

end RegexRel.MatchRelF1
