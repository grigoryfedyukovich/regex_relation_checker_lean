module

public import RegexRel.MatchRelF1Status
public import RegexRel.MatchSubjectIdentity

@[expose] public section
namespace RegexRel.MatchRelF1

open MatchJSON MatchCLI MatchReport
open RustNfaArena
open RustPublicParsedMatch (sourceWord)

/-- Replay the original graph on the original subject when the worker decided. -/
def publishOn (g : Nfa) (slots : Nat) (p : Parameters) (subject : String)
    (worker : RawResult) (validationMs : Nat) :=
  publish p subject worker validationMs
    (fun _ => MatchEarlyExit.replay g slots (sourceWord subject))

theorem replay_mismatch (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (replay : Unit → Option (Bool × Nat)) (claimed actual : Bool) :
    publish p s r v replay = some (.error (claimed, actual)) ↔
      claim r.code = some claimed ∧ actual ≠ claimed ∧ ∃ steps, replay () = some (actual, steps) := by
  rw [← public_report_exact]
  constructor
  · intro h
    cases h with
    | conflict _ _ steps k observed different => exact ⟨k, different, steps, observed⟩
  · rintro ⟨k, different, steps, observed⟩
    exact .conflict claimed actual steps k observed different

theorem false_positive {rs g} (wf : NfaWF rs g) (slots : Nat) (room : g.states.length ≤ slots)
    (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    publishOn g slots p s r v = some (.error (true, false)) ↔
      r.code = .found ∧ sourceWord s ∉ (interpret g wf).toMathlib.accepts := by
  obtain ⟨bit, steps, ran, meaning, _⟩ := MatchSubjectIdentity.replay_bytes wf slots room s
  rw [publishOn, replay_mismatch, (claim_cases r.code).1]
  cases bit <;> simp_all

theorem false_negative {rs g} (wf : NfaWF rs g) (slots : Nat) (room : g.states.length ≤ slots)
    (p : Parameters) (s : String) (r : RawResult) (v : Nat) :
    publishOn g slots p s r v = some (.error (false, true)) ↔
      r.code = .exhausted ∧ sourceWord s ∈ (interpret g wf).toMathlib.accepts := by
  obtain ⟨bit, steps, ran, meaning, _⟩ := MatchSubjectIdentity.replay_bytes wf slots room s
  rw [publishOn, replay_mismatch, (claim_cases r.code).2.1]
  cases bit <;> simp_all

theorem verdict_projection {p q : Parameters} {s t : String} {r u : RawResult} {v w : Nat}
    {replay₁ replay₂ : Unit → Option (Bool × Nat)} (code : r.code = u.code)
    (observation : (replay₁ ()).map Prod.fst = (replay₂ ()).map Prod.fst) :
    (publish p s r v replay₁).map (Except.map Record.verdict) =
      (publish q t u w replay₂).map (Except.map Record.verdict) := by
  have baseVerdict (params : Parameters) (input : String) (raw : RawResult) :
      (fromOutcome params input raw).verdict = verdictOf raw.code := by
    rw [assemble]
    rfl
  simp only [publish, ← code]
  cases claimed : claim r.code with
  | none => simp [Except.map, baseVerdict, ← code]
  | some b =>
    cases ran₁ : replay₁ () with
    | none =>
      cases ran₂ : replay₂ () <;> simp_all
    | some measurement₁ =>
      obtain ⟨a₁, n₁⟩ := measurement₁
      cases ran₂ : replay₂ () with
      | none => simp_all
      | some measurement₂ =>
        obtain ⟨a₂, n₂⟩ := measurement₂
        simp only [ran₁, ran₂, Option.map_some, Option.some.injEq] at observation
        subst a₂
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · simp [(kept p s r v).2.2, (kept q t u w).2.2, code, Except.map]
        · rfl

end RegexRel.MatchRelF1
