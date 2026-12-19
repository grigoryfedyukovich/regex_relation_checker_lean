module

public import RegexRel.MatchRelF2Json
public import RegexRel.MatchLines
public import RegexRel.MatchBytes
public import RegexRel.MatchReport
public import RegexRel.MatchRelF1Report

@[expose] public section
namespace RegexRel.MatchRelF2

open MatchJSON MatchCLI MatchReport

inductive RenderFailure where
  | timingOverflow
  deriving DecidableEq, Repr

/-- Lean's checked timing model gives an explicit overflow result when total
milliseconds are outside the represented Rust timing domain. -/
def render (json stats : Bool) (ci : CI) (outcome : Outcome) : Except RenderFailure Process :=
  match if json then MatchCLI.run ci outcome else MatchLines.runLines false stats ci outcome with
  | none => .error .timingOverflow
  | some process => .ok process

theorem render_bytes_exact (json stats : Bool) (ci : CI) (reply : Reply) :
    render json stats ci (.result reply) =
      if elapsed (.result reply) < 2 ^ 128 then
        .ok ⟨exitCode ci (status reply),
          if json then bytesOf reply else MatchText.bytes stats reply, ByteArray.empty⟩
      else .error .timingOverflow := by
  simp only [render, MatchLines.run_lines, MatchBytes.run_ref, MatchText.runText,
    MatchCLI.run, dispatched, deliver, response, MatchText.send, report]
  by_cases fits : elapsed (.result reply) < 2 ^ 128 <;> cases json <;> simp only [fits, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem syntax_bytes (json stats : Bool) (ci : CI) (err : SyntaxError) :
    render json stats ci (.invalid err) = .ok ⟨2, ByteArray.empty, syntaxBytes err⟩ := by
  cases json
  · simp only [render, Bool.false_eq_true, ↓reduceIte, MatchLines.runLines]
    rfl
  · simp only [render, ↓reduceIte, MatchCLI.run, dispatched, deliver]
    rfl

/-- Both output formats refuse exactly the same timing overflow. -/
theorem timing_boundary (json stats : Bool) (ci : CI) (outcome : Outcome) :
    render json stats ci outcome = .error .timingOverflow ↔ 2 ^ 128 ≤ elapsed outcome := by
  cases outcome with
  | invalid err =>
    rw [syntax_bytes]
    simp only [reduceCtorEq, elapsed, false_iff]
    decide
  | result reply =>
    rw [render_bytes_exact]
    split <;> simp_all [Nat.not_lt]

theorem rendered_worker_report {p s r v replay x}
    (published : MatchRelF1.publish p s r v replay = some (.ok x))
    (worker : Forward s r) (u : Nat) (stats : Bool) (ci : CI) :
    ∃ d, asDecision s r.code = some d ∧
      publishRecord false stats ci u x =
        (match render false stats ci (.result (.normal (normalized p r v u d))) with
         | .ok proc => some proc
         | .error _ => none) ∧
      (normalized p r v u d).pre.counters = x.counters ∧
      (normalized p r v u d).pre.phases = x.phases ∧
      (normalized p r v u d).pre.settings = x.cfg := by
  obtain ⟨d, decision⟩ := Option.isSome_iff_exists.mp ((decision_domain s r.code).mpr worker.1)
  have known : x = afterCheck p s r v := by
    have h := (MatchRelF1.public_report_exact p s r v replay _).mpr published
    cases h with
    | accepted => rfl
    | skipped skip => simp [afterCheck, skip]
  subst x
  refine ⟨d, decision, ?_, ?_⟩
  · rw [publish_eq p s r v u d decision (forward_faithful worker), render]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases MatchLines.runLines false stats ci (.result (.normal (normalized p r v u d))) <;> rfl
  · have h := normalized_fields p s r v u d
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end RegexRel.MatchRelF2
