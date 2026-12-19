module

public import RegexRel.MatchRelG1Complete

@[expose] public section
namespace RegexRel.MatchRelG1

open RustNfaArena (Nfa interpret)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked Sized request)
open MatchOrient MatchReport
open MatchSource (Samples clock)
open MatchArena (source)

theorem route_certificate_unique {j : Job} {c : Checked} {z : Parsed} {g : Nfa}
    {u : Run} {samples : Samples} {p q a b i k raw other x y}
    (left : RouteCertificate j c u samples z g p a i raw x)
    (right : RouteCertificate j c u samples z g q b k other y) :
    p = q ∧ a = b ∧ i = k ∧ raw = other ∧ x = y := by
  have profile := Option.some.inj (left.profile.symm.trans right.profile)
  have tests := Option.some.inj (left.counterfactuals.symm.trans right.counterfactuals)
  have terminal := Option.some.inj (left.sampled.symm.trans right.sampled)
  subst k
  exact ⟨profile, tests, rfl, Option.some.inj (left.rawRun.symm.trans right.rawRun),
    (right.unique x).mp left.analysis⟩

/-- The executable independent replay uses the original word and graph.
Every definite worker, including a reversed residual worker, agrees with it. -/
theorem route_replays_original {j : Job} {c : Checked} {z : Parsed} {g : Nfa}
    (size : Sized j.rs.wordMax c.val)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (built : MatchRelB4.CompiledGraph j c z g)
    {u : Run} {samples : Samples} {p tests terminal raw x}
    (cert : RouteCertificate j c u samples z g p tests terminal raw x) :
    ∃! replay, MatchRelA4.validate g j.rs.stateSlots (sourceWord j.subject) = some replay ∧
      (replay.exit.bit = true ↔ sourceWord j.subject ∈ source j c) ∧
      ∀ answer, claim raw.code = some answer → replay.exit.bit = answer := by
  obtain ⟨ready, _, _, original, _⟩ := built
  let timed := {u with clock := clock samples, ms := clock samples terminal}
  obtain ⟨worker, unique, guarantee, _, _⟩ := MatchArena.raw_exact size parsed ready timed
  have exactRaw : raw = worker := (unique raw).mp cert.rawRun
  have correct : Correct (source j c) j.subject raw := exactRaw.symm ▸ guarantee.1
  obtain ⟨replay, ⟨ran, meaning, _⟩, _⟩ :=
    MatchRelA4.validator_refines_model ready.2.1 ready.2.1.stateSlots (sourceWord j.subject)
  rw [original] at meaning
  refine ⟨replay, ⟨ran, meaning, ?_⟩, fun other h => Option.some.inj (h.1.symm.trans ran)⟩
  intro a claim
  have agrees := meaning.trans (correct.2 a claim).symm
  cases bit : replay.exit.bit <;> cases a <;> simp [bit] at agrees ⊢

end RegexRel.MatchRelG1
