module

public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelG1

open MatchOrient MatchReport
open RustPublicParsedMatch (sourceWord)

/-- Published fields for one exact route, expressed against the original word. -/
structure PublicExact (s : String) (member fit : Prop) (x : Record) (raw : RawResult) : Prop where
  definite : (x.verdict = .yes ∨ x.verdict = .no) ↔ fit
  yes : x.verdict = .yes ↔ fit ∧ member
  no : x.verdict = .no ↔ fit ∧ ¬ member
  unknown : x.verdict = .unknown ↔ ¬ fit
  refusal : x.verdict = .unknown ↔ raw.code = .limit ∨ raw.code = .timeout
  diagnostic : x.id = ident raw.code
  detail : x.detail = message raw.code
  stateLimit : x.id = "match.state_limit" ↔ raw.code = .limit
  timeout : x.id = "match.timeout" ↔ raw.code = .timeout
  witness : x.witness = (if x.verdict = .yes then some ⟨s, "in_language", s.length⟩ else none)
  input : x.input = (if x.verdict = .no then some s else none)
  visited : x.counters.visited = raw.visited
  generated : x.counters.generated = raw.generated
  elapsed : x.phases.backend = raw.analysis

theorem public_exact {L : Language Scalar} {s : String} {fit : Prop} {raw : RawResult}
    (correct : Correct L s raw)
    (admission : (∃ answer, claim raw.code = some answer) ↔ fit)
    (blocked : (raw.code = .limit ∨ raw.code = .timeout) ↔ ¬ fit)
    (p : Parameters) (v : Nat) :
    PublicExact s (sourceWord s ∈ L) fit (afterCheck p s raw v) raw := by
  let x := afterCheck p s raw v
  obtain ⟨witness, input, verdict⟩ := kept p s raw v
  have yesCode : x.verdict = .yes ↔ raw.code = .found := by
    rw [show x.verdict = verdictOf raw.code from verdict]
    exact (classifies raw.code).1
  have noCode : x.verdict = .no ↔ raw.code = .exhausted := by
    rw [show x.verdict = verdictOf raw.code from verdict]
    exact (classifies raw.code).2.1
  have someClaim : (raw.code = .found ∨ raw.code = .exhausted) ↔
      ∃ a, claim raw.code = some a := by
    cases raw.code <;> simp [claim]
  have definite := (or_congr yesCode noCode).trans (someClaim.trans admission)
  obtain ⟨forward, yesMeaning, noMeaning⟩ := (polarities L s raw).mp correct
  have yes : x.verdict = .yes ↔ fit ∧ sourceWord s ∈ L := by
    constructor
    · intro h
      exact ⟨definite.mp (.inl h), yesMeaning (yesCode.mp h)⟩
    · rintro ⟨fits, member⟩
      exact (definite.mpr fits).resolve_right (fun no => noMeaning (noCode.mp no) member)
  have no : x.verdict = .no ↔ fit ∧ sourceWord s ∉ L := by
    constructor
    · intro h
      exact ⟨definite.mp (.inr h), noMeaning (noCode.mp h)⟩
    · rintro ⟨fits, absent⟩
      exact (definite.mpr fits).resolve_left (fun yes => absent (yesMeaning (yesCode.mp yes)))
  have refusal := (verdict_sound correct p v).2.2
  have fields : x.id = ident raw.code ∧ x.detail = message raw.code ∧
      x.counters.visited = raw.visited ∧ x.counters.generated = raw.generated ∧
      x.phases.backend = raw.analysis := by
    unfold x afterCheck
    rw [assemble]
    split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨definite, yes, no, refusal.trans blocked, refusal, fields.1, fields.2.1,
    ?_, ?_, ?_, ?_, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2⟩
  · rw [show (afterCheck p s raw v).id = ident raw.code from fields.1]
    exact ident_inj raw.code .limit
  · rw [show (afterCheck p s raw v).id = ident raw.code from fields.1]
    exact ident_inj raw.code .timeout
  · change x.witness = _
    rw [show x.witness = chosen raw from witness, chosen, forward.2.2.1]
    cases stopped : raw.code <;> simp [stopped, verdict, verdictOf, makeWitness, String.length_toList]
  · change x.input = _
    rw [show x.input = _ from input]
    cases stopped : raw.code <;> simp [stopped, verdict, verdictOf]

theorem unique_configured_observation {j : MatchConfig.Job} {c : MatchConfig.Checked} {u : Run}
    {x : Observation} (ran : result j c u = some (.inr x)) (other : Observation) :
    result j c u = some (.inr other) ↔ other = x :=
  ⟨fun h => Sum.inr.inj (Option.some.inj (h.symm.trans ran)), fun eq => eq.symm ▸ ran⟩

end RegexRel.MatchRelG1
