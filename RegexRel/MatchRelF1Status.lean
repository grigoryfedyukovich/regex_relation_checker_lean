module

public import RegexRel.MatchRelF1Fields
public import RegexRel.MatchSourceEntry
public import RegexRel.RegexConfig

@[expose] public section
namespace RegexRel.MatchRelF1

open MatchJSON MatchCLI MatchReport

theorem refusal_diagnostics {p s r v replay x}
    (published : publish p s r v replay = some (.ok x)) :
    (x.id = "match.timeout" ↔ r.code = .timeout) ∧
    (x.id = "match.state_limit" ↔ r.code = .limit) ∧
    ((r.code = .timeout ∨ r.code = .limit) → x.verdict = .unknown) := by
  have h := published_payload published
  rw [assemble] at h
  have id : x.id = ident r.code := congrArg (fun a => a.2.2.1) h
  have verdict : x.verdict = verdictOf r.code := congrArg Prod.fst h
  refine ⟨?_, ?_, ?_⟩
  · rw [id]
    exact ident_inj r.code .timeout
  · rw [id]
    exact ident_inj r.code .limit
  · rintro (k | k) <;> simp [verdict, k, verdictOf]

theorem backend_unsupported {p s r v replay x}
    (published : publish p s r v replay = some (.ok x)) (unsupported : r.code = .unsupported) :
    x.verdict = .unknown ∧ x.id = "match.unsupported" ∧ x.witness = none ∧ x.input = none := by
  have h := published_payload published
  rw [assemble] at h
  simpa [payloadView, baseReport, unsupported, verdictOf, chosen, ident] using
    (show x.verdict = (baseReport p r).verdict ∧ x.id = ident r.code ∧ x.witness = chosen r ∧
      x.input = (if r.code = .exhausted then some s else none) from
      ⟨congrArg Prod.fst h, congrArg (fun a => a.2.2.1) h, congrArg (fun a => a.2.1) h,
        congrArg (fun a => a.2.2.2.2.1) h⟩)

theorem frontend_unsupported {policy pattern err}
    (failed : RustParserAnchors.checkedWhole policy pattern = .error err)
    (unsupported : err.reason.category = .unsupported)
    (resources : RustNfaArena.Resources) (s : String) (cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) :
    ∃ report,
      MatchSourceEntry.entry policy resources pattern s cap deadline clock =
        some (.unsupported err report) ∧
      report.fields.verdict = .unsupported ∧ report.fields.id = "RR_UNSUPPORTED" ∧
      report.fields.witness = none ∧ report.fields.input = some "regex" := by
  refine ⟨MatchSourceEntry.unsupportedReport cap deadline, ?_, rfl, rfl, rfl, rfl⟩
  simp [MatchSourceEntry.entry, failed, unsupported]

theorem inconclusive_skips_replay (p : Parameters) (s : String) (r : RawResult) (v : Nat)
    (replay : Unit → Option (Bool × Nat))
    (inconclusive : r.code = .timeout ∨ r.code = .limit ∨ r.code = .unsupported) :
    let report := fromOutcome p s r
    publish p s r v replay = some (.ok report) ∧
      report.verdict = .unknown ∧ report.phases.validate = 0 := by
  have skip := (claim_cases r.code).2.2.mpr (by rcases inconclusive with h | h | h <;> simp [h])
  refine ⟨(public_report_exact p s r v replay _).mp (.skipped skip), ?_, ?_⟩
  · rw [assemble]
    exact (classifies r.code).2.2.1.mpr skip
  · rw [assemble]
    rfl

end RegexRel.MatchRelF1
