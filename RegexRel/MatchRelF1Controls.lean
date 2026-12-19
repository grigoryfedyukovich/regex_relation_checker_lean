module

public import RegexRel.MatchRelF1Replay
public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelF1

open MatchJSON MatchCLI MatchReport
open RustNfaStep.Controls (graph)
open RegexSourceLanguage.Controls (ascii)

theorem oriented_positive {p s r v replay x} (mode : MatchOrient.Mode)
    (published : publish p s (MatchOrient.receive mode r) v replay = some (.ok x))
    (faithful : Faithful (MatchOrient.send mode s) r) (found : r.code = .found) :
    x.verdict = .yes ∧ x.witness = some ⟨s, "in_language", s.length⟩ :=
  positive_original published ((MatchOrient.faithful mode s r).mpr faithful)
    ((MatchOrient.preserved mode r).1.trans found)

/-- A worker that disagrees with the concrete graph is rejected in both directions. -/
theorem injected_mismatches (p : Parameters) (v : Nat) :
    publishOn graph 3 p "雪a" (injected (some "雪a")) v = some (.error (true, false)) ∧
    publishOn graph 3 p "雪雪" ⟨.exhausted, none, none, 1, 0, 0, 0⟩ v =
      some (.error (false, true)) := by
  have no : MatchEarlyExit.replay graph 3 (RustPublicParsedMatch.sourceWord "雪a") =
      some (false, 2) := by decide +kernel
  have yes := MatchEarlyExit.early_miss_control.2
  exact ⟨(replay_mismatch ..).mpr ⟨rfl, by decide, 2, no⟩,
    (replay_mismatch ..).mpr ⟨rfl, by decide, 2, yes⟩⟩

theorem parser_and_backend_unsupported (p : Parameters) (v : Nat) :
    let rs : RustNfaArena.Resources := ⟨3, 4, ascii.wordMax⟩
    let frontend := MatchSourceEntry.unsupportedReport 3 10
    let raw : RawResult := ⟨.unsupported, some "ignored", none, 0, 0, 0, 0⟩
    let backend := fromOutcome p "" raw
    MatchSourceEntry.entry ascii rs "(?=a)" "" 3 10 (fun _ => 0) =
      some (.unsupported ⟨.groupPrefix, ⟨0, 2⟩⟩ frontend) ∧
    frontend.fields.verdict = .unsupported ∧ frontend.fields.id = "RR_UNSUPPORTED" ∧
    MatchSourceEntry.entry ascii rs "(" "" 3 10 (fun _ => 0) =
      some (.syntaxError ⟨.unmatchedGroup, ⟨0, 1⟩⟩) ∧
    publish p "" raw v (fun _ => none) = some (.ok backend) ∧
    backend.verdict = .unknown ∧ backend.id = "match.unsupported" ∧ backend.witness = none ∧
    RegexConfig.load ascii.wordMax RegexConfig.Controls.zeroFile = .error .timeout := by
  have parserError (pattern : String) (expected : RustParserLeaves.Failure)
      (extracted : (match RustParserAnchors.checkedWhole ascii pattern with
        | .error err => some err
        | .ok _ => none) = some expected) :
      RustParserAnchors.checkedWhole ascii pattern = .error expected := by
    cases parsed : RustParserAnchors.checkedWhole ascii pattern <;> simp_all
  have unsupported := parserError "(?=a)" ⟨.groupPrefix, ⟨0, 2⟩⟩ (by decide +kernel)
  have malformed := parserError "(" ⟨.unmatchedGroup, ⟨0, 1⟩⟩ (by decide +kernel)
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    RegexConfig.Controls.override_can_repair_raw_file.1⟩
  · simp [MatchSourceEntry.entry, unsupported, RegexSourceLanguage.Diagnostic.category]
  · simp [MatchSourceEntry.entry, malformed, RegexSourceLanguage.Diagnostic.category]

theorem owned_workers_exclude_backend_unsupported {p s r v replay x}
    (worker : Forward s r) (published : publish p s r v replay = some (.ok x)) :
    x.verdict ≠ .unsupported ∧ x.id ≠ "match.unsupported" := by
  have h := published_payload published
  rw [assemble] at h
  rw [show x.verdict = verdictOf r.code from congrArg Prod.fst h,
    show x.id = ident r.code from congrArg (fun a => a.2.2.1) h]
  exact ⟨(classifies r.code).2.2.2, fun k => worker.1 ((ident_inj r.code .unsupported).mp k)⟩

end RegexRel.MatchRelF1
