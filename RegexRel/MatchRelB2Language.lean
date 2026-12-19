module

public import RegexRel.MatchRelB2FullParse
public import RegexRel.MatchRelB2Refusal
public import RegexRel.ParserSites
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelB2

open MatchCLI (Request rejectedBy)
open RegexSourceLanguage (PatternLanguage TextAdmission)
open RustParserAnchors (eraseAnchors checkedWhole)
open RustNfaCompile (SourceAdmissible)
open ParserSites (parse Origin)

/-- The configured parser either fixes a complete, compilation-admissible
    tree and the exact independent language of its erased AST, or refuses
    from the original pattern before worker execution. -/
theorem parsed_language (q : Request) (wordPositive : 1 ≤ q.policy.wordMax)
    (repeatFits : q.policy.maxRepeat ≤ q.policy.wordMax) :
    match parse q.policy q.pattern with
    | .error fault =>
      checkedWhole q.policy q.pattern = .error fault.raw ∧
        Origin fault.report ∧ ¬ TextAdmission q.policy q.pattern.toList ∧
        ∀ (resources : RustNfaArena.Resources) (run : MatchOrient.Run),
          MatchArena.directAnalyze resources q run = some (.inl (rejectedBy q run.t fault.report))
    | .ok tree =>
      tree.next = q.pattern.length ∧ RustParserSound.AllSpans q.pattern tree.expr ∧
        RustParserAnchors.Admitted tree.expr ∧
        SourceAdmissible q.policy.wordMax tree.expr ∧ TextAdmission q.policy q.pattern.toList ∧
        (eraseAnchors tree.expr).denote = PatternLanguage q.policy q.pattern.toList := by
  cases parsed : parse q.policy q.pattern with
  | error fault =>
    have original := (ParserSites.parse_eq q.policy q.pattern).symm.trans (congrArg ParserSites.forget parsed)
    obtain ⟨origin, beforeWorker⟩ := rejected_never_runs_worker q fault parsed
    exact ⟨original, origin, (ParserSites.refused ..).mpr ⟨fault, parsed⟩, beforeWorker⟩
  | ok tree =>
    obtain ⟨consumed, spans, fits, meaning⟩ := full_parse q tree wordPositive repeatFits parsed
    have raw := (ParserSites.parse_ok ..).mp parsed
    have checked := RustParserAnchors.checked_whole_contract q.policy q.pattern tree raw
    exact ⟨consumed, spans, checked.2.1, fits, (ParserSites.admitted ..).mpr ⟨tree, parsed⟩,
      checked.2.2.trans meaning⟩

end RegexRel.MatchRelB2
