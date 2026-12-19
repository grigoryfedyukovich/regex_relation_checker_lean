module

public import RegexRel.ParserSites
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy Diagnostic)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open MatchCLI (Request anchorText locationOf messageOf severity place)
open ParserSites (Fault whole parse decline bad Origin)

theorem nested_anchor_refusal (policy : Policy) (pattern : String) (tree : Parsed) (span : Span)
    (raw : whole policy pattern = .ok tree)
    (anchor : RustParserAnchors.validateAnchors tree.expr = some ⟨.nested, span⟩) :
    let fault := decline .anchorPosition span (anchorText .nested)
    parse policy pattern = .error fault ∧ fault.raw = ⟨.anchorPosition, span⟩ ∧
      severity fault.report = .unsupported ∧ locationOf fault.report = place span ∧
      messageOf fault.report = anchorText .nested ∧ Origin fault.report := by
  have rejected : parse policy pattern = .error (decline .anchorPosition span (anchorText .nested)) := by
    simp [parse, raw, bind, Except.bind, ParserSites.anchor, anchor]
  exact ⟨rejected, rfl, rfl, rfl, rfl, ParserSites.parse_source policy pattern _ rejected⟩

theorem syntax_refusal_preserved (policy : Policy) (pattern : String)
    (span : Span) (reason : Diagnostic) (message : String) (advice : MatchCLI.Advice)
    (failed : whole policy pattern = .error (bad reason span message advice)) :
    let fault := bad reason span message advice
    parse policy pattern = .error fault ∧ fault.raw = ⟨reason, span⟩ ∧
      severity fault.report = .syntax ∧ locationOf fault.report = place span ∧
      messageOf fault.report = message ∧ Origin fault.report := by
  have rejected : parse policy pattern = .error (bad reason span message advice) := by
    simp [parse, failed, bind, Except.bind]
  exact ⟨rejected, rfl, rfl, rfl, rfl, ParserSites.parse_source policy pattern _ rejected⟩

/-- Parse failure never reaches graph creation or worker invocation in the
    executable direct analysis model. The report retains the chosen site. -/
theorem rejected_never_runs_worker (q : Request) (fault : Fault)
    (rejected : parse q.policy q.pattern = .error fault) :
    Origin fault.report ∧ ∀ (resources : RustNfaArena.Resources) (run : MatchOrient.Run),
      MatchArena.directAnalyze resources q run =
        some (.inl (MatchCLI.rejectedBy q run.t fault.report)) :=
  ⟨ParserSites.parse_source _ _ _ rejected, MatchArena.direct_reject rejected⟩

end RegexRel.MatchRelB2
