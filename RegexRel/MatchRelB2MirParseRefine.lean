module

public import RegexRel.MatchRelB2MirCaptured
public import RegexRel.MatchConfig

@[expose] public section
namespace RegexRel.MatchRelB2MirParseRefine

open MatchRelB2MirParse MatchRelB2MirCaptured ParserSites
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (Entry peek sourceSpan)

theorem standard_complete (policy : Policy) (input : String) (x : Parsed) :
    standard.complete (standard.new input policy) x = ParserSites.complete input x := by
  change (match peek input x.next with
    | none => Except.ok x
    | some e => Except.error (bad .unmatchedGroup ⟨e.offset, e.offset + e.character.utf8Size⟩
        (standard.trailingMessage ++ MatchCLI.showChar e.character))) = _
  rw [ParserSites.complete, nextChar]
  cases read : peek input x.next with
  | none => rfl
  | some e =>
    have edges := (RustParserStream.bump_success input x.next e read).2.2
    have span : (⟨e.offset, e.offset + e.character.utf8Size⟩ : Span) = sourceSpan input x.next (x.next + 1) := by
      simp only [sourceSpan, edges.1, edges.2.1]
    simp only [Option.map_some, span]
    rfl

theorem standard_anchor (x : Parsed) : standard.anchor x = ParserSites.anchor x := by
  have results : standard.findAnchorError x.expr = RustParserAnchors.validateAnchors x.expr := by
    cases x.expr <;> rfl
  rw [Plan.anchor, ParserSites.anchor, results]
  cases RustParserAnchors.validateAnchors x.expr with
  | none => rfl
  | some error => cases error.kind <;> rfl

theorem captured_inner (policy : Policy) (input : String) :
    captured.inner parserSitesAlt policy input = ParserSites.parse policy input := by
  rw [captured_operands, Plan.inner, ParserSites.parse, ParserSites.whole]
  change ((layer policy input (6 * (input.toList.length + 1))).alt 0 >>= fun a => _) = _
  rw [← bind_assoc, show standard.complete (standard.new input policy) = ParserSites.complete input from
    funext (standard_complete policy input), show standard.anchor = ParserSites.anchor from funext standard_anchor]

def detailedError (f : Fault) : Error :=
  ⟨MatchCLI.severity f.report, MatchCLI.messageOf f.report, f.raw.span, some (MatchCLI.guidance f.report)⟩

theorem error_exact (f : Fault) : captured.withDefaultHint (Error.ofFault f) = detailedError f := by
  rw [captured_operands]
  cases report : f.report with
  | invalid e => cases advice : e.advice <;>
      simp [Plan.withDefaultHint, Error.ofFault, detailedError, initialHint, report, advice,
        MatchCLI.severity, MatchCLI.messageOf, MatchCLI.guidance, MatchCLI.help, standard]
  | declined e => cases tip : e.tip <;>
      simp [Plan.withDefaultHint, Error.ofFault, detailedError, initialHint, report, tip,
        MatchCLI.severity, MatchCLI.messageOf, MatchCLI.guidance, MatchCLI.hint, standard]

/-- The emitted outer parser produces the public AST or a classified failure
    with exact message, original byte span and explicit or default guidance. -/
theorem captured_parse (policy : Policy) (input : String) :
    captured.run parserSitesAlt policy input =
      match ParserSites.parse policy input with
      | .ok x => .ok x.expr
      | .error f => .error (detailedError f) := by
  rw [Plan.run, captured_inner]
  cases ParserSites.parse policy input with
  | ok _ => rfl
  | error f => exact congrArg Except.error (error_exact f)

theorem captured_success (policy : Policy) (input : String) (expr : Expr)
    (success : captured.run parserSitesAlt policy input = .ok expr) :
    ∃ parsed, ParserSites.parse policy input = .ok parsed ∧ parsed.expr = expr ∧
      parsed.next = input.toList.length ∧ RustParserAnchors.Admitted expr := by
  rw [captured_parse] at success
  cases parsed : ParserSites.parse policy input with
  | error _ => rw [parsed] at success; contradiction
  | ok tree =>
    rw [parsed] at success
    have eq := Except.ok.inj success
    have checked := RustParserAnchors.checked_whole_contract policy input tree
      ((ParserSites.parse_ok policy input tree).mp parsed)
    exact ⟨tree, rfl, eq, checked.1, eq ▸ checked.2.1⟩

theorem captured_failure (policy : Policy) (input : String) (error : Error)
    (failed : captured.run parserSitesAlt policy input = .error error) :
    ∃ fault, ParserSites.parse policy input = .error fault ∧ error.kind = MatchCLI.severity fault.report ∧
      error.message = MatchCLI.messageOf fault.report ∧ error.span = fault.raw.span ∧
      error.hint = some (MatchCLI.guidance fault.report) := by
  rw [captured_parse] at failed
  cases outcome : ParserSites.parse policy input with
  | ok _ => rw [outcome] at failed; contradiction
  | error f =>
    rw [outcome] at failed
    have same := (Except.error.inj failed).symm
    subst error
    exact ⟨f, rfl, rfl, rfl, rfl, rfl⟩

/-- Use the effective policy from the configured request at the original pattern. -/
theorem configured_policy_entry (j : MatchConfig.Job) (cfg : MatchConfig.Checked) :
    captured.run parserSitesAlt (MatchConfig.request j cfg).policy j.pattern =
      match ParserSites.parse (MatchConfig.request j cfg).policy j.pattern with
      | .ok x => .ok x.expr
      | .error f => .error (detailedError f) := captured_parse _ _


end RegexRel.MatchRelB2MirParseRefine
