module

public import RegexRel.MatchRelG3PublicationWidths
public import RegexRel.MatchRelB2MirFaultSpans
public import RegexRel.MatchRelB2MirEndpoint

@[expose] public section
namespace RegexRel.MatchRelG3ParserSpanContract

open MatchConfig (Job request)
open MatchCLI (locationOf place)
open MatchRelB2MirFaultSpans (SourceLocation parse_fault_location location_bounds)
open MatchRelG3PublicationWidths (IssueAddressable SpanContract)

theorem addressable_pattern (j : Job) (bytes : j.pattern.utf8ByteSize < 2^64) : SpanContract j := by
  intro config fault issue parsed report
  have valid := parse_fault_location (request j config).policy j.pattern fault parsed
  rw [report] at valid
  have bounds := location_bounds j.pattern issue.loc valid
  exact ⟨bounds.1.trans_lt bytes, bounds.2.trans_lt bytes⟩

/-- Also applies to syntax errors, which bypass publication of a declined
    report. These are the emitted locations, including the native EOF
    location when it differs from the semantic error span. -/
theorem any_diagnostic_fits (p : RegexSourceLanguage.Policy) (pattern : String)
    (bytes : pattern.utf8ByteSize < 2^64) (fault : ParserSites.Fault)
    (parsed : ParserSites.parse p pattern = .error fault) :
    (locationOf fault.report).start < 2^64 ∧ (locationOf fault.report).stop < 2^64 := by
  have valid := parse_fault_location p pattern fault parsed
  have bounds := location_bounds pattern _ valid
  exact ⟨bounds.1.trans_lt bytes, bounds.2.trans_lt bytes⟩

theorem captured_parser_location (p : RegexSourceLanguage.Policy) (pattern : String)
    (address : MatchRelB2MirEndpoint.Address) (fault : MatchRelB2MirParse.Error)
    (parsed : MatchRelB2MirEndpoint.parse p pattern address = .error fault) :
    SourceLocation pattern (place fault.span) := by
  rw [MatchRelB2MirEndpoint.parse_exact, MatchRelB2MirClassRefine.full_wire_exact,
    MatchRelB2MirWire.public_parse_exact] at parsed
  cases result : ParserSites.parse p pattern with
  | ok x =>
    rw [result] at parsed
    cases parsed
  | error f =>
    rw [result] at parsed
    have same := Except.error.inj parsed
    subst fault
    exact parse_fault_location p pattern f result


end RegexRel.MatchRelG3ParserSpanContract
