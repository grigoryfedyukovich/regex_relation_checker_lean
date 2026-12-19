module
public import RegexRel.MatchRelG3Integrated
@[expose] public section
namespace RegexRel.MatchRelG3Integrated
open MatchRelG3Lift (lift parser observe convert)
open MatchRelG3Analyze (run captured captured_frontend_refusal)
open MatchRelG3Measured (Hashes)
open MatchRelG3Domain (Certified Receipt)
open MatchRelG3CliControl (AnalysisError syntaxInput executableMatchReply captured_syntax_stderr)
open MatchRelB2MirClassRefine (classAlt)
open MatchRelA4Unsupported (ofSyntax ofIssue)
open MatchRelG3Analyzed (invocation)
open MatchRelG3Process (published output dispatched)
open MatchConfig (Job Checked request startup)
open MatchOrient (Run)
open MatchCLI (Reply Request Issue SyntaxError Process)
open MatchSource (Samples)
open RegexConfig (Selection)
variable {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {c : Checked} {header : ByteArray}
  {u : Run} {samples : Samples} {r : Receipt} {f : ParserSites.Fault}

theorem syntax_path (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    {issue : SyntaxError} (fault : ParserSites.parse (request j c).policy j.pattern = .error f)
    (kind : f.report = .invalid issue) :
    analyze h j c sel u samples = some (.error (syntaxInput issue)) := by
  have trace : parser classAlt j.pattern (request j c) = some (.error (ofSyntax issue)) := by
    rw [parsed,fault]
    simp only [kind, MatchRelA4Unsupported.rejectionError]
  unfold analyze
  rw [captured_frontend_refusal _ _ (ofSyntax issue) trace]
  rfl

theorem unsupported_path (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    {issue : Issue} (fault : ParserSites.parse (request j c).policy j.pattern = .error f)
    (kind : f.report = .declined issue) :
    analyze h j c sel u samples =
      if u.t.parsingMs < 2^128 then some (.ok (.declined (MatchCLI.earlyDoc (request j c) u.t issue)))
      else none := by
  have trace : parser classAlt j.pattern (request j c) = some (.error (ofIssue issue)) := by
    rw [parsed,fault]
    simp only [kind,MatchRelA4Unsupported.rejectionError]
  unfold analyze
  rw [captured_frontend_refusal _ _ (ofIssue issue) trace]
  change observe u.t.renderingMs
    (((MatchRelA4Unsupported.rejectResult MatchRelA4Unsupported.pinnedGate (request j c) u.t
      (ofIssue issue) sel.backend (MatchOrient.mode sel.orientation)).toOption.map Sum.inr).map
      (fun report => (.ok report,[]))) = _
  rw [MatchRelA4Unsupported.captured_match_unsupported]
  split <;> rfl

/-- This entry evaluates a single parser call and has no reply, diagnostic,
graph, terminal clock index, or validation result among its arguments. -/
def process (h : Hashes) (ext : RegexConfig.Error → String) (j : Job) (sel : Selection)
    (u : Run) (samples : Samples) (json : Bool) (old : Nat) (args : List String) : Option Process :=
  executableMatchReply ext j json sel old MatchRelA4PrettyJson.prettyCall
    (fun cfg => analyze h j cfg sel u samples) args

theorem startup_failure (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    (json : Bool) (old : Nat) (args : List String) {p : Process} (fail : startup ext j = .error p) :
    process h ext j sel u samples json old args = some p := by
  unfold process executableMatchReply
  rw [MatchRelG3CliControl.executable_match_process,fail]

theorem syntax_failure (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    (json : Bool) (old : Nat) (args : List String) {issue : SyntaxError}
    (start : startup ext j = .ok (c,header))
    (fault : ParserSites.parse (request j c).policy j.pattern = .error f)
    (kind : f.report = .invalid issue) :
    process h ext j sel u samples json old args = some ⟨2, header, MatchCLI.syntaxBytes issue⟩ := by
  unfold process executableMatchReply
  rw [MatchRelG3CliControl.executable_match_process,start]
  simp only [syntax_path h sel u samples fault kind, Option.bind_eq_bind, Option.bind_some]
  exact congrArg some (captured_syntax_stderr header args issue)

theorem unsupported_output (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    (json : Bool) (old : Nat) (args : List String) {issue : Issue}
    (start : startup ext j = .ok (c,header))
    (fault : ParserSites.parse (request j c).policy j.pattern = .error f)
    (kind : f.report = .declined issue) :
    process h ext j sel u samples json old args =
      if u.t.parsingMs + u.t.renderingMs < 2^128 then
        some (output j c header sel json (.declined (MatchCLI.earlyDoc (request j c) u.t issue)))
      else none := by
  exact dispatched json sel old (fun cfg => analyze h j cfg sel u samples) args start
    (unsupported_path h sel u samples fault kind) rfl

theorem valid_output (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) (json : Bool) (old : Nat)
    (args : List String) :
    process h ext j sel u samples json old args = published j sel u r json :=
  dispatched json sel old (fun cfg => analyze h j cfg sel u samples) args cert.1
    (admitted platform typed target addressable cert h)
    (MatchRelG3Reply.total_decomposition platform typed cert)

end RegexRel.MatchRelG3Integrated
