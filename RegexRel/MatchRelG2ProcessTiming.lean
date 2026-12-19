module

public import RegexRel.MatchArena
public import RegexRel.MatchRelG2MeteredReport

@[expose] public section
namespace RegexRel.MatchRelG2MeteredReport

open MatchOrient (Run Observation observed parameters)
open MatchReport (RawResult normalized asDecision)
open MatchConfig (Job Checked Sized request startup)

/-- The configured text publication path uses the exact arithmetic total
from the same worker and the process measurements. The u128 guard is
evaluated against that sum before publication. -/
theorem configured_process_total {j : Job} {c : Checked} (sized : Sized j.rs.wordMax c.val)
    {z : RustParserRecursive.Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {ext : RegexConfig.Error → String} {configBytes : ByteArray}
    (started : startup ext j = .ok (c, configBytes))
    {u : Run} {x : Observation} {g : RustNfaArena.Nfa} {raw : RawResult} {meter : Meter}
    (source : MatchArena.Origin j c z u x (g,raw)) (metered : meter.Matches raw)
    (ordinary : u.guardT = false) :
    let total := u.t.parsingMs + u.t.buildMs + meter.elapsedMs +
      MatchReport.charge raw.code u.t.validationMs + u.t.renderingMs
    ∃ decision, asDecision j.subject raw.code = some decision ∧
      let doc := normalized (parameters (request j c) g u.t) raw u.t.validationMs u.t.renderingMs decision
      let o := MatchCLI.Outcome.result (.normal doc)
      doc.pre.phases = x.data.phases ∧ doc.pre.counters = x.data.counters ∧
      MatchCLI.elapsed o = total ∧
      MatchArena.runDirect ext j u =
        if total < 2^128 then some (MatchConfig.attach configBytes
          (MatchText.send j.stats (MatchConfig.policy c j.rule) o)) else none := by
  obtain ⟨decision,checked,ran⟩ := MatchArena.direct_lines sized parsed started source
  have numeric := normalized_worker_meter metered u.backend u.orientation (request j c) g u.t decision
  have report := congrArg Observation.data source.2.2
  refine ⟨decision,checked,numeric.2.1.trans (congrArg MatchReport.Record.phases report.symm),
    numeric.1.trans (congrArg MatchReport.Record.counters report.symm),
    numeric.2.2.1,?_⟩
  rw [ran, ordinary, MatchLines.run_lines, MatchBytes.run_ref, MatchText.runText, numeric.2.2.1]
  split <;> rfl

end RegexRel.MatchRelG2MeteredReport
