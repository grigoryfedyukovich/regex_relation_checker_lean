module

public import RegexRel.MatchRelG3Execution
public import RegexRel.MatchRelB2MirAtomRefine
public import RegexRel.MatchRelA4CliDraft
public import RegexRel.MatchRelA4CliJson

@[expose] public section
namespace RegexRel.MatchRelG3Reply

open MatchConfig (Job Checked)
open MatchCLI (Reply Process)
open MatchOrient (Run)
open MatchSource (Samples)
open MatchRelG3Domain (Certified Receipt)
open MatchRelG3Measured (Hashes)
open MatchRelG3Execution (services)
open MatchRelG3Pipeline (params record_identified workerRun)
open MatchRelG3Analyze (run captured Cleanup)
open MatchRelB2MirAtomRefine (atomGrammarAlt atom_grammar_alt_exact)
open MatchRelF3 (reportDocument)

variable {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
  {u : Run} {samples : Samples} {r : Receipt}

def projected (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection)
    (u : Run) (samples : Samples) :=
  run captured (services atomGrammarAlt h j.rs u samples) (MatchRelG3Analyzed.invocation j c sel)

private theorem selected {α : Type} (next : Checked → Option α)
    (c : Checked) (header : ByteArray)
    (start : MatchRelG3Config.executableStartup ext j = .ok (c,header)) :
    (do let (config,_) ← (MatchRelG3Config.executableStartup ext j).toOption; next config) = next c := by
  rw [start]
  rfl

theorem execute_selected (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) :
    projected h j r.config sel u samples =
      if r.analysis.observation.data.total < 2^128 then
        some (.ok r.analysis.observation.data, [.graph,.expression]) else none := by
  have grammar : atomGrammarAlt = MatchRelB2MirGrammarRefine.grammarAlt :=
    atom_grammar_alt_exact.trans MatchRelB2MirGrammarRefine.grammar_alt_exact.symm
  have start : MatchRelG3Config.executableStartup ext j = .ok (r.config,r.header) :=
    (MatchRelG3Config.executable_startup_eq ext j).trans cert.1
  have linked := MatchRelG3Execution.checked_execution platform typed target addressable cert h
  rewrite [← grammar] at linked
  exact (selected (fun c => projected h j c sel u samples) r.config r.header start).symm.trans linked

theorem projected_document (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u samples r) :
    reportDocument u.t.renderingMs r.analysis.observation.data =
      some (r.analysis.document j r.config u) := by
  obtain ⟨ready,_⟩ := cert.2.1.compiled
  obtain ⟨raw,unique,guarantee,_,_⟩ := MatchArena.raw_exact
    (MatchArena.startup_size platform typed cert.1) cert.2.1.parsed ready (workerRun sel u samples r)
  have identical := (unique _).mp cert.2.1.route.rawRun
  have faithful : MatchReport.Faithful j.subject r.analysis.raw := by
    rw [identical]
    exact MatchReport.forward_faithful guarantee.1.1
  rw [record_identified platform typed cert,
    MatchRelF3.report_document_exact _ _ _ _ _ faithful, cert.2.1.decision]
  rfl

/-- Only the fields actually returned by validation are used to reconstruct
the normal public reply. Computing this value takes neither the raw worker
code nor a decision supplied by the release certificate. -/
def fromProjection (rendering : Nat) :
    Option (Except MatchRelA4ValidateDecode.Error MatchReport.Record × List Cleanup) → Option Reply
  | some (.ok data,[.graph,.expression]) => (reportDocument rendering data).map .normal
  | _ => none

def checkedReply (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection)
    (u : Run) (samples : Samples) : Option Reply :=
  fromProjection u.t.renderingMs (projected h j c sel u samples)

theorem checked_reply_exact (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) :
    checkedReply h j r.config sel u samples =
      if r.analysis.observation.data.total < 2^128 then
        some (.normal (r.analysis.document j r.config u)) else none := by
  unfold checkedReply
  rewrite [execute_selected platform typed target addressable cert]
  by_cases fits : r.analysis.observation.data.total < 2^128
  · simp only [fits, ite_true, fromProjection, projected_document platform typed cert, Option.map_some]
  · simp only [fits, ite_false, fromProjection]

/-- Before rendering, the analysis total equals the prefix of the final
total exactly. Inconclusive reports incur no validation cost. -/
theorem total_decomposition (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u samples r) :
    MatchCLI.elapsed (.result (.normal (r.analysis.document j r.config u))) =
      r.analysis.observation.data.total + u.t.renderingMs := by
  rw [record_identified platform typed cert]
  exact MatchReport.report_total _ _ _ _ _ r.analysis.decision

end RegexRel.MatchRelG3Reply
