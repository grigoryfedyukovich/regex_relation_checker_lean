module

public import RegexRel.MatchRelA4NumericWidths

@[expose] public section
namespace RegexRel.MatchRelG3PublicationWidths

open MatchCLI (Reply Issue)
open MatchJSON (sum)
open MatchConfig (Job Checked Typed request startup)
open MatchOrient (Run)
open MatchSource (Samples)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3Total (Outcome Explains)
open MatchRelA4NumericWidths (MachineReport captured_draft_fits Fits treeScalars)
open MatchRelA4CliJson (capturedSerde)
open MatchRelA4PrettyJson (report)

variable {j : Job} {ext : RegexConfig.Error → String} {c : Checked} {header : ByteArray}
  {u : Run} {samples : Samples} {sel : RegexConfig.Selection} {r : Receipt}

theorem normal_machine_widths (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64)
    (subjectBytes : j.subject.utf8ByteSize < 2^64) (cert : Certified ext j sel u samples r) :
    MachineReport (.normal (r.analysis.document j r.config u)) := by
  obtain ⟨started,rel,_⟩ := cert
  have requestWidths := MatchRelB1.request_bound j sel ext r.config r.header platform typed started
  obtain ⟨_,_,_,_,_,_,_,_,capWidth,_,_,timeoutWidth,_⟩ := requestWidths
  have cap : (request j r.config).cap < 2^64 := capWidth.trans_lt machine
  have subject : j.subject.length < 2^64 := by
    simpa only [show (RustSearchWitness.decode j.subject).length = j.subject.length from
      MatchOrient.send_length .forward j.subject] using
      (MatchRelA3Counters.scalar_count_le_utf8_bytes j.subject).trans_lt subjectBytes
  obtain ⟨ready,_⟩ := rel.compiled
  have wf := ready.2.1
  let sampled := {MatchRelF3.selectedRun sel u with
    clock := MatchSource.clock samples, ms := MatchSource.clock samples r.analysis.terminal}
  obtain ⟨raw, one, guarantee, visited, _⟩ := MatchArena.raw_exact
    (MatchArena.startup_size platform typed started) rel.parsed ready sampled
  have returned : r.analysis.raw = raw := (one _).mp rel.route.rawRun
  have generated := guarantee.2.1.2
  rw [← returned] at visited generated
  refine ⟨wf.wordBound.trans_lt machine, visited.trans_lt cap, generated.trans_lt subject,
    cap, timeoutWidth, ?_⟩
  have decision := rel.decision
  change match r.analysis.decision with
    | .yes found => (MatchReport.makeWitness found).codepoints < 2^64
    | .no _ | .unknown _ => True
  cases code : r.analysis.raw.code <;> rw [code] at decision <;>
    simp only [MatchReport.asDecision, Option.some.injEq, reduceCtorEq] at decision
  · rw [← decision]
    simpa only [MatchReport.makeWitness, String.length_toList] using subject
  · rw [← decision]
    trivial
  · rw [← decision]
    trivial
  · rw [← decision]
    trivial

def IssueAddressable (issue : Issue) : Prop :=
  issue.loc.start < 2^64 ∧ issue.loc.stop < 2^64

theorem issue_from_source_span (pattern : String) (bytes : pattern.utf8ByteSize < 2^64)
    (issue : Issue) (start stop : Nat)
    (source : issue.loc = MatchCLI.place (RustParserStream.sourceSpan pattern start stop)) :
    IssueAddressable issue := by
  rw [IssueAddressable, source]
  exact ⟨(RustParserStream.offset_bounded pattern start).trans_lt bytes,
    (RustParserStream.offset_bounded pattern stop).trans_lt bytes⟩

theorem early_machine_widths (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64) (started : startup ext j = .ok (c,header))
    (issue : Issue) (address : IssueAddressable issue) :
    MachineReport (.declined (MatchCLI.earlyDoc (request j c) u.t issue)) := by
  have check := ((MatchConfig.startup_ok ..).mp started).1
  have effective := (MatchConfig.check_ok ..).mp check
  have sized := (MatchConfig.certified _ _ _ _ platform typed effective).2
  obtain ⟨_, capWidth, _, timeoutWidth, _, _⟩ := MatchConfig.request_limits j c sized
  exact ⟨by change 0 < 2^64; decide, by change 0 < 2^64; decide,
    by change 0 < 2^64; decide, capWidth.trans_lt machine, timeoutWidth, address⟩

theorem early_width_iff_span (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64) (started : startup ext j = .ok (c,header))
    (issue : Issue) :
    MachineReport (.declined (MatchCLI.earlyDoc (request j c) u.t issue)) ↔ IssueAddressable issue :=
  ⟨fun proof => proof.detail, early_machine_widths platform typed machine started issue⟩

theorem evaluated_scalars_fit (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64) (subjectBytes : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r)
    (final : MatchCLI.FitsTime (.result (.normal (r.analysis.document j r.config u)))) :
    let reply := Reply.normal (r.analysis.document j r.config u)
    let call := capturedSerde sel.backend (MatchOrient.mode sel.orientation) reply 0
      (sum (MatchText.metrics reply).2.1 0)
    ∀ leaf ∈ treeScalars 8 false (report call), Fits leaf :=
  captured_draft_fits _ _ _ (normal_machine_widths platform typed machine subjectBytes cert)
    0 (Nat.zero_le _) final

/-- Only a normal observation or an unsupported result reaches the report
    formatter. Rejected startup and syntax errors use other output paths,
    and arena exhaustion produces no report. -/
def reportOf (j : Job) (u : Run) : Outcome → Option Reply
  | .unsupported config _ issue => some (.declined (MatchCLI.earlyDoc (request j config) u.t issue))
  | .evaluated receipt => some (.normal (receipt.analysis.document j receipt.config u))
  | .rejected _ | .invalid _ _ | .noRoom _ => none

/-- This single remaining frontend obligation is stated in original bytes.
    It is only needed on the unsupported branch, never for a successful
    parser/worker receipt or a syntax stderr result. -/
def SpanContract (j : Job) : Prop :=
  ∀ config f issue, ParserSites.parse (request j config).policy j.pattern = .error f →
    f.report = .declined issue → IssueAddressable issue

theorem outcome_report_widths (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64)
    (subjectBytes : j.subject.utf8ByteSize < 2^64) {result : Outcome}
    (explains : Explains ext j sel u samples result) (span : SpanContract j)
    {reply : Reply} (reached : reportOf j u result = some reply) :
    MachineReport reply := by
  unfold Explains at explains
  cases start : startup ext j with
  | error p =>
    simp only [start] at explains
    subst result
    simp [reportOf] at reached
  | ok pair =>
    obtain ⟨cfg,b⟩ := pair
    simp only [start] at explains
    cases parsed : ParserSites.parse (request j cfg).policy j.pattern with
    | error f =>
      simp only [parsed] at explains
      cases route : f.report with
      | invalid issue =>
        simp only [route] at explains
        subst result
        simp [reportOf] at reached
      | declined issue =>
        simp only [route] at explains
        subst result
        have eq := Option.some.inj reached
        subst reply
        exact early_machine_widths platform typed machine start issue (span cfg f issue parsed route)
    | ok x =>
      simp only [parsed] at explains
      split at explains
      · obtain ⟨record,cert,_,rfl⟩ := explains
        have eq := Option.some.inj reached
        subst reply
        exact normal_machine_widths platform typed machine subjectBytes cert
      · subst result
        simp [reportOf] at reached

theorem published_scalar_widths (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (machine : j.rs.wordMax < 2^64)
    (subjectBytes : j.subject.utf8ByteSize < 2^64) (span : SpanContract j)
    {result : Outcome} {reply : Reply} (explains : Explains ext j sel u samples result)
    (reached : reportOf j u result = some reply) (final : MatchCLI.FitsTime (.result reply))
    (ci : MatchCLI.CI) :
    let call := capturedSerde sel.backend (MatchOrient.mode sel.orientation) reply 0
      (sum (MatchText.metrics reply).2.1 0)
    (∀ leaf ∈ treeScalars 8 false (report call), Fits leaf) ∧
      MatchRelA4CliJson.runJson MatchRelA4CliJson.pinnedJson MatchRelA4Numeric.capturedNumericPretty call
        ci =
      .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply),
        MatchRelF3.jsonBytes sel.backend (MatchOrient.mode sel.orientation) reply, ByteArray.empty⟩ := by
  refine ⟨captured_draft_fits _ _ _ (outcome_report_widths platform typed machine subjectBytes
    explains span reached) 0 (Nat.zero_le _) final, ?_⟩
  change MatchCLI.elapsed (.result reply) < 2^128 at final
  rw [MatchRelA4Numeric.captured_numeric_json_publication, ite_eq_left final]

end RegexRel.MatchRelG3PublicationWidths
