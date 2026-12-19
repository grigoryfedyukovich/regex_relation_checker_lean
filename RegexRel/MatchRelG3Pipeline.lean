module

public import RegexRel.MatchRelG3Linked
public import RegexRel.MatchRelA4MatchReportLeaves
public import RegexRel.MatchRelA4ValidateRecord

@[expose] public section
namespace RegexRel.MatchRelG3Pipeline

open MatchConfig (Job request)
open MatchOrient (Run parameters observed)
open MatchReport (afterCheck fromOutcome)
open MatchSource (Samples)
open MatchRelG3Domain (Receipt Certified)
open MatchRelA4Linked (bit)
open MatchRelA4MatchReport (executeWithLeaves capturedReport)
open MatchRelA4ValidateRefine (checkRecord)
open MatchRelF3 (selectedRun)
open MatchRelG2 (timedMeasurements)
open RustPublicParsedMatch (sourceWord)

variable {j : Job} {ext : RegexConfig.Error → String} {sel : RegexConfig.Selection}
  {u : Run} {s : Samples} {r : Receipt}

def workerRun (sel : RegexConfig.Selection) (u : Run) (s : Samples) (r : Receipt) :=
  selectedRun sel (timedMeasurements u s r.analysis.terminal)

def params (j : Job) (u : Run) (r : Receipt) :=
  parameters (request j r.config) r.analysis.graph u.t

def TimeFits (j : Job) (u : Run) (r : Receipt) : Prop :=
  MatchCLI.elapsed (.result (.normal (r.analysis.document j r.config u))) < 2^128

theorem record_identified (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u s r) :
    r.analysis.observation.data = afterCheck (params j u r) j.subject r.analysis.raw u.t.validationMs := by
  obtain ⟨started,rel,_⟩ := cert
  obtain ⟨ready,_⟩ := rel.compiled
  obtain ⟨raw,unique,_,_,analyzed⟩ := MatchArena.raw_exact
    (MatchArena.startup_size platform typed started) rel.parsed ready (workerRun sel u s r)
  have hraw := (unique r.analysis.raw).mp rel.route.rawRun
  rw [← hraw, MatchArena.analysis_eq] at analyzed
  have same := (rel.route.unique _).mp analyzed
  exact congrArg MatchOrient.Observation.data same.symm

theorem validator_agrees (cert : Certified ext j sel u s r) :
    MatchReport.agrees r.analysis.raw.code r.validator.exit.bit := by
  obtain ⟨o,⟨ran,_,claims⟩,_⟩ := cert.2.1.replay
  have checked := cert.2.2.replay
  rw [MatchRelA4.replayImage_eq] at checked
  obtain rfl := Option.some.inj (ran.symm.trans checked)
  exact claims

theorem checked_time (fit : TimeFits j u r) :
    (afterCheck (params j u r) j.subject r.analysis.raw u.t.validationMs).total < 2^128 := by
  have h : (afterCheck (params j u r) j.subject r.analysis.raw u.t.validationMs).total +
      u.t.renderingMs < 2^128 := by
    rw [← MatchReport.report_total _ _ _ _ _ r.analysis.decision]
    exact fit
  exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) h

theorem base_time (fit : TimeFits j u r) :
    u.t.parsingMs + u.t.buildMs + r.analysis.raw.analysis + r.analysis.raw.extraction < 2^128 := by
  have ht := checked_time fit
  rw [(MatchReport.validated_clock ..).2,MatchReport.assemble] at ht
  exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) ht

/-- Before publication the decoded constructor supplies the record passed to
    validation. Its witness and initial total are computed by decoded leaves. -/
theorem report_return (sel : RegexConfig.Selection) (fit : TimeFits j u r) :
    executeWithLeaves capturedReport r.analysis.graph j.subject r.analysis.raw
      (params j u r).cfg u.t.parsingMs u.t.buildMs sel =
        some (fromOutcome (params j u r) j.subject r.analysis.raw) := by
  rw [MatchRelA4MatchReport.captured_report_with_leaves_refines, ite_eq_left (base_time fit)]
  rfl

theorem validation_return (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel u s r) (fit : TimeFits j u r) :
    checkRecord (bit j.rs.stateSlots) u.t.validationMs
        (fromOutcome (params j u r) j.subject r.analysis.raw) r.analysis.graph j.subject =
      some (r.analysis.observation.data, .ok ()) := by
  rw [record_identified platform typed cert]
  exact MatchRelA4ValidateRefine.checkRecord_success _ _ _ _ _ _ _
    (MatchRelG3Linked.certified_linked cert).2 (validator_agrees cert) (checked_time fit)

end RegexRel.MatchRelG3Pipeline
