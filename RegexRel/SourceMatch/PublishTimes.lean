module
public import RegexRel.SourceMatch.BuiltinRoutes
public import RegexRel.MatchRelG3CliEndpointRelease

/-! The renderer has its own final elapsed read. In particular, the
unsupported path starts with zero rendering time too. The CLI refreshes
it even though the worker and validator were never invoked. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace Publish

open MatchSource (millis)
open MatchRelG3MeterWidths (millis_fits74 DurationReading)
open MatchRelG3Integrated (analyze)

def session (t : Time) (sel : Selection) (ns : Nat) : MatchOrient.Run :=
  {Builtin.session t sel with t := {t.measured with renderingMs := millis ns}}

def attach (ns : Nat) : Wire → Option (Except AnalysisError Reply)
  | some (.ok (.inr x),[]) =>
    some (.ok (.declined {x.document with renderingMs := millis ns}))
  | w => MatchRelG3Lift.observe (millis ns) w

def reply (j : Job) (r : Receipt) (t : Time) (sel : Selection) (ns : Nat) : Reply :=
  .normal (r.analysis.document j r.config (session t sel ns))

theorem document (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (Builtin.session t sel) t.worker r) (ns : Nat) :
    attach ns (Builtin.result r) = some (.ok (reply j r t sel ns)) := by
  have d := MatchRelG3Reply.projected_document platform typed cert
  let changeTime := fun x : MatchJSON.Document => {x with renderingMs := millis ns}
  have change : MatchRelF3.reportDocument (millis ns) r.analysis.observation.data =
      (MatchRelF3.reportDocument (Builtin.session t sel).t.renderingMs
        r.analysis.observation.data).map changeTime := by
    unfold MatchRelF3.reportDocument
    cases MatchRelF3.reportDecision _ <;> rfl
  change (MatchRelF3.reportDocument (millis ns) r.analysis.observation.data).map _ = _
  rw [change,d]
  rfl

theorem width (cert : Certified ext j sel (Builtin.session t sel) t.worker r)
    (valid : t.Valid j.subject.length) (render : DurationReading ns) :
    MatchCLI.FitsTime (.result (reply j r t sel ns)) := by
  have route := cert.2.1.route
  have terminal := MatchRelG3TimeEnvelope.terminal_bound cert.2.1.compiled.1.2.1 route.sampled
  have worker : MatchSource.clock t.worker r.analysis.terminal < 2^74 :=
    (MatchSource.clock_order _ terminal).trans_lt (millis_fits74 (valid.duration _ le_rfl))
  have charge : MatchReport.charge r.analysis.raw.code t.measured.validationMs < 2^74 := by
    unfold MatchReport.charge
    split
    · exact millis_fits74 valid.validation
    · decide
  let doc := r.analysis.document j r.config (session t sel ns)
  change MatchJSON.sum doc.pre.phases doc.renderingMs < 2^128
  apply MatchRelG3MeterWidths.phase_sum_fits
  · exact millis_fits74 valid.parse
  · exact millis_fits74 valid.build
  · change r.analysis.raw.analysis < _
    rw [route.terminalElapsed]
    exact worker
  · change r.analysis.raw.extraction < _
    rw [MatchRelG3.raw_match_extraction_zero route.rawRun]
    decide
  · exact charge
  · exact millis_fits74 render

theorem status (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (Builtin.session t sel) t.worker r) (ns : Nat) :
    MatchCLI.status (reply j r t sel ns) = r.analysis.observation.data.verdict := by
  have dec := cert.2.1.decision
  change MatchCLI.statusOf r.analysis.decision = _
  rw [MatchRelG3Pipeline.record_identified platform typed cert, (MatchReport.kept ..).2.2]
  cases k : r.analysis.raw.code <;> simp [k,MatchReport.asDecision] at dec
  all_goals rw [← dec]; rfl

def declined (cfg : NativeConfig) (t : Time) (ns : Nat)
    (pattern subject : String) (e : MatchCLI.Issue) : Reply :=
  .declined (MatchCLI.earlyDoc (cfg.request pattern subject) {t.measured with renderingMs := millis ns} e)

theorem declined_width {s pat : String} (valid : t.Valid s.length) (render : DurationReading ns)
    (e : MatchCLI.Issue) :
    MatchCLI.FitsTime (.result (declined cfg t ns pat s e)) := by
  have x := millis_fits74 valid.parse
  have y := millis_fits74 render
  change millis (t.parseEnd - t.parseStart) + millis ns < 2^128
  omega

end Publish
end RegexRel.SourceMatch
