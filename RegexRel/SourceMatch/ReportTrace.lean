module

public import RegexRel.SourceMatch.ReportMetadata

/-!
# Ordered validation events

`traced` instruments the captured plan, including the independent
validator's byte trace. It observes the replay result before deciding
whether to call the elapsed and timing refresh operations. Erasing these
events is exact, including failures of replay or of timing arithmetic.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig parameters observedRaw resultRecord)
open MatchJSON (Measured)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

namespace Report

open MatchRelA4Matches (Methods)
open RustNfaArena (Nfa)
open MatchReport (Record)
open MatchRelA4ValidateDecode (Error Plan)
open MatchRelA4ValidateCaptured (captured)
open MatchRelA4ValidateRefine (ofRecord toRecord recordServices record_round_trip
  checkRecordWithDebug)
open MatchRelG3Diagnostic (debugString)
open RustPublicParsedMatch (sourceWord)

inductive Event
  | start
  | observed (graph : Nfa) (slots : Nat) (subject : String) (trace : Validator.Trace)
  | mismatch (claimed actual : Bool)
  | elapsed (ms : Nat)
  | refresh

def traced (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record) : Option (List Event × Record × Except Error Unit) := do
  let saved := ofRecord y
  let svc := recordServices debugString timing.validationMs
  if captured.shouldValidate saved.verdict then
    let started ← svc.now
    let trace ← Validator.traced m g slots s
    let claimed := captured.claimed saved.verdict
    let actual := trace.result.exit.bit
    if captured.isError actual claimed then
      let message := captured.template.message (svc.debugInput s) claimed actual
      return ([.start, .observed g slots s trace, .mismatch claimed actual],
        toRecord saved, .error (.internal message))
    else
      let (updated, result) ← captured.finish svc saved started
      return ([.start, .observed g slots s trace, .elapsed updated.timings.phases.validate,
        .refresh], toRecord updated, result)
  else return ([], toRecord saved, .ok ())

theorem erase_trace (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record) :
    (traced m timing g slots s y).map Prod.snd = validate m timing g slots s y := by
  unfold traced validate checkRecordWithDebug Plan.run replay
  dsimp only
  split
  · cases Validator.traced m g slots s with
    | none => rfl
    | some t =>
      simp only [show (recordServices debugString timing.validationMs).now = some 0 from rfl,
        Option.bind_eq_bind, Option.bind_some, Option.map_some]
      split
      · rfl
      · cases captured.finish (recordServices debugString timing.validationMs) (ofRecord y) 0 <;> rfl
  · rfl

theorem trace_bypass (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record)
    (skipped : captured.shouldValidate (ofRecord y).verdict = false) :
    traced m timing g slots s y = some ([], y, .ok ()) := by
  simp only [traced, skipped, Bool.false_eq_true, ↓reduceIte, record_round_trip]
  rfl

theorem trace_checked (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y z : Record) (t : Validator.Trace)
    (checking : captured.shouldValidate (ofRecord y).verdict = true)
    (played : Validator.traced m g slots s = some t)
    (agreed : t.result.exit.bit = captured.claimed (ofRecord y).verdict)
    (accepted : validate m timing g slots s y = some (z, .ok ())) :
    traced m timing g slots s y =
      some ([.start, .observed g slots s t, .elapsed z.phases.validate, .refresh], z, .ok ()) := by
  rw [← erase_trace] at accepted
  have noErr : captured.isError t.result.exit.bit (captured.claimed (ofRecord y).verdict) = false := by
    rw [agreed]
    simp [captured, Plan.isError]
  simp only [traced, checking, ↓reduceIte,
    show (recordServices debugString timing.validationMs).now = some 0 from rfl,
    Option.bind_eq_bind, Option.bind_some, played, noErr, Bool.false_eq_true] at accepted ⊢
  cases fin : captured.finish (recordServices debugString timing.validationMs) (ofRecord y) 0 with
  | none => rw [fin] at accepted; contradiction
  | some updated =>
    rcases updated with ⟨report, result⟩
    rw [fin] at accepted
    change some (toRecord report, result) = some (z, .ok ()) at accepted
    cases accepted
    rfl

def mismatchError (s : String) (claim actual : Bool) : Error :=
  .internal ("match(" ++ debugString s ++ ") reported " ++ toString claim ++
    " but independent NFA replay says " ++ toString actual)

theorem trace_mismatch (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record) (t : Validator.Trace) (b : Bool)
    (checking : captured.shouldValidate (ofRecord y).verdict = true)
    (claim : captured.claimed (ofRecord y).verdict = b)
    (played : Validator.traced m g slots s = some t)
    (different : t.result.exit.bit ≠ b) :
    traced m timing g slots s y =
      some ([.start, .observed g slots s t, .mismatch b t.result.exit.bit], y,
        .error (mismatchError s b t.result.exit.bit)) := by
  have err : captured.isError t.result.exit.bit b = true := by
    simp [captured, Plan.isError, different]
  simp only [traced, checking, ↓reduceIte,
    show (recordServices debugString timing.validationMs).now = some 0 from rfl,
    Option.bind_eq_bind, Option.bind_some, played, claim, err, record_round_trip]
  rfl

theorem reject_mismatch (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record) (b actual : Bool)
    (claim : MatchReportValidation.claim (ofRecord y).verdict = some b)
    (played : replay m slots g s = some actual) (different : actual ≠ b) :
    validate m timing g slots s y = some (y, .error (mismatchError s b actual)) := by
  rw [validate, checkRecordWithDebug, MatchRelA4ValidateRefine.captured_mismatch
    _ _ _ _ _ 0 _ _ claim rfl played different]
  simp only [Option.map_some, record_round_trip]
  rfl

theorem missing_replay (m : Methods) (timing : Measured) (g : Nfa) (slots : Nat)
    (s : String) (y : Record) (b : Bool)
    (claim : MatchReportValidation.claim (ofRecord y).verdict = some b)
    (missing : replay m slots g s = none) :
    validate m timing g slots s y = none := by
  rw [validate, checkRecordWithDebug, MatchRelA4ValidateRefine.captured_refines, claim]
  simp only [show (recordServices debugString timing.validationMs).now = some 0 from rfl,
    Option.bind_some, missing, Option.bind_none, Option.map_none]

def expectedEvents (x : MatchRelC3Timed.Invocation) (timing : Measured)
    (o : MatchRelA4.Observation) : RustNfaMatch.Stop → List Event
  | .decided _ => [.start, .observed x.graph x.slots x.subject
      (Validator.record x.subject 0 (sourceWord x.subject) o), .elapsed timing.validationMs, .refresh]
  | .timeout | .stateLimit _ => []

theorem source_trace (pin : NfaPin.load files = some p)
    (cfg : NativeConfig) (timing : Measured) (width : PhasesFit timing)
    (e : NfaEvidence files f mem hash x stride r out o) :
    (draft cfg timing x.graph x.subject out.live.report).bind
        (traced (Edges.methods f mem) timing x.graph x.slots x.subject) =
      some (expectedEvents x timing o r.stop,
        resultRecord cfg timing x.graph x.samples x.subject r, .ok ()) := by
  rw [draft_exact cfg timing width e, Option.bind_some]
  let y := MatchReport.fromOutcome (parameters cfg timing x.graph) x.subject
    (observedRaw x.samples x.subject r)
  let z := resultRecord cfg timing x.graph x.samples x.subject r
  have verdict : (ofRecord y).verdict =
      MatchRelA4ValidateRefine.toVerdict (MatchReport.verdictOf (MatchOrient.nfaCode r.stop)) := by
    unfold y
    rw [MatchReport.assemble]
    rfl
  cases stop : r.stop with
  | decided answer =>
    have played := e.validation
    simp only [NfaPin.validate, NfaPin.link, pin, Option.map_some, Option.bind_some] at played
    have check : captured.shouldValidate (ofRecord y).verdict = true := by
      rw [verdict, stop]
      cases answer <;> rfl
    have same : o.exit.bit = captured.claimed (ofRecord y).verdict := by
      rw [e.agrees answer stop, verdict, stop]
      cases answer <;> rfl
    have seen := trace_checked _ _ _ _ _ y z _ check played same (validate_exact pin cfg timing width e)
    have charge : z.phases.validate = timing.validationMs := by
      unfold z
      rw [(timing_fields cfg timing x r).1, stop]
      rfl
    rw [charge] at seen
    exact seen
  | stateLimit _ | timeout =>
    have skip : captured.shouldValidate (ofRecord y).verdict = false := by
      rw [verdict, stop]
      rfl
    have same := trace_bypass (Edges.methods f mem) timing x.graph x.slots x.subject y skip
    have accepted := validate_exact pin cfg timing width e
    rw [← erase_trace, same] at accepted
    have yz : y = z := congrArg Prod.fst (Option.some.inj accepted)
    exact same.trans (by rw [yz]; rfl)

end Report
end RegexRel.SourceMatch
