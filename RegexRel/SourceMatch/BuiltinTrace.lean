module

public import RegexRel.SourceMatch.BuiltinFit

/-! Replay has a mathematical bit on every built graph. Rust only calls it
for YES and NO. These equations expose that distinction in the event list. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

open MatchRelA4ValidateCaptured (captured)
open MatchRelA4ValidateRefine (ofRecord)
open MatchReport (claim fromOutcome afterCheck)

def observed (g : Nfa) (slots : Nat) (s : String) (raw : RawResult)
    (ms : Nat) (tr : Validator.Trace) : List Report.Event :=
  match claim raw.code with
  | none => []
  | some _ => [.start,.observed g slots s tr,.elapsed ms,.refresh]

theorem trace (m : MatchRelA4Matches.Methods) (timing : MatchJSON.Measured)
    (g : Nfa) (slots : Nat) (s : String) (prm : MatchReport.Parameters)
    (raw : RawResult) (tr : Validator.Trace)
    (played : Validator.traced m g slots s = some tr)
    (agree : MatchReport.agrees raw.code tr.result.exit.bit)
    (ok : Report.validate m timing g slots s (fromOutcome prm s raw) =
      some (afterCheck prm s raw timing.validationMs,.ok ())) :
    Report.traced m timing g slots s (fromOutcome prm s raw) =
      some (observed g slots s raw timing.validationMs tr,
        afterCheck prm s raw timing.validationMs,.ok ()) := by
  let y := fromOutcome prm s raw
  let z := afterCheck prm s raw timing.validationMs
  have verdict : (ofRecord y).verdict =
      MatchRelA4ValidateRefine.toVerdict (MatchReport.verdictOf raw.code) := by
    unfold y
    rw [MatchReport.assemble]
    rfl
  cases h : claim raw.code with
  | none =>
    have skipped : MatchRelA4ValidateCaptured.captured.shouldValidate (ofRecord y).verdict = false := by
      rw [verdict]
      cases k : raw.code <;> rw [k] at h <;> first | rfl | contradiction
    rw [Report.trace_bypass _ _ _ _ _ _ skipped,observed,afterCheck,h]
    rfl
  | some b =>
    have check : MatchRelA4ValidateCaptured.captured.shouldValidate (ofRecord y).verdict = true := by
      rw [verdict]
      cases k : raw.code <;> rw [k] at h <;> first | rfl | contradiction
    have same : tr.result.exit.bit = MatchRelA4ValidateCaptured.captured.claimed (ofRecord y).verdict := by
      rw [agree b h,verdict]
      cases k : raw.code <;> rw [k] at h <;> cases h <;> rfl
    have seen := Report.trace_checked m timing g slots s y z tr check played same ok
    have cost : z.phases.validate = timing.validationMs := by
      unfold z
      rw [(MatchReport.validated_clock ..).1]
      change MatchReport.charge raw.code _ = _
      cases k : raw.code <;> rw [k] at h <;> first | rfl | contradiction
    rw [cost] at seen
    rw [observed,h]
    exact seen

def CheckedTrace (j : Job) (t : Time) (sel : Selection) (r : Receipt) : Prop :=
  ∃ tr, Validator.traced Public.methods r.analysis.graph j.rs.stateSlots j.subject = some tr ∧
    tr.result.exit.bit = r.validator.exit.bit ∧
    Report.traced Public.methods t.measured r.analysis.graph j.rs.stateSlots j.subject
      (fromOutcome (params j (session t sel) r) j.subject r.analysis.raw) =
      some (observed r.analysis.graph j.rs.stateSlots j.subject r.analysis.raw
        t.measured.validationMs tr,r.analysis.observation.data,.ok ())

theorem checked_trace (pin : BuiltinPin.load files = some p)
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (session t sel) t.worker r)
    (total : r.analysis.observation.data.total < 2^128) :
    CheckedTrace j t sel r := by
  obtain ⟨tr,played,same⟩ := Option.map_eq_some_iff.mp (replay pin cert)
  have agree := MatchRelG3Pipeline.validator_agrees cert
  have ok := validate pin platform typed cert total
  refine ⟨tr,played,same,?_⟩
  rw [record_identified platform typed cert] at ok ⊢
  exact trace _ _ _ _ _ _ _ _ played (same.symm ▸ agree) ok

end RegexRel.SourceMatch.Builtin
