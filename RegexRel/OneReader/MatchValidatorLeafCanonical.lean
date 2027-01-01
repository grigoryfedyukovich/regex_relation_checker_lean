import RegexRel.OneReader.MatchValidatorRecord
import RegexRel.OneReader.MatchValidatorLeafExact

/-! The actual compiled recheck terminates on canonical source-worker
reports. Independent replay and the width-checked refresh are obtained
from the graph's well-formedness and the source-language agreement, not
assumed interpreter answers. -/
namespace RegexRel.OneReader.MatchValidatorService
open RustNfaArena (Nfa NfaWF interpret)
open BaseReport (OpaqueValue)
open MatchRelA4BaseReport (Runtime)
open TimedWorker

private theorem claim_definite (code : MatchReport.Code) :
    definite (verdictOf (MatchReport.verdictOf code)) ↔ (MatchReport.claim code).isSome = true := by
  cases code <;> simp [MatchReport.verdictOf,MatchReport.claim,verdictOf,definite]

private theorem claim_agreement (code : MatchReport.Code) (actual : Bool)
    (agreement : MatchReport.agrees code actual)
    (determining : definite (verdictOf (MatchReport.verdictOf code))) :
    agrees (verdictOf (MatchReport.verdictOf code)) actual := by
  cases code <;> cases actual <;> simp_all [MatchReport.verdictOf,MatchReport.claim,
    MatchReport.agrees,verdictOf,definite,agrees]

private theorem packed_verdict (runtime : Runtime) (enc : OpaqueValue) (p : MatchReport.Parameters)
    (subject : String) (raw : MatchReport.RawResult) :
    (packRecord runtime enc (MatchReport.fromOutcome p subject raw)).verdict =
      verdictOf (MatchReport.verdictOf raw.code) := by
  rw [MatchReport.assemble]
  rfl

/-- Complete successful validation of an actual constructed report. The
language-claim condition is the existing independent worker contract;
the witness relation is retired even if the old and new strings agree. -/
theorem record_from_outcome_strict_exact {image : Array String}
    (gate : strictCheck image = true) (replayChecks : ReplayChecks image)
    (refreshGate : BaseReport.refreshCapture.check image = true)
    (typedRefresh : Refresh.admitted Refresh.text = true)
    (runtime : Runtime) (enc : OpaqueValue) (p : MatchReport.Parameters)
    (g : Nfa) (wf : NfaWF (graphReserve g) g)
    (subject : String) (raw : MatchReport.RawResult) (elapsed : Nat)
    (claims : ∀ answer, MatchReport.claim raw.code = some answer →
      (answer = true ↔ NfaBridge.word subject ∈ (interpret g wf).toMathlib.accepts))
    (fit : (MatchReport.afterCheck p subject raw elapsed).total < 2^128) :
    ∃ actual fuel,
      replay image (BuilderEntry.encodeNfa g) subject = some (.bool actual) ∧
      MatchReport.agrees raw.code actual ∧
      ∀ k, invokeStrict image elapsed
        (BaseReport.encodeRecord runtime enc .«match» none (MatchReport.fromOutcome p subject raw))
        (BuilderEntry.encodeNfa g) subject (fuel+k) =
        some (.node "Ok" [.node "()" []],
          BaseReport.encodeRecord runtime enc .«match» none (MatchReport.afterCheck p subject raw elapsed),
          if (MatchReport.claim raw.code).isSome then retireRecord (MatchReport.fromOutcome p subject raw) else .released) := by
  obtain ⟨actual,modeled,language⟩ := RustNfaStep.matches_correct wf _ (Nat.le_refl _) (NfaBridge.word subject)
  have replayed : replay image (BuilderEntry.encodeNfa g) subject = some (.bool actual) := by
    rw [replay_exact replayChecks g wf subject,modeled]
    rfl
  have agreement : MatchReport.agrees raw.code actual := by
    intro answer claimed
    have same := (language.trans (claims answer claimed).symm)
    cases actual <;> cases answer <;> simp_all
  let x := MatchReport.fromOutcome p subject raw
  let r := packRecord runtime enc x
  have verdict : r.verdict = verdictOf (MatchReport.verdictOf raw.code) := packed_verdict runtime enc p subject raw
  have packed : Validate.report r (Validate.times r.timings) =
      BaseReport.encodeRecord runtime enc .«match» none x := packRecord_exact runtime enc x
  by_cases determining : definite r.verdict
  · have claim : (MatchReport.claim raw.code).isSome = true :=
      (claim_definite raw.code).mp (verdict ▸ determining)
    have agreed : agrees r.verdict actual := verdict.symm ▸ claim_agreement raw.code actual agreement (verdict ▸ determining)
    have totalFits : (MatchReport.commitCheck x elapsed).total < 2^128 := by
      simpa [MatchReport.afterCheck,claim,x] using fit
    have measured := refreshRecord_exact refreshGate typedRefresh runtime enc x elapsed totalFits
    obtain ⟨fuel,ran⟩ := invokeStrict_agreement gate elapsed r (BuilderEntry.encodeNfa g) subject actual
      (refreshedRecordTiming x elapsed) agreed replayed measured
    refine ⟨actual,fuel,replayed,agreement,fun k => ?_⟩
    rw [packed] at ran
    have finished := ran k
    rw [agreement_expected runtime enc x _ _ _ _ agreed] at finished
    simpa [MatchReport.afterCheck,claim,x] using finished
  · have claim : (MatchReport.claim raw.code).isSome = false := by
      cases h : (MatchReport.claim raw.code).isSome
      · rfl
      · exact False.elim (determining (verdict.symm ▸ (claim_definite raw.code).mpr h))
    obtain ⟨fuel,ran⟩ := invokeStrict_nondefinite gate elapsed r (BuilderEntry.encodeNfa g) subject
      determining actual .released
    refine ⟨actual,fuel,replayed,agreement,fun k => ?_⟩
    rw [packed] at ran
    have finished := ran k
    rw [nondefinite_expected runtime enc x _ _ _ _ _ determining] at finished
    simpa [MatchReport.afterCheck,claim,x] using finished

/-- Apply the canonical source-worker theorem directly. Both replay and
claim truth are obtained using the independent language of the exact
graph built for this source pattern. -/
theorem canonical_source_invoke_strict {image : Array String}
    (gate : strictCheck image = true) (replayChecks : ReplayChecks image)
    (refreshGate : BaseReport.refreshCapture.check image = true)
    (typedRefresh : Refresh.admitted Refresh.text = true)
    {cfg : MatchRelG3RawNfa.NativeConfig} {pattern subject : String}
    {tree : RustParserRecursive.Parsed} {n : Nat}
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : SourceMatch.Size.required tree.expr cfg.cap.toNat = .ok n)
    (small : cfg.cap.toNat ≤ 2^20)
    {deadline : Nat} {samples : MatchSource.Samples} {g : Nfa}
    {worker : RustNfaMatch.Report} {out : Output}
    (source : SourceWorkerContract image cfg pattern subject deadline samples tree g worker out)
    (runtime : Runtime) (enc : OpaqueValue) (p : MatchReport.Parameters) (elapsed : Nat)
    (fit : (MatchReport.afterCheck p subject out.report elapsed).total < 2^128) :
    ∃ actual fuel,
      replay image (BuilderEntry.encodeNfa g) subject = some (.bool actual) ∧
      MatchReport.agrees out.report.code actual ∧
      ∀ k, invokeStrict image elapsed
        (BaseReport.encodeRecord runtime enc .«match» none (MatchReport.fromOutcome p subject out.report))
        (BuilderEntry.encodeNfa g) subject (fuel+k) =
        some (.node "Ok" [.node "()" []],
          BaseReport.encodeRecord runtime enc .«match» none (MatchReport.afterCheck p subject out.report elapsed),
          if (MatchReport.claim out.report.code).isSome then retireRecord (MatchReport.fromOutcome p subject out.report)
          else .released) := by
  obtain ⟨built,_,_,_,_,_,_,_,claimed,_,_⟩ := source
  obtain ⟨other,otherBuilt,valid,reserve,language⟩ := canonicalGraph parsed sized small
  have same : other = g := Option.some.inj (otherBuilt.symm.trans built)
  subst other
  have wf : NfaWF (graphReserve g) g := reserve.symm ▸ valid
  apply record_from_outcome_strict_exact gate replayChecks refreshGate typedRefresh runtime enc p g wf subject out.report elapsed
  · intro answer status
    have truth := claimed answer status
    have accepted := language (NfaBridge.word subject)
    exact truth.trans accepted.symm
  · exact fit

end RegexRel.OneReader.MatchValidatorService
