module

public import RegexRel.MatchSource
public import RegexRel.MatchRelG3NfaReplayFixture

@[expose] public section

namespace RegexRel.MatchRelG3NfaReplayBoundary

open MatchSource

private theorem slice_before_replacement (site : Site) (source : List String)
    (line : Nat) (replacement : String) (after : site.offset + site.lines.length ≤ line) :
    slice site (source.set line replacement) = slice site source := by
  unfold slice
  rw [List.drop_set, ite_eq_right (by omega), List.take_set]
  exact List.set_eq_of_length_le
    ((List.length_take_le _ _).trans (by omega))

private theorem worker_decoder_ignores_replay (source : List String) (replacement : String) :
    decodeNfaMatch (source.set 1775 replacement) = decodeNfaMatch source := by
  unfold decodeNfaMatch lower checkedSites
  simp only [List.all_cons, List.all_nil, agrees,
    slice_before_replacement defaultSite source 1775 replacement (by decide +kernel),
    slice_before_replacement nfaMatchSite source 1775 replacement (by decide +kernel)]
  rfl

private theorem orientation_decoder_ignores_replay (source : List String) (replacement : String) :
    decodeOrientation (source.set 1775 replacement) = decodeOrientation source := by
  unfold decodeOrientation lower checkedSites
  simp only [List.all_cons, List.all_nil, agrees,
    slice_before_replacement orientationSite source 1775 replacement (by decide +kernel),
    slice_before_replacement reverseTextSite source 1775 replacement (by decide +kernel)]
  rfl

/-- The legacy source test does not observe replacement of the original
graph's matches(input) call at analysis.rs line 1776. -/
theorem qualification_ignores_replay_call (sources : Sources) (replacement : String) :
    qualify {sources with analysis := sources.analysis.set 1775 replacement} = qualify sources := by
  unfold qualify
  rw [worker_decoder_ignores_replay, orientation_decoder_ignores_replay]

theorem worker_model_ignores_replay_call (source : List String) (replacement : String)
    (graph : RustNfaArena.Nfa) (slots cap deadline : Nat) (samples : Samples) (input : List Scalar) :
    nfaFromSource (source.set 1775 replacement) graph slots cap deadline samples input =
      nfaFromSource source graph slots cap deadline samples input := by
  rw [nfaFromSource, nfaFromSource, worker_decoder_ignores_replay]

open MatchRelG3NfaReplayFixture

/-- The omitted call matters even with a successful reversed worker. The
modeled public validator accepts the original graph's affirmative replay
and rejects a substituted negative reply. -/
theorem substituted_replay_disagrees :
    let q := MatchConfig.request job config
    let p := MatchOrient.parameters q graph actualRun.t
    MatchOrient.validateWith p job.subject workerRaw actualRun.t.validationMs
      (fun _ => MatchRelG2NfaReplay.replayBit graph job.rs.stateSlots job.subject) actualRun.strict =
        some observation.data ∧
    MatchOrient.validateWith p job.subject workerRaw actualRun.t.validationMs
      (fun _ => some false) actualRun.strict = none := by
  constructor <;> with_unfolding_all rfl

end RegexRel.MatchRelG3NfaReplayBoundary
