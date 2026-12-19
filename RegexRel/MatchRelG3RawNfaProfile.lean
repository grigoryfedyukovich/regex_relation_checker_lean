module

public import RegexRel.MatchRelG1NfaShared
public import RegexRel.MatchRelC3TimedRefinement

@[expose] public section
namespace RegexRel.MatchRelG3RawNfa

open MatchRelE3 (Profile nfaProfile)
open MatchSource (Samples clock)
open RustNfaArena (Nfa NfaWF Resources interpret)
open RustNfaMatch (Report)
open RustPublicParsedMatch (sourceWord)

/-- The ideal route is the same as the validated API. The raw worker has
already inserted its seed, so its effective capacity is at least one. -/
def Fits (profile : Profile) (samples : Samples) (cap timeout : Nat) : Prop :=
  profile.Fits samples (max 1 cap) timeout

theorem fits_positive (profile : Profile) (samples : Samples) {cap timeout : Nat}
    (positive : 0 < cap) : Fits profile samples cap timeout ↔ profile.Fits samples cap timeout := by
  unfold Fits
  rw [max_eq_right (Nat.succ_le_of_lt positive)]

theorem profile_exact {rs : Resources} {g : Nfa}
    (wf : NfaWF rs g) (samples : Samples) (cap timeout : Nat) (subject : String)
    (expr : RustAstAdapter.Expr) :
    ∃ (profile : Profile) (report : Report),
      MatchRelG1.idealProfile .nfa rs g expr .forward subject = some profile ∧
      MatchPolledLoop.backend g rs.stateSlots cap timeout (clock samples) subject = some report ∧
      ((∃ answer, report.stop = .decided answer) ↔ Fits profile samples cap timeout) ∧
      (∀ answer, report.stop = .decided answer →
        (answer = true ↔ sourceWord subject ∈ (interpret g wf).toMathlib.accepts)) ∧
      MatchExactAdmission.Charges subject.length report := by
  obtain ⟨start, keys, first, route, profileRead⟩ :=
    MatchRelE1.oriented_profile_exists .forward subject wf
  change RustNfaStep.startSubset g rs.stateSlots = some start at first
  change RustNfaMatch.Route g rs.stateSlots start (sourceWord subject) keys at route
  obtain ⟨report, ran⟩ := RustNfaMatch.run_total (cap := cap) (deadline := timeout)
    (clock := clock samples) (word := sourceWord subject) wf wf.stateSlots
  have backend := (MatchPolledLoop.backend_eq g rs.stateSlots cap timeout (clock samples) subject).trans ran
  have exact := MatchExactAdmission.exact_completion (cap := cap) (d := timeout) (clock := clock samples)
    wf wf.stateSlots first route
  refine ⟨nfaProfile keys subject.length, report, ?_, backend, ?_, ?_,
    MatchExactAdmission.exact_charges backend⟩
  · simp only [MatchRelG1.idealProfile, profileRead, Option.map_some]
  · have absolute : (∃ r answer, MatchPolledLoop.backend g rs.stateSlots cap timeout (clock samples)
        subject = some r ∧ r.stop = .decided answer) ↔ Fits (nfaProfile keys subject.length) samples cap timeout := by
      simpa only [Fits, Profile.Fits, nfaProfile, MatchRelE1.poll_timely_iff_absolute] using exact
    constructor
    · rintro ⟨answer, stopped⟩
      exact absolute.mp ⟨report, answer, backend, stopped⟩
    · intro fit
      obtain ⟨other, answer, same, stopped⟩ := absolute.mpr fit
      exact ⟨answer, (Option.some.inj (same.symm.trans backend)) ▸ stopped⟩
  · intro answer stopped
    exact ((RustNfaMatch.match_input_contract wf wf.stateSlots ran).2.2.2.2.2 answer stopped).1

end RegexRel.MatchRelG3RawNfa
