module

public import RegexRel.SourceRelation.Checked.PeakMatch

/-! Discharge both the site test and the aggregate memory test, even at
the first failed reservation. Releases cannot be blocked. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)

theorem after_paid (cfg : NativeConfig) (text : String) (cut : Match42.Cut) (quota : Nat)
    (after : ∀ ev, cut ≠ .prepare ev) (fits : matchCutBytes text cut ≤ quota) :
    Match42.denied cfg (fun _ => quota) quota cut = false := by
  cases cut with
  | prepare ev => exact (after ev rfl).elim
  | search built step =>
    simp only [matchCutBytes,matchOwnerBytes,RunWorker.Cut.liveBytes] at fits
    simp only [Match42.denied,RunWorker.Cut.denied,RunWorker.Cut.liveBytes]
    have slot : ¬ quota < step.bytes := by omega
    simp only [slot,decide_false,Bool.false_or]
    apply Bool.and_eq_false_iff.mpr
    right
    exact decide_eq_false (by omega)
  | report built worker step =>
    simp only [matchCutBytes,matchOwnerBytes,RunReport.Cut.liveBytes] at fits
    simp only [Match42.denied,RunReport.Cut.denied,RunReport.Cut.liveBytes]
    split
    · rfl
    · exact decide_eq_false (by omega)
  | notice held cost =>
    simp only [matchCutBytes] at fits
    exact decide_eq_false (show ¬ (quota < cost ∨ quota < held + cost) by omega)

end RegexRel.SourceRelation.Checked.Peak
