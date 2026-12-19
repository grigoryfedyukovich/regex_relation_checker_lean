module

public import RegexRel.MatchRelG3JointAnalysis

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (request)
open MatchSource (asNanos)

/-- The configured cap uses the target word width, the deadline uses
u64 milliseconds, and configuration display uses signed 64-bit integers. -/
def BudgetWidth (wordMax : Nat) (showConfig : Bool) (cap d : Nat) : Prop :=
  cap ≤ wordMax ∧ d < 2^64 ∧ (showConfig = true → cap < 2^63 ∧ d < 2^63)

theorem joint_budget_representable {rs g e s profiles} (wf : RustNfaArena.NfaWF rs g)
    (computed : IdealProfiles rs g e s profiles) (samples : SampleFamily) (showConfig : Bool) :
    (∃ cap d, 0 < cap ∧ 0 < d ∧ BudgetWidth rs.wordMax showConfig cap d ∧
      ∀ impl mode, (profiles impl mode).Fits (samples impl mode) cap d) ↔
    BudgetWidth rs.wordMax showConfig (commonCap profiles) (commonDeadline profiles samples) := by
  constructor
  · rintro ⟨cap,d,_,positive,width,fit⟩
    obtain ⟨capLower,dLower⟩ := (joint_fit_iff profiles samples positive).mp fit
    exact ⟨capLower.trans width.1,dLower.trans_lt width.2.1,fun shown =>
      ⟨capLower.trans_lt (width.2.2 shown).1,dLower.trans_lt (width.2.2 shown).2⟩⟩
  · intro width
    exact ⟨commonCap profiles,commonDeadline profiles samples,(commonCap_bounds wf computed).1,
      commonDeadline_positive profiles samples,width,minimum_joint_fit profiles samples⟩

/-- On a valid positive cap one below the exact common cap, at least
one configured route reports UNKNOWN for any positive deadline. -/
theorem joint_cap_one_below_unknown {j c base samples z g profiles observations}
    (family : CertifiedFamily j c base samples z g profiles observations)
    (justBelow : (request j c).cap + 1 = commonCap profiles) :
    ∃ impl mode, (observations impl mode).data.verdict = .unknown :=
  (joint_unknown_iff family).mpr (.inl (justBelow ▸ Nat.lt_succ_self _))

/-- On a valid positive deadline one below the exact common deadline,
at least one configured route reports UNKNOWN for any positive cap. -/
theorem joint_deadline_one_below_unknown {j c base samples z g profiles observations}
    (family : CertifiedFamily j c base samples z g profiles observations)
    (justBelow : (request j c).deadline + 1 = commonDeadline profiles samples) :
    ∃ impl mode, (observations impl mode).data.verdict = .unknown :=
  (joint_unknown_iff family).mpr (.inr (justBelow ▸ Nat.lt_succ_self _))

/-- Convert the exact common deadline into Rust-style duration parts and
add them to an individual route's start without truncation. -/
theorem joint_deadline_stamp_width (profiles : ProfileFamily) (samples : SampleFamily)
    (impl : RustPublicMembership.Implementation) (mode : MatchOrient.Mode)
    (width : commonDeadline profiles samples < 2^64)
    (sumFits : (samples impl mode).start + asNanos (commonDeadline profiles samples) < 2^128) :
    let start := (samples impl mode).start
    let d := commonDeadline profiles samples
    let parts := MatchRelB1.durationParts (UInt64.ofNat d)
    ((BitVec.ofNat 128 start) +
      BitVec.ofNat 128 (parts.1.toNat * 1000000000 + parts.2.toNat)).toNat =
        start + asNanos d :=
  MatchRelE3.deadline_stamp_width _ _ (commonDeadline_positive profiles samples) width sumFits

end RegexRel.MatchRelG3
