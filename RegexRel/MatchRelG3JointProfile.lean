module

public import RegexRel.MatchRelG1ResourceBounds

@[expose] public section
namespace RegexRel.MatchRelG3

open RustPublicMembership (Implementation)
open RustNfaArena (Nfa NfaWF Resources)
open RustAstAdapter (Expr)
open MatchOrient (Mode)
open MatchRelG1 (idealProfile ideal_profile_bounds)
open MatchRelE3 (Profile leastDeadline leastDeadline_positive)
open MatchSource (Samples)

abbrev ProfileFamily := Implementation → Mode → Profile
abbrev SampleFamily := Implementation → Mode → Samples

/-- Each entry comes from the structural ideal route for that worker
and orientation. The family depends only on the compiled job. -/
def IdealProfiles (rs : Resources) (g : Nfa) (e : Expr) (s : String)
    (profiles : ProfileFamily) : Prop :=
  ∀ impl mode, idealProfile impl rs g e mode s = some (profiles impl mode)

theorem ideal_profiles_exist {rs g} (wf : NfaWF rs g) (e : Expr) (s : String) :
    ∃! profiles, IdealProfiles rs g e s profiles := by
  have each : ∀ impl mode, ∃ p, idealProfile impl rs g e mode s = some p := by
    intro impl mode
    cases impl with
    | nfa =>
      obtain ⟨_,keys,_,_,ideal⟩ := MatchRelE1.oriented_profile_exists mode s wf
      exact ⟨MatchRelE3.nfaProfile keys s.length, by simp [idealProfile,ideal]⟩
    | derivative | antimirov => exact ⟨_,rfl⟩
  let profiles : ProfileFamily := fun impl mode => Classical.choose (each impl mode)
  have computed : IdealProfiles rs g e s profiles := fun impl mode =>
    Classical.choose_spec (each impl mode)
  exact ⟨profiles,computed,fun other h =>
    funext fun impl => funext fun mode =>
      Option.some.inj ((h impl mode).symm.trans (computed impl mode))⟩

def modeMax (f : Mode → Nat) : Nat :=
  max (f .forward) (max (f .reversed) (f .auto))

def routeMax (f : Implementation → Mode → Nat) : Nat :=
  max (modeMax (f .nfa)) (max (modeMax (f .derivative)) (modeMax (f .antimirov)))

private theorem modeMax_le {f : Mode → Nat} {n : Nat} :
    modeMax f ≤ n ↔ ∀ mode, f mode ≤ n := by
  simp only [modeMax,max_le_iff]
  constructor
  · rintro ⟨forward,reversed,auto⟩ mode
    cases mode <;> assumption
  · intro h
    exact ⟨h .forward,h .reversed,h .auto⟩

theorem routeMax_le {f : Implementation → Mode → Nat} {n : Nat} :
    routeMax f ≤ n ↔ ∀ impl mode, f impl mode ≤ n := by
  simp only [routeMax,max_le_iff,modeMax_le]
  constructor
  · rintro ⟨nfa,derivative,antimirov⟩ impl
    cases impl <;> assumption
  · intro h
    exact ⟨h .nfa,h .derivative,h .antimirov⟩

theorem le_routeMax (f : Implementation → Mode → Nat) (impl : Implementation) (mode : Mode) :
    f impl mode ≤ routeMax f :=
  (routeMax_le.mp le_rfl) impl mode

def commonCap (profiles : ProfileFamily) : Nat :=
  routeMax fun impl mode => (profiles impl mode).need

def commonDeadline (profiles : ProfileFamily) (samples : SampleFamily) : Nat :=
  routeMax fun impl mode => leastDeadline (samples impl mode) (profiles impl mode).attempts

theorem commonCap_bounds {rs g e s profiles} (wf : NfaWF rs g)
    (computed : IdealProfiles rs g e s profiles) :
    0 < commonCap profiles ∧ commonCap profiles ≤ s.length + 1 := by
  exact ⟨(ideal_profile_bounds wf (computed .nfa .forward)).1.trans_le
      (le_routeMax (fun impl mode => (profiles impl mode).need) .nfa .forward),
    routeMax_le.mpr fun impl mode => (ideal_profile_bounds wf (computed impl mode)).2.1⟩

theorem commonDeadline_positive (profiles : ProfileFamily) (samples : SampleFamily) :
    0 < commonDeadline profiles samples :=
  (leastDeadline_positive (samples .nfa .forward) (profiles .nfa .forward).attempts).trans_le
    (le_routeMax (fun impl mode => leastDeadline (samples impl mode) (profiles impl mode).attempts)
      .nfa .forward)

theorem joint_fit_iff (profiles : ProfileFamily) (samples : SampleFamily) {cap d : Nat}
    (positive : 0 < d) :
    (∀ impl mode, (profiles impl mode).Fits (samples impl mode) cap d) ↔
      commonCap profiles ≤ cap ∧ commonDeadline profiles samples ≤ d := by
  constructor
  · intro fits
    have bounds := fun impl mode =>
      ((profiles impl mode).fits_iff_bounds (samples impl mode) positive).mp (fits impl mode)
    exact ⟨routeMax_le.mpr fun impl mode => (bounds impl mode).1,
      routeMax_le.mpr fun impl mode => (bounds impl mode).2⟩
  · rintro ⟨capFits,deadlineFits⟩ impl mode
    exact ((profiles impl mode).fits_iff_bounds (samples impl mode) positive).mpr
      ⟨routeMax_le.mp capFits impl mode,routeMax_le.mp deadlineFits impl mode⟩

/-- The required poll sets come from the independently computed profiles.
The separate elapsed reads after the routes stop play no part in these bounds. -/
theorem minimum_joint_fit (profiles : ProfileFamily) (samples : SampleFamily) :
    ∀ impl mode, (profiles impl mode).Fits (samples impl mode) (commonCap profiles)
      (commonDeadline profiles samples) :=
  (joint_fit_iff profiles samples (commonDeadline_positive profiles samples)).mpr ⟨le_rfl,le_rfl⟩

end RegexRel.MatchRelG3
