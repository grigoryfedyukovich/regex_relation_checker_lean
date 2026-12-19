module

public import RegexRel.MatchRelE1Threshold
public import RegexRel.MatchRelE2Admission
public import RegexRel.MatchSource

@[expose] public section
namespace RegexRel.MatchRelE3

open MatchSource (Samples clock asNanos limits Timely)
open RustPublicParsedMatch (sourceWord)

def leastDeadline (samples : Samples) : Nat → Nat
  | 0 => 1
  | n + 1 => clock samples n + 1

theorem leastDeadline_positive (samples : Samples) (attempts : Nat) :
    0 < leastDeadline samples attempts := by
  cases attempts <;> simp [leastDeadline]

theorem timely_iff_deadline {samples : Samples} {d : Nat} (positive : 0 < d) (attempts : Nat) :
    Timely samples d attempts ↔ leastDeadline samples attempts ≤ d := by
  cases attempts with
  | zero => simp only [leastDeadline, Timely, Nat.not_lt_zero, false_implies, implies_true, true_iff]; omega
  | succ n =>
    rw [MatchSource.timely_last]
    exact Nat.succ_le_iff.symm

/-- Both requirements are functions of the oriented ideal route and the
fixed absolute timestamps. -/
structure Profile where
  need : Nat
  attempts : Nat

def Profile.Fits (p : Profile) (samples : Samples) (cap d : Nat) : Prop :=
  p.need ≤ cap ∧ ∀ i < p.attempts, samples.stamps i < samples.start + asNanos d

theorem Profile.fits_iff_bounds (p : Profile) (samples : Samples) {cap d : Nat} (positive : 0 < d) :
    p.Fits samples cap d ↔ p.need ≤ cap ∧ leastDeadline samples p.attempts ≤ d := by
  rw [Profile.Fits, ← timely_iff_deadline positive]
  simp only [Timely, MatchRelE1.poll_timely_iff_absolute]

theorem Profile.fits_mono {p : Profile} {samples : Samples} {cap d cap' d' : Nat}
    (sd : cap ≤ cap') (td : d ≤ d') (fit : p.Fits samples cap d) :
    p.Fits samples cap' d' := by
  refine ⟨fit.1.trans sd, fun i hi => (fit.2 i hi).trans_le ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ td) _

theorem Profile.sufficient {p : Profile} (samples : Samples) (nonzero : 0 < p.need) :
    0 < p.need ∧ 0 < leastDeadline samples p.attempts ∧
      p.Fits samples p.need (leastDeadline samples p.attempts) := by
  have positive := leastDeadline_positive samples p.attempts
  exact ⟨nonzero, positive, (p.fits_iff_bounds samples positive).mpr ⟨le_rfl,le_rfl⟩⟩

def nfaProfile (keys : List RustNfaMatch.Key) (n : Nat) : Profile :=
  ⟨keys.toFinset.card,n⟩

theorem nfa_fit_iff {rs g slots cap d s start keys}
    (samples : Samples) (wf : RustNfaArena.NfaWF rs g) (room : g.states.length ≤ slots)
    (positive : 0 < cap) (first : RustNfaStep.startSubset g slots = some start)
    (route : RustNfaMatch.Route g slots start (sourceWord s) keys) :
    (∃ r b, RustNfaMatch.run g slots cap d (clock samples) (sourceWord s) = some r ∧
      r.stop = .decided b) ↔ (nfaProfile keys s.length).Fits samples cap d := by
  simpa only [MatchPolledLoop.backend_eq, nfaProfile, Profile.Fits] using
    MatchRelE1.positive_cap_exact samples wf room positive first route

def residualProfile [DecidableEq K] (m : RustResidualMatch.Model K) (k : K) (w : List Scalar) : Profile :=
  ⟨(MatchRelE2.idealKeys m k w).toFinset.card,(MatchRelE2.attempted m k w).length⟩

theorem residual_fit_iff [DecidableEq K] (m : RustResidualMatch.Model K) (k : K) (w : List Scalar)
    (samples : Samples) {cap d : Nat} (positive : 0 < cap) :
    (∃ b, (RustResidualMatch.run m (limits cap d samples) k w).stop = .decided b) ↔
      (residualProfile m k w).Fits samples cap d := by
  rw [MatchRelE2.residual_admission_iff]
  simp only [Profile.Fits, residualProfile, limits, max_eq_right (by omega : 1 ≤ cap),
    MatchRelE1.poll_timely_iff_absolute]

theorem nfa_need_positive {g slots start w keys} (path : RustNfaMatch.Route g slots start w keys) :
    0 < (nfaProfile keys w.length).need :=
  Finset.card_pos.mpr ⟨start,List.mem_toFinset.mpr (RustNfaMatch.route_starts path)⟩

theorem residual_need_positive [DecidableEq K] (m : RustResidualMatch.Model K) (k : K) (w : List Scalar) :
    0 < (residualProfile m k w).need :=
  (MatchRelE2.initial_key_counted m k w).2

end RegexRel.MatchRelE3
