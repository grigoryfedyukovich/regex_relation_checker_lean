module

public import RegexRel.MatchArena
public import RegexRel.MatchRelE3Profile

@[expose] public section

namespace RegexRel.MatchRelD4Exact

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch
open RustResidualAlgebra (Reg)
open MatchOrient MatchReport
open MatchRelE3 (Profile residualProfile)

/-- The profile is computed from the same exact start key and oriented
scalar sequence as the selected residual worker. -/
def routeProfile (impl : Implementation) (residualWorker : impl ≠ .nfa)
    (mode : Mode) (source : Expr) (subject : String) : Profile :=
  match impl with
  | .nfa => False.elim (residualWorker rfl)
  | .derivative =>
      residualProfile brzozowski (Reg.fromExpr (orient mode source)) (sourceWord (send mode subject))
  | .antimirov =>
      residualProfile antimirov (RustAntimirovSearch.sourceForm (orient mode source))
        (sourceWord (send mode subject))

/-- A raw zero cap still allows the seeded slot. Positive validated caps
make the same predicate with the unmodified configured cap. -/
def Fits (profile : Profile) (lim : MatchOrient.Limits) : Prop :=
  profile.need ≤ max 1 lim.maxStates ∧ ∀ i < profile.attempts, lim.clock i < lim.deadline

structure Exact (source : Expr) (subject : String) (raw : RawResult)
    (profile : Profile) (lim : MatchOrient.Limits) : Prop where
  correct : Correct source.denote subject raw
  decides : (∃ answer, claim raw.code = some answer) ↔ Fits profile lim
  blocked : (raw.code = .limit ∨ raw.code = .timeout) ↔ ¬ Fits profile lim
  metered : ∀ answer, claim raw.code = some answer →
    raw.visited = profile.need ∧ raw.generated = profile.attempts

private theorem exact_oriented_model {K : Type} [DecidableEq K] (m : Model K) (start : K)
    (mode : Mode) (source : Expr) (subject : String) (lim : MatchOrient.Limits) (ms : Nat)
    (language : m.language start = (orient mode source).denote) :
    Exact source subject (receive mode (MatchOrient.residual m start lim (send mode subject) ms))
      (residualProfile m start (sourceWord (send mode subject))) lim := by
  let word := sourceWord (send mode subject)
  let out := run m lim start word
  let raw := receive mode (MatchOrient.residual m start lim (send mode subject) ms)
  have displayed : raw = emit subject (residualCode out.stop) out.after.states.length
      out.after.generated ms := receive_emit mode subject _ _ _ _
  have correct : Correct source.denote subject raw :=
    (transport (expr_language source mode subject)).mpr (by
      rw [← language]
      exact residual_correct m start lim (send mode subject) ms)
  have claimEq (answer : Bool) : claim raw.code = some answer ↔ out.stop = .decided answer := by
    rw [displayed]
    exact (residual_claim out.stop answer).1
  have admission : (∃ answer, claim raw.code = some answer) ↔
      Fits (residualProfile m start word) lim := by
    simp only [claimEq]
    exact MatchRelE2.residual_admission_iff m lim start word
  have safe := (run_safe m lim start word).1
  refine ⟨correct, admission, ?_, ?_⟩
  · change (raw.code = .limit ∨ raw.code = .timeout) ↔ ¬ Fits (residualProfile m start word) lim
    rw [← admission]
    simp only [claimEq]
    rw [displayed]
    change (residualCode out.stop = .limit ∨ residualCode out.stop = .timeout) ↔
      ¬ ∃ b, out.stop = .decided b
    cases stop : out.stop with
    | decided b =>
        cases b <;> simp [residualCode, decision]
    | timeout | stateLimit => simp [residualCode]
    | invalidStorage => exact False.elim (safe stop)
  · intro answer h
    have decided := (claimEq answer).mp h
    obtain ⟨_, selected, attempted⟩ :=
      MatchRelE2.decided_profile (s := seed start) (k := start) (start_good m start) rfl decided
    have nodup := (walk_contract m lim (seed start) start word (start_good m start) rfl).nodup
    have seeded := (MatchRelE2.initial_key_counted m start word).1
    have initial : (seed start).states.toFinset = {start} := by simp [seed]
    have keyset : out.after.states.toFinset = (MatchRelE2.idealKeys m start word).toFinset := by
      change out.after.states.toFinset = (seed start).states.toFinset ∪
        (MatchRelE2.idealKeys m start word).toFinset at selected
      simpa [initial, seeded] using selected
    change raw.visited = (residualProfile m start word).need ∧
      raw.generated = (residualProfile m start word).attempts
    rw [displayed]
    constructor
    · change out.after.states.length = (MatchRelE2.idealKeys m start word).toFinset.card
      rw [← keyset]
      exact (List.toFinset_card_of_nodup nodup).symm
    · change out.after.generated = (MatchRelE2.attempted m start word).length
      change out.after.generated = (seed start).generated + (MatchRelE2.attempted m start word).length at attempted
      simpa only [show (seed start).generated = 0 from rfl, Nat.zero_add] using attempted

/-- Exact admission on the actual raw model entry point for either residual
worker and any orientation. Every claim refers to the original subject. -/
theorem oriented_residual_exact (rs : Resources) (g : Nfa) (source : Expr)
    (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (lim : MatchOrient.Limits) (subject : String) (ms : Nat) :
    ∃ raw, MatchArena.invoke rs g source impl mode lim subject ms = some raw ∧
      Exact source subject raw (routeProfile impl residualWorker mode source subject) lim := by
  cases impl with
  | nfa => exact False.elim (residualWorker rfl)
  | derivative =>
      refine ⟨_, rfl, exact_oriented_model brzozowski (Reg.fromExpr (orient mode source))
        mode source subject lim ms ?_⟩
      exact Reg.fromExpr_correct (orient mode source)
  | antimirov =>
      refine ⟨_, rfl, exact_oriented_model antimirov (RustAntimirovSearch.sourceForm (orient mode source))
        mode source subject lim ms ?_⟩
      simpa only [antimirov, RustAntimirovSearch.sourceForm, RustAntimirovSearch.initialForm_denote]
        using Reg.fromExpr_correct (orient mode source)

theorem fits_absolute (p : Profile) (samples : MatchSource.Samples) {cap d : Nat} (positive : 0 < cap) :
    Fits p (MatchSource.limits cap d samples) ↔ p.Fits samples cap d := by
  simp only [Fits, Profile.Fits, MatchSource.limits, max_eq_right (by omega : 1 ≤ cap),
    MatchRelE1.poll_timely_iff_absolute]

end RegexRel.MatchRelD4Exact
