module

public import RegexRel.MatchRelE1OrientedProfile
public import RegexRel.MatchRelE3Width

@[expose] public section
namespace RegexRel.MatchRelG1Resources

open RustNfaArena RustResidualMatch
open MatchOrient (Mode send orient)
open MatchSource (Samples clock limits)
open RustPublicParsedMatch (sourceWord)
open MatchRelE3 (Profile nfaProfile residualProfile)

def flatSamples (anchor : Nat) : Samples :=
  ⟨anchor,fun _ => anchor,by intro i j h; exact le_rfl,fun _ => le_rfl⟩

theorem flat_fits (p : Profile) (anchor cap : Nat) (enough : p.need ≤ cap) :
    p.Fits (flatSamples anchor) cap 1 := by
  refine ⟨enough, fun i _ => ?_⟩
  change anchor < anchor + 1000000
  omega

theorem residual_profile_scalar_bound [DecidableEq K] (m : Model K) (k : K) (w : List Scalar) :
    (residualProfile m k w).need ≤ w.length + 1 := by
  have lengths := MatchRelE2.attempted_bound m k w
  have counts := List.toFinset_card_le (MatchRelE2.idealKeys m k w)
  change (MatchRelE2.idealKeys m k w).toFinset.card ≤ w.length + 1
  omega

/-- One positive, representable configuration and a single monotone clock
supply suffice for all three workers in every orientation. Capacities and
deadline are constructed without inspecting an observed outcome. -/
theorem all_workers_resource_witness {rs g} (wf : NfaWF rs g)
    (expr : RustAstAdapter.Expr) (subject : String) (anchor : Nat)
    (wordFits : subject.length + 1 ≤ rs.wordMax) (defaultsFit : 1000 ≤ rs.wordMax) :
    ∃ cfg : RegexConfig.Config, RegexConfig.validate cfg = .ok cfg ∧
      MatchConfig.Sized rs.wordMax cfg ∧
      cfg.maxProductStates = subject.length + 1 ∧ cfg.timeoutMs = 1 ∧
      ∀ mode : Mode,
        (∃ report b, MatchArena.nfaScan rs g mode
          ⟨cfg.maxProductStates,cfg.timeoutMs,clock (flatSamples anchor)⟩ subject = some report ∧
            report.stop = .decided b) ∧
        (∃ b, (run brzozowski (limits cfg.maxProductStates cfg.timeoutMs (flatSamples anchor))
          (RustResidualAlgebra.Reg.fromExpr (orient mode expr)) (sourceWord (send mode subject))).stop = .decided b) ∧
        (∃ b, (run antimirov (limits cfg.maxProductStates cfg.timeoutMs (flatSamples anchor))
          (RustAntimirovSearch.sourceForm (orient mode expr)) (sourceWord (send mode subject))).stop = .decided b) := by
  let cfg := {RegexConfig.defaults with maxProductStates := subject.length + 1, timeoutMs := 1}
  refine ⟨cfg,?_,?_,rfl,rfl,?_⟩
  · exact (RegexConfig.validate_exact ..).mpr ⟨by simp [cfg,RegexConfig.ValidConfig,RegexConfig.defaults],rfl⟩
  · simp [cfg,MatchConfig.Sized,RegexConfig.defaults,wordFits,defaultsFit]
  intro mode
  let word := sourceWord (send mode subject)
  have length : word.length = subject.length := MatchOrient.send_length mode subject
  have positive : 0 < cfg.maxProductStates := by simp [cfg]
  have graphWf : NfaWF rs (MatchArena.routedGraph g mode) := by
    cases mode with
    | auto | forward => exact wf
    | reversed => exact MatchArena.mirror_wf wf
  obtain ⟨start,keys,initial,route,_⟩ := MatchRelE1.oriented_profile_exists mode subject wf
  refine ⟨?_,?_,?_⟩
  · apply (MatchRelE3.nfa_fit_iff (s := send mode subject) (flatSamples anchor)
      graphWf graphWf.stateSlots positive initial route).mpr
    apply flat_fits
    have count := RustNfaMatch.route_count route
    rw [length] at count
    exact (List.toFinset_card_le keys).trans (le_of_eq count)
  · apply (MatchRelE3.residual_fit_iff _ _ _ (flatSamples anchor) positive).mpr
    apply flat_fits
    simpa only [length,cfg] using residual_profile_scalar_bound brzozowski
      (RustResidualAlgebra.Reg.fromExpr (orient mode expr)) word
  · apply (MatchRelE3.residual_fit_iff _ _ _ (flatSamples anchor) positive).mpr
    apply flat_fits
    simpa only [length,cfg] using residual_profile_scalar_bound antimirov
      (RustAntimirovSearch.sourceForm (orient mode expr)) word

end RegexRel.MatchRelG1Resources
