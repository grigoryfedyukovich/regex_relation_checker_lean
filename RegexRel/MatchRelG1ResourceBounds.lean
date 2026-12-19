module

public import RegexRel.MatchRelG1Complete
public import RegexRel.MatchRelG1Resources

@[expose] public section
namespace RegexRel.MatchRelG1

open RustNfaArena (Nfa NfaWF)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (request)
open MatchOrient (worker send orient)
open MatchSource (clock)
open MatchRelE3 (Profile)

theorem ideal_profile_bounds {rs g expr impl mode s p} (wf : NfaWF rs g)
    (computed : idealProfile impl rs g expr mode s = some p) :
    0 < p.need ∧ p.need ≤ s.length + 1 ∧ p.attempts ≤ s.length := by
  cases impl with
  | nfa =>
    obtain ⟨start,keys,_,route,ideal⟩ := MatchRelE1.oriented_profile_exists mode s wf
    have exact : MatchRelE3.nfaProfile keys s.length = p := by
      simpa [idealProfile,ideal] using computed
    subst p
    have count := RustNfaMatch.route_count route
    rw [MatchOrient.send_length] at count
    exact ⟨MatchRelE3.nfa_need_positive route,
      (List.toFinset_card_le keys).trans (le_of_eq count),Nat.le_refl _⟩
  | derivative =>
    have exact := Option.some.inj computed
    subst p
    let m := RustResidualMatch.brzozowski
    let k := RustResidualAlgebra.Reg.fromExpr (orient mode expr)
    let word := sourceWord (send mode s)
    change 0 < (MatchRelE3.residualProfile m k word).need ∧
      (MatchRelE3.residualProfile m k word).need ≤ s.length + 1 ∧
      (MatchRelE2.attempted m k word).length ≤ s.length
    exact ⟨MatchRelE3.residual_need_positive m k word,
      by simpa only [word,MatchOrient.send_length] using
        MatchRelG1Resources.residual_profile_scalar_bound m k word,
      by simpa only [word,MatchOrient.send_length] using (MatchRelE2.attempted_bound m k word).1⟩
  | antimirov =>
    have exact := Option.some.inj computed
    subst p
    let m := RustResidualMatch.antimirov
    let k := RustAntimirovSearch.sourceForm (orient mode expr)
    let word := sourceWord (send mode s)
    change 0 < (MatchRelE3.residualProfile m k word).need ∧
      (MatchRelE3.residualProfile m k word).need ≤ s.length + 1 ∧
      (MatchRelE2.attempted m k word).length ≤ s.length
    exact ⟨MatchRelE3.residual_need_positive m k word,
      by simpa only [word,MatchOrient.send_length] using
        MatchRelG1Resources.residual_profile_scalar_bound m k word,
      by simpa only [word,MatchOrient.send_length] using (MatchRelE2.attempted_bound m k word).1⟩

/-- The conservative condition is sufficient for the exact independently
computed profile from any configured route certificate. -/
theorem RouteCertificate.conservative_fit {j c u samples z g p tests terminal raw x}
    (cert : RouteCertificate j c u samples z g p tests terminal raw x)
    (wf : NfaWF j.rs g) (enough : j.subject.length + 1 ≤ (request j c).cap)
    (early : ∀ i < j.subject.length, clock samples i < (request j c).deadline) :
    p.Fits samples (request j c).cap (request j c).deadline := by
  obtain ⟨_,space,timing⟩ := ideal_profile_bounds wf cert.profile
  exact ⟨space.trans enough, fun i hi =>
    (MatchRelE1.poll_timely_iff_absolute ..).mp (early i (hi.trans_le timing))⟩

theorem RouteCertificate.flat_fit {j c u z g p tests terminal raw x} (anchor : Nat)
    (cert : RouteCertificate j c u (MatchRelG1Resources.flatSamples anchor) z g p tests terminal raw x)
    (wf : NfaWF j.rs g) (enough : j.subject.length + 1 ≤ (request j c).cap) :
    p.Fits (MatchRelG1Resources.flatSamples anchor) (request j c).cap (request j c).deadline := by
  apply cert.conservative_fit wf enough
  intro i hi
  simpa [clock, MatchSource.millis, MatchSource.nanos, MatchSource.elapsed,
    MatchRelG1Resources.flatSamples,request] using (c.property.2.2.2 : 0 < (request j c).deadline)

theorem RouteCertificate.minimum_budgets {j c u samples z g p tests terminal raw x}
    (cert : RouteCertificate j c u samples z g p tests terminal raw x) :
    (x.data.verdict = .yes ∨ x.data.verdict = .no) ↔
      p.need ≤ (request j c).cap ∧ MatchRelE3.leastDeadline samples p.attempts ≤ (request j c).deadline :=
  cert.exactVerdicts.definite.trans (p.fits_iff_bounds samples c.property.2.2.2)

end RegexRel.MatchRelG1
