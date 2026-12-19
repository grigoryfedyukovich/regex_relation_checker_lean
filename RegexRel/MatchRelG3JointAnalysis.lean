module

public import RegexRel.MatchRelG3JointProfile

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked Typed request startup)
open RustParserRecursive (Parsed)
open RustNfaArena (Nfa)
open RustParserAnchors (eraseAnchors)
open MatchRelB4 (CompiledGraph TextAdmitted)
open MatchRelG1 (RouteCertificate builtinBackend builtin_selected nine_worker_orientation_pairs)
open MatchOrient (Observation Run worker)

abbrev Observations := RustPublicMembership.Implementation → MatchOrient.Mode → Observation

/-- A whole family of actual typed G1 observations. Each route retains
its own counterfactual clock trace, terminal reading and worker result. -/
def CertifiedFamily (j : Job) (c : Checked) (base : Run) (samples : SampleFamily)
    (z : Parsed) (g : Nfa) (profiles : ProfileFamily) (observations : Observations) : Prop :=
  ∀ impl mode, ∃ tests terminal raw,
    RouteCertificate j c {base with backend := builtinBackend impl, orientation := mode}
      (samples impl mode) z g (profiles impl mode) tests terminal raw (observations impl mode)

/-- Start at the same admitted typed text job for all nine routes. The
canonical graph determines the ideal family without consulting a result. -/
theorem joint_configured_analysis {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (started : startup ext j = .ok (c,bytes)) (admitted : TextAdmitted j c)
    (base : Run) (samples : SampleFamily) :
    ∃ z, ParserSites.parse (request j c).policy j.pattern = .ok z ∧
      ∃! g, CompiledGraph j c z g ∧
        ∃ profiles observations,
          IdealProfiles j.rs g (eraseAnchors z.expr) j.subject profiles ∧
          CertifiedFamily j c base samples z g profiles observations := by
  obtain ⟨z,parsed,g,⟨compiled,results⟩,unique⟩ :=
    nine_worker_orientation_pairs platform typed started admitted base samples
  obtain ⟨profiles,computed,_⟩ := ideal_profiles_exist compiled.1.2.1 (eraseAnchors z.expr) j.subject
  have each : ∀ impl mode, ∃ x tests terminal raw,
      RouteCertificate j c {base with backend := builtinBackend impl, orientation := mode}
        (samples impl mode) z g (profiles impl mode) tests terminal raw x := by
    intro impl mode
    obtain ⟨p,tests,terminal,raw,x,cert⟩ := results impl mode
    have ideal := cert.profile
    change MatchRelG1.idealProfile (worker (builtinBackend impl)) j.rs g
      (eraseAnchors z.expr) mode j.subject = some p at ideal
    rw [builtin_selected] at ideal
    have eq : p = profiles impl mode := Option.some.inj (ideal.symm.trans (computed impl mode))
    subst p
    exact ⟨x,tests,terminal,raw,cert⟩
  let observations : Observations := fun impl mode => Classical.choose (each impl mode)
  have family : CertifiedFamily j c base samples z g profiles observations :=
    fun impl mode => Classical.choose_spec (each impl mode)
  refine ⟨z,parsed,g,⟨compiled,profiles,observations,computed,family⟩,?_⟩
  -- The graph is unique already at compilation, independently of the analysis.
  have size := MatchArena.startup_size platform typed started
  obtain ⟨fromCompilation,valid,only⟩ :=
    MatchRelB4.compiled_graph_coherent size parsed (admitted.2 z parsed)
  exact fun other h => (only other h.1).trans (only g compiled).symm

/-- One pair of validated budgets decides every one of the actual G1
observations exactly when it meets both independent maxima. -/
theorem joint_analysis_exact {j c base samples z g profiles observations}
    (family : CertifiedFamily j c base samples z g profiles observations) :
    (∀ impl mode, (observations impl mode).data.verdict = .yes ∨
      (observations impl mode).data.verdict = .no) ↔
      commonCap profiles ≤ (request j c).cap ∧ commonDeadline profiles samples ≤ (request j c).deadline := by
  have each : ∀ impl mode,
      ((observations impl mode).data.verdict = .yes ∨ (observations impl mode).data.verdict = .no) ↔
      (profiles impl mode).Fits (samples impl mode) (request j c).cap (request j c).deadline := by
    intro impl mode
    obtain ⟨_,_,_,cert⟩ := family impl mode
    exact cert.exactVerdicts.definite
  exact ⟨fun h => (joint_fit_iff profiles samples c.property.2.2.2).mp
      (fun impl mode => (each impl mode).mp (h impl mode)),
    fun h impl mode => (each impl mode).mpr
      ((joint_fit_iff profiles samples c.property.2.2.2).mpr h impl mode)⟩

theorem joint_unknown_iff {j c base samples z g profiles observations}
    (family : CertifiedFamily j c base samples z g profiles observations) :
    (∃ impl mode, (observations impl mode).data.verdict = .unknown) ↔
      (request j c).cap < commonCap profiles ∨ (request j c).deadline < commonDeadline profiles samples := by
  classical
  have each : ∀ impl mode,
      (observations impl mode).data.verdict = .unknown ↔
      ¬ (profiles impl mode).Fits (samples impl mode) (request j c).cap (request j c).deadline := by
    intro impl mode
    obtain ⟨_,_,_,cert⟩ := family impl mode
    exact cert.exactVerdicts.unknown
  constructor
  · rintro ⟨impl,mode,unknown⟩
    by_contra notBelow
    have bounds : commonCap profiles ≤ (request j c).cap ∧
        commonDeadline profiles samples ≤ (request j c).deadline := by omega
    exact (each impl mode).mp unknown
      ((joint_fit_iff profiles samples c.property.2.2.2).mpr bounds impl mode)
  · intro below
    by_contra none
    have fits : ∀ impl mode, (profiles impl mode).Fits
        (samples impl mode) (request j c).cap (request j c).deadline := by
      intro impl mode
      by_contra fails
      exact none ⟨impl,mode,(each impl mode).mpr fails⟩
    have bounds := (joint_fit_iff profiles samples c.property.2.2.2).mp fits
    exact below.elim (Nat.not_lt_of_ge bounds.1) (Nat.not_lt_of_ge bounds.2)

end RegexRel.MatchRelG3
