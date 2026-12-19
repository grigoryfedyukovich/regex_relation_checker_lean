module
public import RegexRel.MatchRelG3Concrete
@[expose] public section
namespace RegexRel.MatchRelG3Admitted

open MatchRelG3Domain (Receipt Certified Admissible)
open MatchRelG3Concrete (process)
open MatchRelG3CliEndpoint (Input Format platform target)
open MatchRelG3ConfigFile (Services)
open MatchConfig (Job request)
open MatchOrient (Run)
open MatchSource (Samples)
open RustPublicParsedMatch (sourceWord)
open RegexConfig (Selection)

/-- The predicate uses the oriented ideal profile, absolute samples and
effective request, without inspecting any bounded answer or publication. -/
def Fit (j : Job) (r : Receipt) (samples : Samples) : Prop :=
  r.analysis.profile.need ≤ (request j r.config).cap ∧
    ∀ i < r.analysis.profile.attempts, samples.stamps i - samples.start <
      (request j r.config).deadline * 1000000

def Member (j : Job) (r : Receipt) : Prop :=
  sourceWord j.subject ∈
    RegexSourceLanguage.PatternLanguage (request j r.config).policy j.pattern.toList

theorem fit_iff (j : Job) (r : Receipt) (samples : Samples) :
    Fit j r samples ↔ r.analysis.profile.Fits samples (request j r.config).cap
      (request j r.config).deadline := by
  unfold Fit MatchRelE3.Profile.Fits MatchSource.asNanos
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have := samples.afterStart i
  omega

/-- These are public document statuses, including an inconclusive analysis
when the separate validator would accept the original input. -/
structure Answer (j : Job) (r : Receipt) (u : Run) (samples : Samples) : Prop where
  checked : MatchRelG3NfaArrays.validateBit j.rs.stateSlots r.analysis.graph j.subject =
    some r.validator.exit.bit
  independent : r.validator.exit.bit = true ↔ Member j r
  definite : (MatchCLI.status (.normal (r.analysis.document j r.config u)) = .yes ∨
    MatchCLI.status (.normal (r.analysis.document j r.config u)) = .no) ↔ Fit j r samples
  yes : MatchCLI.status (.normal (r.analysis.document j r.config u)) = .yes ↔
    Fit j r samples ∧ Member j r
  no : MatchCLI.status (.normal (r.analysis.document j r.config u)) = .no ↔
    Fit j r samples ∧ ¬ Member j r
  unknown : MatchCLI.status (.normal (r.analysis.document j r.config u)) = .unknown ↔
    ¬ Fit j r samples
  resource : MatchCLI.status (.normal (r.analysis.document j r.config u)) = .unknown ↔
    r.analysis.raw.code = .limit ∨ r.analysis.raw.code = .timeout
  original : r.analysis.observation.data.witness =
    if MatchCLI.status (.normal (r.analysis.document j r.config u)) = .yes then
      some ⟨j.subject, "in_language", j.subject.length⟩ else none
  diagnostic : r.analysis.observation.data.input =
    if MatchCLI.status (.normal (r.analysis.document j r.config u)) = .no then some j.subject else none

theorem answer {ext : RegexConfig.Error → String} {j : Job} {sel : Selection}
    {u : Run} {samples : Samples} {r : Receipt} (ok : Certified ext j sel u samples r) :
    Answer j r u samples := by
  have p := ok.2.1.publication.verdict
  have v := ok.2.1.route.exactVerdicts
  refine ⟨?_,ok.2.2.member,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [MatchRelG3NfaArrays.validate_bit_eq]
    exact (MatchRelG3Linked.certified_linked ok).2
  · rw [p, fit_iff]; exact v.definite
  · rw [p, fit_iff]; exact v.yes
  · rw [p, fit_iff]; exact v.no
  · rw [p, fit_iff]; exact v.unknown
  · rw [p]; exact v.refusal
  · rw [p]; exact v.witness
  · rw [p]; exact v.input

/-- No caller-supplied graph or successful worker result. The receipt
determines both the status and the actual paired byte streams and CI exit.
A total-time overflow suppresses publication without changing the status. -/
theorem match_release_complete (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) :
    let j := input.job services states edges
    let ext := input.errorText services format
    let sel := input.options.selection
    Admissible ext j ↔ ∃! r, Certified ext j sel u samples r ∧ Answer j r u samples ∧
      ∀ layout old argv, process input services format states edges u samples layout old argv =
        MatchRelG3Process.published j sel u r input.options.json := by
  dsimp only
  have pc := platform states edges
  have tc := input.job_typed services states edges
  have domain := MatchRelG3Domain.certified_domain (j := input.job services states edges)
    pc tc (input.errorText services format) input.options.selection u samples
  constructor
  · intro admitted
    obtain ⟨r,ok,one⟩ := domain.mp admitted
    refine ⟨r,⟨ok,answer ok,?_⟩,fun x hx => one x hx.1⟩
    intro layout old argv
    rw [MatchRelG3Concrete.process_exact,MatchRelG3Executable.process_exact,
      MatchRelG3NativeModel.process_eq pc tc (target states edges) input.subjectFits]
    exact MatchRelG3Integrated.valid_output pc tc (target states edges) input.subjectFits ok _ _ _ _
  · rintro ⟨r,⟨ok,_⟩,_⟩
    exact ⟨r.config,r.header,ok.1,MatchRelG3Domain.receipt_implies_admission pc tc ok.1 ok.2.1⟩

end RegexRel.MatchRelG3Admitted
