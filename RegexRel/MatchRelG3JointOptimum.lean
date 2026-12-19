module

public import RegexRel.MatchRelG3JointBudgets
public import RegexRel.MatchRelG1BudgetOverride

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked Typed request startup)
open RustParserRecursive (Parsed)
open RustNfaArena (Nfa)
open RustParserAnchors (eraseAnchors)
open MatchOrient (Run)
open MatchRelB4 (CompiledGraph TextAdmitted)
open MatchRelG1 (budgetOverride legal_budget_override)

theorem joint_override {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} {z : Parsed} {g : Nfa} {profiles : ProfileFamily}
    (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (started : startup ext j = .ok (c,bytes)) (admitted : TextAdmitted j c)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (ready : MatchArena.Ready j.rs z.expr g)
    (computed : IdealProfiles j.rs g (eraseAnchors z.expr) j.subject profiles)
    (base : Run) (samples : SampleFamily) {cap d : Nat} (capPos : 0 < cap) (dPos : 0 < d)
    (width : BudgetWidth j.rs.wordMax j.showConfig cap d) :
    let new := budgetOverride j cap d
    Typed new.rs.wordMax new.flags ∧
      ∃ c' bytes' observations,
        startup ext new = .ok (c',bytes') ∧
        request new c' = {request j c with cap := cap, deadline := d} ∧
        CertifiedFamily new c' base samples z g profiles observations := by
  let new := budgetOverride j cap d
  obtain ⟨typed',c',bytes',started',request'⟩ :=
    legal_budget_override typed started capPos width.1 dPos width.2.1 width.2.2
  have admitted' : TextAdmitted new c' := by
    unfold TextAdmitted
    rw [request']
    exact admitted
  obtain ⟨z',parsed',g',⟨compiled,profiles',observations,computed',family⟩,_⟩ :=
    joint_configured_analysis (j := new) platform typed' started' admitted' base samples
  rw [request'] at parsed'
  have treeEq : z' = z := Except.ok.inj (parsed'.symm.trans parsed)
  subst z'
  have graphEq : g' = g := Option.some.inj (compiled.1.1.symm.trans ready.1)
  subst g'
  have profilesEq : profiles' = profiles :=
    funext fun impl => funext fun mode =>
      Option.some.inj ((computed' impl mode).symm.trans (computed impl mode))
  subst profiles'
  exact ⟨typed',c',bytes',observations,started',request',family⟩

/-- Starting with admitted text and successful typed startup, derive the
least joint budgets and run all nine choices at those bounds when they
fit the configuration interfaces. -/
theorem minimum_joint_override_decides {ext : RegexConfig.Error → String}
    {j : Job} {c : Checked} {bytes : ByteArray}
    (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (started : startup ext j = .ok (c,bytes)) (admitted : TextAdmitted j c)
    (base : Run) (samples : SampleFamily) :
    ∃ z g profiles,
      ParserSites.parse (request j c).policy j.pattern = .ok z ∧
      CompiledGraph j c z g ∧
      IdealProfiles j.rs g (eraseAnchors z.expr) j.subject profiles ∧
      (BudgetWidth j.rs.wordMax j.showConfig (commonCap profiles) (commonDeadline profiles samples) →
        let new := budgetOverride j (commonCap profiles) (commonDeadline profiles samples)
        Typed new.rs.wordMax new.flags ∧
          ∃ c' bytes' observations, startup ext new = .ok (c',bytes') ∧
            request new c' =
              {request j c with
                cap := commonCap profiles
                deadline := commonDeadline profiles samples} ∧
            CertifiedFamily new c' base samples z g profiles observations ∧
            ∀ impl mode, (observations impl mode).data.verdict = .yes ∨
              (observations impl mode).data.verdict = .no) := by
  obtain ⟨z,parsed,_,_,_,g,compiled,_⟩ :=
    MatchRelB4.compiled_request_coherent platform typed started admitted
  obtain ⟨profiles,computed,_⟩ := ideal_profiles_exist compiled.1.2.1 (eraseAnchors z.expr) j.subject
  refine ⟨z,g,profiles,parsed,compiled,computed,?_⟩
  intro width
  obtain ⟨typed',c',bytes',observations,started',request',family⟩ :=
    joint_override platform typed started admitted parsed compiled.1 computed base samples
      (commonCap_bounds compiled.1.2.1 computed).1 (commonDeadline_positive profiles samples) width
  refine ⟨typed',c',bytes',observations,started',request',family,(joint_analysis_exact family).mpr ?_⟩
  rw [request']
  exact ⟨le_rfl,le_rfl⟩

end RegexRel.MatchRelG3
