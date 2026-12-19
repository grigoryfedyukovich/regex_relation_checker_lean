module

public import RegexRel.MatchRelG1ResourceBounds

@[expose] public section
namespace RegexRel.MatchRelG1

open MatchConfig (Job Checked Typed request startup)
open MatchRelE3 (Profile leastDeadline)
open MatchSource (Samples)
open RegexConfig (Config)

def budgetOverride (j : Job) (cap d : Nat) : Job :=
  {j with flags := {j.flags with maxProductStates := some cap, timeoutMs := some d}}

/-- Updating just the worker budgets preserves the loaded profile and
typed configuration. If `showConfig` is selected, the two new fields
also have to fit the display's narrower integer domain. -/
theorem legal_budget_override {ext : RegexConfig.Error → String} {j : Job} {c : Checked} {bytes}
    (typed : Typed j.rs.wordMax j.flags) (started : startup ext j = .ok (c,bytes))
    {cap d : Nat} (capPos : 0 < cap) (capFits : cap ≤ j.rs.wordMax)
    (dPos : 0 < d) (dFits : d < 2^64)
    (displayFits : j.showConfig = true → cap < 2^63 ∧ d < 2^63) :
    let new := budgetOverride j cap d
    Typed new.rs.wordMax new.flags ∧
    ∃ c' bytes', startup ext new = .ok (c',bytes') ∧
      request new c' = {request j c with cap := cap, deadline := d} := by
  let new := budgetOverride j cap d
  let values : Config := {c.val with maxProductStates := cap, timeoutMs := d}
  have valid : RegexConfig.ValidConfig values :=
    ⟨c.property.1,capPos,c.property.2.2.1,dPos⟩
  let c' : Checked := ⟨values,valid⟩
  obtain ⟨resolved,printed⟩ := (MatchConfig.startup_ok ..).mp started
  obtain ⟨loaded,good,_,config⟩ :=
    (MatchConfig.effective_ok ..).mp ((MatchConfig.check_ok ..).mp resolved)
  have modified : values = RegexConfig.applyOverrides loaded new.flags := by
    unfold values new budgetOverride
    rw [config]
    rfl
  have newResolved : MatchConfig.resolveJob new = .ok c' :=
    (MatchConfig.check_ok ..).mpr ((MatchConfig.effective_ok ..).mpr
      ⟨loaded,good,modified ▸ valid,modified⟩)
  have newTyped : Typed new.rs.wordMax new.flags := by
    exact ⟨by intro x eq; cases eq; exact capFits,typed.2.1,
      by intro x eq; cases eq; exact dFits,typed.2.2.2⟩
  have answer : ∃ bytes', MatchConfig.display new.showConfig c'.val = .ok bytes' := by
    by_cases on : j.showConfig = true
    · have original : MatchConfig.display true c.val = .ok bytes := by
        rwa [on] at printed
      have repeatFits := ((MatchConfig.display_roundtrip c.val c.property bytes).mp original).1.2.2
      have suitable : MatchConfig.Printable values := ⟨(displayFits on).1,(displayFits on).2,repeatFits⟩
      refine ⟨MatchCLI.utf (MatchConfig.header values),?_⟩
      change MatchConfig.display j.showConfig values = _
      simp [MatchConfig.display,on,suitable]
    · refine ⟨ByteArray.empty,?_⟩
      change MatchConfig.display j.showConfig values = _
      simp [MatchConfig.display,on]
  obtain ⟨bytes',printed'⟩ := answer
  exact ⟨newTyped,c',bytes',(MatchConfig.startup_ok ..).mpr ⟨newResolved,printed'⟩,rfl⟩

/-- For a concrete configured route, if its least cap and deadline fit
the numeric interfaces, the exact minimum is a legal setup for the same
pattern, subject, source policy and graph plan. -/
theorem RouteCertificate.minimum_override {ext : RegexConfig.Error → String} {j c u samples z g p
    tests terminal raw x bytes}
    (cert : RouteCertificate j c u samples z g p tests terminal raw x)
    (wf : RustNfaArena.NfaWF j.rs g) (typed : Typed j.rs.wordMax j.flags)
    (started : startup ext j = .ok (c,bytes))
    (admitted : MatchRelB4.TextAdmitted j c)
    (capFits : p.need ≤ j.rs.wordMax) (dFits : leastDeadline samples p.attempts < 2^64)
    (displayFits : j.showConfig = true →
      p.need < 2^63 ∧ leastDeadline samples p.attempts < 2^63) :
    let new := budgetOverride j p.need (leastDeadline samples p.attempts)
    Typed new.rs.wordMax new.flags ∧
    ∃ c' bytes', startup ext new = .ok (c',bytes') ∧ MatchRelB4.TextAdmitted new c' ∧
      request new c' = {request j c with cap := p.need, deadline := leastDeadline samples p.attempts} ∧
      p.Fits samples (request new c').cap (request new c').deadline := by
  have positive := (ideal_profile_bounds wf cert.profile).1
  obtain ⟨capPos,dPos,fit⟩ := p.sufficient samples positive
  obtain ⟨typed',c',bytes',started',request'⟩ :=
    legal_budget_override typed started capPos capFits dPos dFits displayFits
  refine ⟨typed',c',bytes',started',?_,request',?_⟩
  · unfold MatchRelB4.TextAdmitted
    rw [request']
    exact admitted
  · rw [request']
    exact fit

/-- Running the adjusted configured job uses the same parsed tree,
compiled graph, and ideal profile and yields a definitive result. -/
theorem RouteCertificate.minimum_override_decides {ext : RegexConfig.Error → String}
    {j c u samples z g p tests terminal raw x bytes}
    (cert : RouteCertificate j c u samples z g p tests terminal raw x)
    (ready : MatchArena.Ready j.rs z.expr g)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (platform : 100000 ≤ j.rs.wordMax) (typed : Typed j.rs.wordMax j.flags)
    (started : startup ext j = .ok (c,bytes)) (admitted : MatchRelB4.TextAdmitted j c)
    (capFits : p.need ≤ j.rs.wordMax) (dFits : leastDeadline samples p.attempts < 2^64)
    (displayFits : j.showConfig = true →
      p.need < 2^63 ∧ leastDeadline samples p.attempts < 2^63) :
    let new := budgetOverride j p.need (leastDeadline samples p.attempts)
    ∃ c' bytes' tests' terminal' raw' x',
      startup ext new = .ok (c',bytes') ∧
      RouteCertificate new c' u samples z g p tests' terminal' raw' x' ∧
      (x'.data.verdict = .yes ∨ x'.data.verdict = .no) := by
  let new := budgetOverride j p.need (leastDeadline samples p.attempts)
  obtain ⟨typed',c',bytes',start',admitted',request',fits⟩ :=
    cert.minimum_override ready.2.1 typed started admitted capFits dFits displayFits
  obtain ⟨z',parsed',g',⟨compiled,p',tests',terminal',raw',x',found⟩,_⟩ :=
    match_relative_complete (j := new) platform typed' start' admitted' u samples
  have treeEq : z' = z := by
    rw [request'] at parsed'
    exact Except.ok.inj (parsed'.symm.trans parsed)
  subst z'
  have graphEq : g' = g := Option.some.inj (compiled.1.1.symm.trans ready.1)
  subst g'
  have profileEq : p' = p := Option.some.inj (found.profile.symm.trans cert.profile)
  subst p'
  exact ⟨c',bytes',tests',terminal',raw',x',start',found,found.exactVerdicts.definite.mpr fits⟩

end RegexRel.MatchRelG1
