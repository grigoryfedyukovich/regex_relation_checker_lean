module
public import RegexRel.MatchRelG3TimeEnvelope

@[expose] public section
namespace RegexRel.MatchRelG3Guarantee

open MatchRelG3CliEndpoint (Input Format platform)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Certified Admissible Receipt)
open MatchRelG3Endpoint (process)
open MatchRelG3TimeEnvelope (Within)
open MatchRelG3Admitted (Fit Member Answer)
open MatchRelC2InputPatternSlots (inputStateBound)
open MatchOrient (Run)
open MatchSource (Samples clock)
open MatchConfig (Checked Job request startup)
open MatchCLI (status)
open RegexConfig (Selection)

/-- A conservative admission rule entirely in terms of the configuration,
the independently defined source grammar, and the size of the pattern. -/
structure SourceBudget (ext : RegexConfig.Error → String) (j : Job) (c : Checked)
    (header : ByteArray) : Prop where
  opened : startup ext j = .ok (c,header)
  text : RegexSourceLanguage.TextAdmission (request j c).policy j.pattern.toList
  states : inputStateBound j.pattern.toList.length c.val.maxRepeat ≤ j.rs.stateSlots
  word : inputStateBound j.pattern.toList.length c.val.maxRepeat ≤ j.rs.wordMax
  edges : 2 * inputStateBound j.pattern.toList.length c.val.maxRepeat ≤ j.rs.edgeSlots

theorem SourceBudget.sufficient {ext j c header} (budget : SourceBudget ext j c header) :
    Admissible ext j :=
  ⟨c,header,budget.opened,budget.text,fun _ parsed =>
    MatchRelC2InputPatternSlots.parsed_input_room parsed budget.states budget.word budget.edges⟩

/-- Exact text admission suffices, even when the conservative syntax
bound would exceed the available room. Either format publishes for all
modeled hash layouts if each elapsed measurement has duration width. -/
theorem admitted_output (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples)
    (within : Within input.subject u samples)
    (admission : Admissible (input.errorText services format) (input.job services states edges)) :
    let j := input.job services states edges
    let sel := input.options.selection
    ∃! r, Certified (input.errorText services format) j sel u samples r ∧
      Answer j r u samples ∧ r.analysis.terminal ≤ input.subject.length ∧
      ∀ layout old argv, process input services format states edges u samples layout old argv =
        some (MatchRelG3Process.output j r.config r.header sel input.options.json
          (.normal (r.analysis.document j r.config u))) := by
  obtain ⟨r,⟨ok,answer,published⟩,_⟩ :=
    (MatchRelG3Admitted.match_release_complete input services format states edges u samples).mp admission
  obtain ⟨index,time⟩ := MatchRelG3TimeEnvelope.certified_times ok within
  obtain ⟨chosen,_,unique⟩ :=
    (MatchRelG3Domain.certified_domain (j := input.job services states edges)
      (platform states edges) (input.job_typed services states edges)
      (input.errorText services format) input.options.selection u samples).mp admission
  have total := MatchRelG3Reply.total_decomposition (platform states edges)
    (input.job_typed services states edges) ok
  unfold MatchCLI.FitsTime at time
  rw [total] at time
  refine ⟨r,⟨ok,answer,index,?_⟩,fun x hx => (unique x hx.1).trans (unique r ok).symm⟩
  intro l old argv
  exact (MatchRelG3Endpoint.process_eq input services format states edges u samples l old argv).1.trans
    ((published l old argv).trans (ite_eq_left time))

/-- The uniform state and poll bounds imply a definitive result with the
correct polarity for every built-in route, even when the subject is empty.
The only time bound beyond the polls is a width bound on the last read. -/
theorem source_decides (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (c : Checked) (header : ByteArray)
    (budget : SourceBudget (input.errorText services format) (input.job services states edges) c header)
    (enough : input.subject.length + 1 ≤ (request (input.job services states edges) c).cap)
    (early : ∀ i < input.subject.length, clock samples i <
      (request (input.job services states edges) c).deadline)
    (within : Within input.subject u samples) :
    let j := input.job services states edges
    let sel := input.options.selection
    ∃ r, Certified (input.errorText services format) j sel u samples r ∧
      r.config = c ∧ r.header = header ∧ Fit j r samples ∧
      (status (.normal (r.analysis.document j c u)) = .yes ↔ Member j r) ∧
      (status (.normal (r.analysis.document j c u)) = .no ↔ ¬ Member j r) ∧
      ∀ layout old argv, process input services format states edges u samples layout old argv =
        some (MatchRelG3Process.output j c header sel input.options.json
          (.normal (r.analysis.document j c u))) := by
  obtain ⟨r,⟨ok,answer,_,publish⟩,_⟩ :=
    admitted_output input services format states edges u samples within budget.sufficient
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (budget.opened.symm.trans ok.1))
  have fit := (MatchRelG3Admitted.fit_iff _ r samples).mpr
    (ok.2.1.route.conservative_fit ok.2.1.compiled.1.2.1 enough early)
  exact ⟨r,ok,rfl,rfl,fit,answer.yes.trans (and_iff_right fit),
    answer.no.trans (and_iff_right fit),publish⟩

end RegexRel.MatchRelG3Guarantee
