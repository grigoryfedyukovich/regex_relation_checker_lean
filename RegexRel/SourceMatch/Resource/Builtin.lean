module

public import RegexRel.SourceMatch.PublishRoutes
public import RegexRel.SourceMatch.Resource.BuiltinShared
public import RegexRel.SourceMatch.Resource.BuiltinStorage
public import RegexRel.SourceMatch.Resource.BuiltinPayload
public import RegexRel.MatchRelG1ResourceBounds

/-! Input-derived cap and deadline requirements for all unary Match routes.
The NFA request allows one new subset per scalar. The derivative routes
test only successful-prefix residuals through the first dead successor. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelE3 (Profile)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode worker)
open RegexConfig (Selection)
open Public (Time)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

def decisionProfile (sel : Selection) (tree : Parsed) (subject : String) : Profile :=
  match worker sel.backend with
  | .nfa => ⟨subject.length + 1,subject.length⟩
  | .derivative =>
    MatchRelD4Exact.routeProfile .derivative (by decide) (mode sel.orientation) (eraseAnchors tree.expr) subject
  | .antimirov =>
    MatchRelD4Exact.routeProfile .antimirov (by decide) (mode sel.orientation) (eraseAnchors tree.expr) subject

def Reserve (cfg : NativeConfig) (t : Time) (sel : Selection) (pattern subject : String) : Prop :=
  ∀ tree, ParserSites.parse cfg.policy pattern = .ok tree →
    let profile := decisionProfile sel tree subject
    profile.need ≤ cfg.cap.toNat ∧ MatchRelE3.leastDeadline t.worker profile.attempts ≤ cfg.deadline.toNat

/-- Query the sufficient cap and deadline after the policy parser.
Syntax and configured-decline cases have no analysis reservation. -/
def thresholds (cfg : NativeConfig) (t : Time) (sel : Selection)
    (pattern subject : String) : Option (Nat × Nat) :=
  ((ParserSites.parse cfg.policy pattern).toOption).map fun tree =>
    let profile := decisionProfile sel tree subject
    (profile.need, MatchRelE3.leastDeadline t.worker profile.attempts)

theorem thresholds_fit {cfg : NativeConfig} {t : Time} {sel : Selection}
    {pattern subject : String} {cap deadline : Nat}
    (chosen : thresholds cfg t sel pattern subject = some (cap,deadline)) :
    Reserve cfg t sel pattern subject ↔ cap ≤ cfg.cap.toNat ∧ deadline ≤ cfg.deadline.toNat := by
  cases parsed : ParserSites.parse cfg.policy pattern with
  | error err => simp [thresholds, parsed, Except.toOption] at chosen
  | ok tree =>
    simp only [thresholds, parsed, Except.toOption, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at chosen
    obtain ⟨rfl,rfl⟩ := chosen
    simp only [Reserve, parsed, Except.ok.injEq]
    exact ⟨fun enough => enough tree rfl, fun enough other eq => eq ▸ enough⟩

variable {files : BuiltinPin.Files} {pinFiles : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {t : Time} {input : Input} {fs : Services I S} {fmt : Format I S}
  {header : ByteArray} {ns states edges : Nat} {svc : Argv.Services} {args : List String}
  {ext : RegexConfig.Error → String} {j : MatchConfig.Job} {sel : Selection} {r : Receipt}

theorem reserve_at_representative (cfg : NativeConfig) (t : Time) (sel : Selection)
    (pattern subject : String) :
    Reserve cfg t (Builtin.key sel cfg.alphabet).1 pattern subject ↔ Reserve cfg t sel pattern subject := by
  unfold Reserve Builtin.key Builtin.representative
  by_cases selected : sel.backend = .abstraction
  · simp only [selected, ite_true]
  · simp only [selected, ite_false]
    rfl

theorem sufficient_detail (d : Builtin.Detail files ext j t cfg sel r)
    (reserve : Reserve cfg t sel j.pattern j.subject) :
    Builtin.Fit j.rs t cfg sel j.pattern j.subject := by
  have enough := reserve _ d.ideal.1
  have positive : 0 < cfg.deadline.toNat :=
    (MatchRelE3.leastDeadline_positive t.worker _).trans_le enough.2
  have timely := (MatchRelE3.timely_iff_deadline (samples := t.worker) positive _).mpr enough.2
  have dominates : r.analysis.profile.need ≤ (decisionProfile sel r.analysis.tree j.subject).need ∧
      r.analysis.profile.attempts ≤ (decisionProfile sel r.analysis.tree j.subject).attempts := by
    have profileEq := d.ideal.2.2
    unfold decisionProfile
    cases picked : worker sel.backend with
    | nfa =>
      exact (MatchRelG1.ideal_profile_bounds d.oriented.valid d.ideal.2.2).2
    | derivative | antimirov =>
      simp only [picked, MatchRelG1.idealProfile, Option.some.injEq] at profileEq
      rw [profileEq]
      exact ⟨le_rfl,le_rfl⟩
  apply d.ideal.fit.mpr
  refine ⟨dominates.1.trans enough.1,?_⟩
  intro i visited
  have ns := (MatchSource.elapsed_floor (MatchSource.nanos t.worker i)).2
  have ms := timely i (visited.trans_le dominates.2)
  change MatchSource.millis (MatchSource.nanos t.worker i) < cfg.deadline.toNat at ms
  change MatchSource.nanos t.worker i < _
  omega

/-- The decision ceiling carries through the selected source worker and
independent validator to the original-subject report. -/
theorem builtin_match_reserve_sound (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Public.Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (reserve : Reserve cfg t input.options.selection input.pattern input.subject) :
    ∃ r : Receipt,
      Builtin.Detail files (input.errorText fs fmt) (input.job fs states edges) t cfg input.options.selection r ∧
      Builtin.Realization files (input.job fs states edges) t cfg input.options.selection r ∧
      Builtin.configured files states edges t input fs fmt = .ok (header,Builtin.result r) ∧
      (r.analysis.observation.data.verdict = .yes ∨ r.analysis.observation.data.verdict = .no) ∧
      (r.analysis.observation.data.verdict = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
      (r.analysis.observation.data.verdict = .no ↔ ¬ Public.Member cfg input.pattern input.subject) ∧
      r.analysis.observation.data.witness =
        (if r.analysis.observation.data.verdict = .yes
         then some ⟨input.subject,"in_language",input.subject.length⟩ else none) := by
  obtain ⟨r,⟨detail,source,ran,v,_⟩,_⟩ := builtin_analysis_source_qualified pin start domain admitted
  have enough := sufficient_detail detail reserve
  exact ⟨r,detail,source,ran,v.definite.mpr enough,v.yes.trans (and_iff_right enough),
    v.no.trans (and_iff_right enough),detail.exactFields.witness⟩

/-- One result for each analysis representative and its two publications.
The chosen format is resolved by the existing pinned publication routine. -/
theorem builtin_match_publication_reserve_sound (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Public.Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns)
    (reserve : Reserve cfg t input.options.selection input.pattern input.subject) :
    let selection := input.options.selection
    let rep := Builtin.key selection cfg.alphabet
    (∀ role : Publish.Role, Publish.rows.count (role,rep) = 1 ∧
      Publish.selections.count (role,selection,cfg.alphabet) = 1) ∧
    ∃ r : Receipt, Publish.Published pinFiles states edges t ns svc args input fs fmt cfg header r ∧
      let ans := Publish.answer input fs states edges t ns r
      (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) ∧
      (MatchCLI.status ans = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
      (MatchCLI.status ans = .no ↔ ¬ Public.Member cfg input.pattern input.subject) := by
  obtain ⟨r,h,_⟩ := match_process_source_qualified pin ordinary start domain admitted rendered
  have enough := sufficient_detail h.detail reserve
  exact ⟨fun role => Publish.coverage role _ _,r,h,h.decision.1.mpr enough,
    h.decision.2.1.trans (and_iff_right enough),h.decision.2.2.1.trans (and_iff_right enough)⟩

end RegexRel.SourceMatch.Resource
