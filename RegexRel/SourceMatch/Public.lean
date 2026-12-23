module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.PublicLink
public import RegexRel.SourceMatch.PublicProof
public import RegexRel.SourceMatch.ReportPhases

/-!
# The default library entry and canonical R01 analysis

The library accepts the raw record. The configured entry starts after
typed option decoding and can fail before invoking any analysis. Its
projection outside the selected route is distinct from a Rust result.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open Public (Time Domain Result analyze Fit Answer)

variable {files : PublicPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

/-- All three parse outcomes and a nonempty typed return for every in-domain
raw request. This includes an invalid CI value or zero cap or deadline. -/
theorem analyze_match_source_complete (pin : Fix04.PublicPin.load files = some p)
    (domain : Domain rs t cfg pattern subject) :
    Result files.nfa rs t cfg pattern subject (analyze files rs t cfg pattern subject) := by
  rw [Public.analyze_eq pin _ _ _ _ _ domain.parser]
  exact Public.classify (Fix04.PublicPin.nfa_bound pin) domain

theorem analyze_match_source_iff (pin : Fix04.PublicPin.load files = some p)
    (domain : Domain rs t cfg pattern subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ y, analyze files rs t cfg pattern subject = some (.ok (.inl y), [.graph,.expression]) ∧
      ((y.verdict = .yes ∨ y.verdict = .no) ↔ Fit rs t cfg pattern subject) ∧
      (y.verdict = .yes ↔ Fit rs t cfg pattern subject ∧ Public.Member cfg pattern subject) ∧
      (y.verdict = .no ↔ Fit rs t cfg pattern subject ∧ ¬Public.Member cfg pattern subject) ∧
      (y.verdict = .unknown ↔ ¬Fit rs t cfg pattern subject) := by
  obtain ⟨y,got,answer⟩ := (analyze_match_source_complete pin domain).verdict admitted
  exact ⟨y,got,answer.definite,answer.yes,answer.no,answer.unknown⟩

namespace Public

abbrev Selected := Except MatchCLI.Process (ByteArray × Option Wire)

def configured (files : PublicPin.Files) (rs : Resources) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) : Selected :=
  Config.forward input fs fmt (withBackend files rs t input)

def Canonical (input : Input) (cfg : NativeConfig) : Prop :=
  input.options.selection = defaultSelection ∧ cfg.alphabet = .ascii

def Ready (rs : Resources) (t : Time) (input : Input) (fs : Services I S) (fmt : Format I S) : Prop :=
  ∀ cfg header, Config.startup input fs fmt = .ok (cfg,header) →
    Canonical input cfg → Domain rs t cfg input.pattern input.subject

inductive Outcome (files : PublicPin.Files) (rs : Resources) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) : Selected → Prop
  | failure (err) (why : Config.startup input fs fmt = .error err) :
      Outcome files rs t input fs fmt (.error err)
  | outside (cfg header) (started : Config.startup input fs fmt = .ok (cfg,header))
      (other : ¬Canonical input cfg) :
      Outcome files rs t input fs fmt (.ok (header,none))
  | analysis (cfg header) (started : Config.startup input fs fmt = .ok (cfg,header))
      (selected : Canonical input cfg)
      (limits : 1 ≤ cfg.ciExit.toInt ∧ cfg.ciExit.toInt ≤ 255 ∧
        0 < cfg.cap.toNat ∧ 0 < cfg.repeatLimit.toNat ∧ 0 < cfg.deadline.toNat)
      (origin : ∃ raw checked, MatchRelG3ConfigFile.loadConfig fs MatchRelG3CliEndpoint.wordMax
          input.options.explicit = .ok raw ∧
        cfg.values = RegexConfig.applyOverrides raw input.options.flags.overrides ∧
        MatchConfig.Sized MatchRelG3CliEndpoint.wordMax cfg.values ∧
        input.startup fs fmt rs.stateSlots rs.edgeSlots = .ok (checked,header) ∧
        checked.val = cfg.values ∧
        MatchConfig.request (input.job fs rs.stateSlots rs.edgeSlots) checked =
          cfg.request input.pattern input.subject)
      (analysis : Result files.nfa rs t cfg input.pattern input.subject
        (analyze files rs t cfg input.pattern input.subject)) :
      Outcome files rs t input fs fmt
        (.ok (header,some (analyze files rs t cfg input.pattern input.subject)))

theorem selected (files : PublicPin.Files) (rs : Resources) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) {header}
    (start : Config.startup input fs fmt = .ok (cfg,header)) (sel : Canonical input cfg) :
    configured files rs t input fs fmt =
      .ok (header,some (analyze files rs t cfg input.pattern input.subject)) := by
  rw [configured,Config.forward_ok _ _ _ _ start sel.1 sel.2,wrapper _ _ _ _ _ sel.1]

theorem startup_failure (files : PublicPin.Files) (rs : Resources) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) {err} :
    configured files rs t input fs fmt = .error err ↔ Config.startup input fs fmt = .error err :=
  Config.forward_error_iff ..

def ConfigFit (rs : Resources) (t : Time) (cfg : NativeConfig) (pattern subject : String) : Prop :=
  ∃ tree g profile, Ideal rs cfg pattern subject tree g profile ∧
    profile.Fits t.worker cfg.cap.toNat cfg.deadline.toNat

theorem positive_fit (positive : 0 < cfg.cap.toNat) :
    Fit rs t cfg pattern subject ↔ ConfigFit rs t cfg pattern subject := by
  simp only [Fit,ConfigFit,MatchRelG3RawNfa.fits_positive _ _ positive]

end Public

/-- Total typed startup and analysis. No success, parse, compilation,
time budget success, or report agreement is assumed. -/
theorem forward_automata_source_complete (pin : Fix04.PublicPin.load files = some p)
    (input : Input) (fs : Services I S) (fmt : Format I S)
    (ready : Public.Ready rs t input fs fmt) :
    Public.Outcome files rs t input fs fmt (Public.configured files rs t input fs fmt) := by
  cases start : Config.startup input fs fmt with
  | error err =>
    rw [(Public.startup_failure ..).mpr start]
    exact .failure _ start
  | ok pair =>
    obtain ⟨c,header⟩ := pair
    by_cases sel : Public.Canonical input c
    · rw [Public.selected _ _ _ _ _ _ start sel]
      exact .analysis _ _ start sel (Config.successful_limits _ _ _ start)
        (effective_request_refines _ _ _ _ _ start)
        (analyze_match_source_complete pin (ready _ _ start sel))
    · rw [Public.configured, Config.forward_other _ _ _ _ start sel]
      exact .outside _ _ start sel

theorem forward_automata_source_iff (pin : Fix04.PublicPin.load files = some p)
    (input : Input) (fs : Services I S) (fmt : Format I S) {header}
    (start : Config.startup input fs fmt = .ok (cfg, header)) (sel : Public.Canonical input cfg)
    (domain : Domain rs t cfg input.pattern input.subject)
    (grammar : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList) :
    ∃ y, Public.configured files rs t input fs fmt =
      .ok (header,some (some (.ok (.inl y), [.graph,.expression]))) ∧
      Answer (Public.ConfigFit rs t cfg input.pattern input.subject)
        (Public.Member cfg input.pattern input.subject) y := by
  obtain ⟨y,got,answer⟩ := (analyze_match_source_complete pin domain).verdict grammar
  rw [Public.selected _ _ _ _ _ _ start sel,got,
    ← Public.positive_fit (Config.successful_limits _ _ _ start).2.2.1]
  exact ⟨y,rfl,answer⟩

end RegexRel.SourceMatch
