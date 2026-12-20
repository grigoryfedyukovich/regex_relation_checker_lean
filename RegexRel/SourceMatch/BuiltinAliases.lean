module

public import RegexRel.SourceMatch.Builtin
public import RegexRel.SourceMatch.BuiltinCases
public import RegexRel.SourceMatch.OrientAliases

/-! Alias at the analysis wire. We retain each distinct abstraction
constructor in the representative table, even though its Match method
inherits the same worker. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

open RegexConfig (InnerBackend)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliInnerAliases (withInner)

def representative (s : Selection) : Selection :=
  if s.backend = .abstraction then s else {s with inner := .automata}

theorem representative_idem (sel : Selection) :
    representative (representative sel) = representative sel := by
  unfold representative
  by_cases eq : sel.backend = .abstraction <;> simp [eq]

theorem factory_same (sel : Selection) :
    MatchRelG3CliInnerAliases.factoryRoute (representative sel) =
      MatchRelG3CliInnerAliases.factoryRoute sel := by
  obtain ⟨b,i,m⟩ := sel
  cases b <;> rfl

theorem inner_configured (files : BuiltinPin.Files) (states edges : Nat) (t : Time)
    (input : Input) (fs : Services I S) (fmt : Format I S) (choice : Option InnerBackend) :
    configured files states edges t (withInner input choice) fs fmt =
      configured files states edges t input fs fmt := by
  have startup : Config.startup (withInner input choice) fs fmt = Config.startup input fs fmt := by
    simp only [Config.startup,Config.resolved,withInner]
  have sel : (withInner input choice).options.selection =
      {input.options.selection with inner := choice.getD MatchRelG3CliEndpoint.defaultSelection.inner} := rfl
  have rs : ((withInner input choice).job fs states edges).rs = (input.job fs states edges).rs := rfl
  have pat : (withInner input choice).pattern = input.pattern := rfl
  have sub : (withInner input choice).subject = input.subject := rfl
  simp only [configured,startup,sel,rs,pat,sub,Orient.analyze_inner]

theorem representative_alias (files : BuiltinPin.Files) (rs : Resources) (t : Time) (cfg : NativeConfig)
    (sel : Selection) (pattern subject : String) :
    let rep := representative sel
    MatchRelG3CliInnerAliases.factoryRoute rep = MatchRelG3CliInnerAliases.factoryRoute sel ∧
    Orient.runtime rep (cfg.request pattern subject) = Orient.runtime sel (cfg.request pattern subject) ∧
    analyze files rs t cfg rep pattern subject = analyze files rs t cfg sel pattern subject ∧
    (Fit rs t cfg rep pattern subject ↔ Fit rs t cfg sel pattern subject) := by
  refine ⟨factory_same sel,?_⟩
  dsimp only [representative]
  split
  · exact ⟨rfl,rfl,Iff.rfl⟩
  · exact ⟨Orient.runtime_inner _ _ _,Orient.analyze_inner ..,Iff.rfl⟩

end RegexRel.SourceMatch.Builtin
