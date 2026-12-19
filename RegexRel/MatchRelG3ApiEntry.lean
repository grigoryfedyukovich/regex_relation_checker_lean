module

public import RegexRel.MatchRelG3AnalyzeRefine
public import RegexRel.MatchRelG3ConfigFile

@[expose] public section
namespace RegexRel.MatchRelG3ApiEntry

def defaultBackend : RustPublicRoutes.Backend := .native .automata

def analyzeDefault (calls : MatchRelG3Analyze.Calls C RustPublicRoutes.Backend T D F E G O R X)
    (pattern input : String) (config : C) :=
  MatchRelG3Analyze.run MatchRelG3Analyze.captured calls ⟨pattern, input, config, defaultBackend⟩

theorem default_api_contract (calls : MatchRelG3Analyze.Calls C RustPublicRoutes.Backend T D F E G O R X)
    (pattern input : String) (config : C) :
    analyzeDefault calls pattern input config =
      MatchRelG3Analyze.contract calls ⟨pattern, input, config, .native .automata⟩ :=
  MatchRelG3Analyze.captured_analyzer_refines calls _

def load (services : MatchRelG3ConfigFile.Services I S) (wordMax : Nat) (path : String) :=
  (MatchRelG3ConfigFile.loadRaw services wordMax path).bind fun raw =>
    (MatchRelG3Config.capturedValidation.run raw).mapError MatchRelG3ConfigFile.Failure.validation

theorem load_order (services : MatchRelG3ConfigFile.Services I S) (wordMax : Nat) (path : String) :
    load services wordMax path =
      (MatchRelG3ConfigFile.loadRaw services wordMax path).bind fun raw =>
        (RegexConfig.validate raw).mapError MatchRelG3ConfigFile.Failure.validation := by
  unfold load
  simp only [MatchRelG3Config.captured_validation]

end RegexRel.MatchRelG3ApiEntry
