module

public import RegexRel.MatchRelG3DispatchRefine

@[expose] public section
namespace RegexRel.MatchRelG3CliEndpoint

open RegexConfig (Selection)

def defaultRule : MatchCLI.Rule := .never
def defaultSelection : Selection := ⟨.automata, .automata, .forward⟩
def wordMax : Nat := 2^64 - 1

theorem captured_cli_defaults :
    defaultRule = .never ∧ defaultSelection.backend = .automata ∧
      defaultSelection.inner = .automata ∧ defaultSelection.orientation = .forward := ⟨rfl, rfl, rfl, rfl⟩

end RegexRel.MatchRelG3CliEndpoint
