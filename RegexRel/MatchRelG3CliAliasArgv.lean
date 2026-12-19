module

public import RegexRel.MatchRelG3CliRouteTable

@[expose] public section
namespace RegexRel.MatchRelG3CliInnerAliases

open RegexConfig (InnerBackend)
open MatchRelG3CliEndpoint (Input Format match_from_typed_cli)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Measured (Hashes)
open MatchOrient (Run)
open MatchSource (Samples)

/-- The verified typed entry can compare different original command lines.
The diagnostic echo only receives argv on a generic internal-error path,
which the linked typed model rules out under its stated execution contract. -/
theorem endpoint_argv (input : Input) (services : Services I S) (format : Format I S)
    (stateSlots edgeSlots : Nat) (h : Hashes) (u : Run) (samples : Samples) (old : Nat)
    (argv otherArgv : List String) :
    input.process services format stateSlots edgeSlots h u samples old argv =
      input.process services format stateSlots edgeSlots h u samples old otherArgv := by
  obtain ⟨_, ⟨_, outputs⟩, _⟩ := match_from_typed_cli input services format stateSlots edgeSlots u samples
  exact (outputs h old argv).trans (outputs h old otherArgv).symm

theorem endpoint_inner_raw_argv (input : Input) (choice : Option InnerBackend)
    (services : Services I S) (format : Format I S) (stateSlots edgeSlots : Nat)
    (h : Hashes) (u : Run) (samples : Samples) (old : Nat) (argv otherArgv : List String) :
    (withInner input choice).process services format stateSlots edgeSlots h u samples old argv =
      input.process services format stateSlots edgeSlots h u samples old otherArgv :=
  (endpoint_inner input choice services format stateSlots edgeSlots h u samples old argv).trans
    (endpoint_argv input services format stateSlots edgeSlots h u samples old argv otherArgv)

end RegexRel.MatchRelG3CliInnerAliases
