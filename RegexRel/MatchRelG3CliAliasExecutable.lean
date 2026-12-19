module

public import RegexRel.MatchRelG3CliAliasArgv
public import RegexRel.MatchRelG3Executable

@[expose] public section
namespace RegexRel.MatchRelG3CliInnerAliases

open MatchRelG3CliEndpoint (Input Format platform target)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Executable (Layout process collide)
open MatchOrient (Run)
open MatchSource (Samples)

/-- The same endpoint proved with the independently linked constructors,
containers, lookup and pretty-printer execution. -/
theorem executable_endpoint (input : Input) (services : Services I S) (format : Format I S)
    (states edges : Nat) (u : Run) (samples : Samples) (l : Layout) (old : Nat) (argv : List String) :
    process input services format states edges u samples l old argv =
      input.process services format states edges l.privateHashes u samples old argv := by
  rw [MatchRelG3Executable.process_exact, input.process_exact]
  exact MatchRelG3NativeModel.process_eq (j := input.job services states edges)
    (platform states edges) (input.job_typed ..) (target states edges) input.subjectFits
    (input.errorText services format) input.options.selection u samples l.address l.privateHashes
    input.options.json old argv

theorem executable_inner_aliases (input : Input) (choice : Option RegexConfig.InnerBackend)
    (services : Services I S) (format : Format I S) (states edges : Nat) (u : Run) (samples : Samples)
    (a b : Layout) (oldA oldB : Nat) (argv otherArgv : List String) :
    process (withInner input choice) services format states edges u samples a oldA argv =
      process input services format states edges u samples b oldB otherArgv := by
  calc
    _ = process (withInner input choice) services format states edges u samples collide 0 [] :=
      MatchRelG3Executable.insensitive ..
    _ = process input services format states edges u samples collide 0 [] := by
      rw [executable_endpoint, executable_endpoint]
      exact endpoint_inner input choice services format states edges collide.privateHashes u samples 0 []
    _ = _ := (MatchRelG3Executable.insensitive ..).symm

end RegexRel.MatchRelG3CliInnerAliases
