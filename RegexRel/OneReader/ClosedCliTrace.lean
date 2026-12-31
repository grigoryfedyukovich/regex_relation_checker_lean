import RegexRel.OneReader.ClosedCliPinnedScope
import RegexRel.OneReader.ValueTraceRealize

/-! The complete checked CLI body has the same result as its recursive
trace in plain value memory, for the installed complete registry. The
ordinary command scope is checked against the actual initial argument. -/

namespace RegexRel.OneReader.ClosedCli
open RelationCli (runnerBody runnerCode)
open ValueMemory

theorem runScoped_iff_plain_trace {cli services prepare seed argument json frame fuel out}
    {registry : CallRegistry Store} {wrappers : CallbackRegistry Store}
    {rank : Nat → Nat} {root : Nat}
    (gate : runnerBody.check cli = true)
    (scope : mode argument = some json)
    (initial : prepare seed = some frame)
    (world : registry.world root = services json)
    (complete : CompleteWithCallbacks registry wrappers rank)
    (fit : RegistryFit plain registry) (callbacks : CallbackFit plain registry wrappers) :
    runScoped cli services prepare false fuel seed argument = some out ↔
      RunTrace plain plainBox (registry.world root)
        (BoundCallsWithCallbacks plain plainBox registry wrappers (rank root) root)
        runnerCode fuel 0 (frame.set 1 argument) out := by
  rw [runScoped_eq gate scope initial,← world]
  exact run_iff_trace_with_callbacks complete fit callbacks root fuel 0 runnerCode
    (frame.set 1 argument) out

end RegexRel.OneReader.ClosedCli
