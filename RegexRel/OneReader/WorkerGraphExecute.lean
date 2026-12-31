import RegexRel.OneReader.WorkerGraphHandoff
import RegexRel.OneReader.WorkerTyped

/-! Actual builder-value input for the already checked, compiled NFA method
worker. A typed graph is decoded from the raw returned builder value and
cannot be substituted by the caller. The timed worker executes the compiled
start/step/accept operations against that very graph. -/
namespace RegexRel.OneReader.TimedWorker

open RustNfaArena (Nfa NfaWF Resources)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples clock)
open MatchRelG3RawNfa (observedRaw)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def builderInvocation (g : Nfa) (slots cap deadline : Nat) (subject : String)
    (samples : Samples) : Invocation := ⟨g,slots,cap,deadline,subject,samples⟩

/-- No graph, search result, or model-provided method response is accepted
as an input. The only graph input is the actual value packet. Capture gate,
exact raw graph shape/re-encoding, arena validity and scratch room all run
before the worker. Clock samples remain the explicit external contract. -/
def executeBuilderGraph (img : Array String) (r : Resources) (slots : Nat)
    (raw : Val) (cap deadline : Nat) (subject : String) (samples : Samples) : Option Output :=
  if checkNfa img then
    (checkedBuilderGraph r slots raw).bind fun g =>
      execute (compiledOps img g slots) (ofInvocation (builderInvocation g slots cap deadline subject samples))
  else none

theorem executeBuilderGraph_checked {img : Array String} (gate : checkNfa img = true)
    (r : Resources) (slots : Nat) (raw : Val) (g : Nfa)
    (accepted : checkedBuilderGraph r slots raw = some g)
    (cap deadline : Nat) (subject : String) (samples : Samples) :
    executeBuilderGraph img r slots raw cap deadline subject samples =
      execute (compiledOps img g slots) (ofInvocation (builderInvocation g slots cap deadline subject samples)) := by
  simp [executeBuilderGraph,gate,accepted]

theorem executeBuilderGraph_exact {img : Array String} (gate : checkNfa img = true)
    (r : Resources) (slots : Nat) (raw : Val) (g : Nfa)
    (packet : raw = BuilderEntry.encodeNfa g) (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (cap deadline : Nat) (subject : String) (samples : Samples)
    (width : (sourceWord subject).length < 2^64) :
    (executeBuilderGraph img r slots raw cap deadline subject samples).map Output.projection =
      (RustNfaMatch.run g slots cap deadline (clock samples) (sourceWord subject)).map
        (fun report => (observedRaw samples subject report,report.polls+1)) := by
  have decoded : checkedBuilderGraph r slots raw = some g := by
    rw [packet]
    exact checkedBuilderGraph_exact r slots g wf room
  rw [executeBuilderGraph_checked gate r slots raw g decoded]
  exact execute_compiled_exact (checkNfa_sound gate) (builderInvocation g slots cap deadline subject samples) wf room width

/-- Success of the mathematical and actual worker is proved rather than
supplied. The complete report and terminal clock-read count correspond to
the independent source worker using the very same builder graph and samples. -/
theorem executeBuilderGraph_total {img : Array String} (gate : checkNfa img = true)
    (r : Resources) (slots : Nat) (raw : Val) (g : Nfa)
    (packet : raw = BuilderEntry.encodeNfa g) (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (cap deadline : Nat) (subject : String) (samples : Samples)
    (width : (sourceWord subject).length < 2^64) :
    ∃ worker out,
      RustNfaMatch.run g slots cap deadline (clock samples) (sourceWord subject) = some worker ∧
      executeBuilderGraph img r slots raw cap deadline subject samples = some out ∧
      out.report = observedRaw samples subject worker ∧ out.reads = worker.polls+1 := by
  have decoded : checkedBuilderGraph r slots raw = some g := by
    rw [packet]
    exact checkedBuilderGraph_exact r slots g wf room
  rw [executeBuilderGraph_checked gate r slots raw g decoded]
  exact execute_compiled_total (checkNfa_sound gate) (builderInvocation g slots cap deadline subject samples) wf room width

/-- No independent typed graph is needed even in the theorem's premise;
the checked value decoder supplies its exact identity, wf, and scratch room.
This also proves all successful arbitrary raw graph transfers satisfy the
existing worker result theorem rather than merely returning a value. -/
theorem executeBuilderGraph_total_decoded {img : Array String} (gate : checkNfa img = true)
    (r : Resources) (slots : Nat) (raw : Val) (g : Nfa)
    (accepted : checkedBuilderGraph r slots raw = some g)
    (cap deadline : Nat) (subject : String) (samples : Samples)
    (width : (sourceWord subject).length < 2^64) :
    raw = BuilderEntry.encodeNfa g ∧
    ∃ worker out,
      RustNfaMatch.run g slots cap deadline (clock samples) (sourceWord subject) = some worker ∧
      executeBuilderGraph img r slots raw cap deadline subject samples = some out ∧
      out.report = observedRaw samples subject worker ∧ out.reads = worker.polls+1 := by
  obtain ⟨packet,wf,room,_⟩ := checkedBuilderGraph_sound r slots raw g accepted
  exact ⟨packet,executeBuilderGraph_total gate r slots raw g packet wf room cap deadline subject samples width⟩

theorem executeBuilderGraph_badPacket {img : Array String} (r : Resources) (slots : Nat)
    (raw : Val) (bad : checkedBuilderGraph r slots raw = none)
    (cap deadline : Nat) (subject : String) (samples : Samples) :
    executeBuilderGraph img r slots raw cap deadline subject samples = none := by
  by_cases gate : checkNfa img = true <;> simp [executeBuilderGraph,gate,bad]

theorem executeBuilderGraph_badCapture {img : Array String} (bad : checkNfa img = false)
    (r : Resources) (slots : Nat) (raw : Val) (cap deadline : Nat) (subject : String)
    (samples : Samples) :
    executeBuilderGraph img r slots raw cap deadline subject samples = none := by
  simp [executeBuilderGraph,bad]

end RegexRel.OneReader.TimedWorker
