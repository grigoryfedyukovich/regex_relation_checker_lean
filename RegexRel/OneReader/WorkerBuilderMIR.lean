import RegexRel.OneReader.MatchGraphWorkerEdge
import RegexRel.OneReader.WorkerRun
import RegexRel.OneReader.WorkerRunSound
import RegexRel.OneReader.WorkerTrace

/-! Execute the checked, typed lowering of all 50 worker blocks from the
actual builder packet.  This adapter neither receives a typed model graph
nor an expected worker result.  The representation decoder and arena
check use only the packet.  The NFA services use that very graph, and
the external clock is consumed by the worker's explicit clock cursor. -/
namespace RegexRel.OneReader.TimedWorker
open RustNfaArena (Nfa NfaWF Resources)
open MatchSource (Samples clock)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3RawNfa (observedRaw)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- The ordinary service result is augmented by the complete clock and
destructor journal returned from the lowered worker itself. -/
def invokeBuilderGraph (img : Array String) (r : Resources) (slots : Nat)
    (raw : Val) (cap deadline : Nat) (subject : String) (samples : Samples)
    (alpha repeats dots : Val) : Option (Val × Nat × List Val) := do
  guard (checkNfa img)
  let g ← checkedBuilderGraph r slots raw
  invoke img (compiledOps img g slots)
    (ofInvocation (builderInvocation g slots cap deadline subject samples))
    raw alpha repeats dots

/-- The equivalence is an equation for every packet, not just for
canonical builder success.  Failed graph and method gates remain failures. -/
theorem invokeBuilderGraph_exact {img : Array String} (ok : check img = true)
    (r : Resources) (slots : Nat) (raw : Val) (cap deadline : Nat)
    (subject : String) (samples : Samples) (alpha repeats dots : Val) :
    invokeBuilderGraph img r slots raw cap deadline subject samples alpha repeats dots =
      (executeBuilderGraph img r slots raw cap deadline subject samples).map expected := by
  unfold invokeBuilderGraph executeBuilderGraph
  rw [guard]
  split
  · cases found : checkedBuilderGraph r slots raw <;> simp [found,invoke_exact ok]
  · rfl

def invokeTightBuilderGraph (img : Array String) (raw : Val) (cap deadline : Nat)
    (subject : String) (samples : Samples) (alpha repeats dots : Val) :
    Option (Val × Nat × List Val) := do
  let g ← decodeBuilderGraph raw
  invokeBuilderGraph img (graphReserve g) g.states.length raw cap deadline subject samples alpha repeats dots

theorem invokeTightBuilderGraph_exact {img : Array String} (ok : check img = true)
    (raw : Val) (cap deadline : Nat) (subject : String) (samples : Samples)
    (alpha repeats dots : Val) :
    invokeTightBuilderGraph img raw cap deadline subject samples alpha repeats dots =
      (executeTightBuilderGraph img raw cap deadline subject samples).map expected := by
  unfold invokeTightBuilderGraph executeTightBuilderGraph
  cases decoded : decodeBuilderGraph raw <;> simp [decoded,invokeBuilderGraph_exact ok]

theorem invokeTightBuilderGraph_bad_capture {img : Array String} (bad : check img = false)
    (raw : Val) (cap deadline : Nat) (subject : String) (samples : Samples)
    (alpha repeats dots : Val) :
    invokeTightBuilderGraph img raw cap deadline subject samples alpha repeats dots = none := by
  simp [invokeTightBuilderGraph,invokeBuilderGraph,invoke,bad]

/-- The same decoded graph determines the mathematical report, the actual
MIR observation and the ordered elapsed and destructor history. No graph
success or model report is hypothesized for a packet already admitted by
the executable checker. -/
theorem invokeBuilderGraph_audited {img : Array String}
    (gate : checkNfa img = true) (ok : check img = true)
    (r : Resources) (slots : Nat) (raw : Val) (g : Nfa)
    (accepted : checkedBuilderGraph r slots raw = some g)
    (cap deadline : Nat) (subject : String) (samples : Samples)
    (alpha repeats dots : Val) (width : (sourceWord subject).length < 2^64) :
    ∃ worker out,
      raw = BuilderEntry.encodeNfa g ∧
      RustNfaMatch.run g slots cap deadline (clock samples) (sourceWord subject) = some worker ∧
      invokeBuilderGraph img r slots raw cap deadline subject samples alpha repeats dots =
        some (expected out) ∧
      Audit (ofInvocation (builderInvocation g slots cap deadline subject samples)) out ∧
      out.report = observedRaw samples subject worker ∧ out.reads = worker.polls+1 := by
  obtain ⟨packet,worker,out,ran,actual,fields,reads⟩ :=
    executeBuilderGraph_total_decoded gate r slots raw g accepted cap deadline subject samples width
  refine ⟨worker,out,packet,ran,?_,?_,fields,reads⟩
  · rw [invokeBuilderGraph_exact ok,actual]; rfl
  · rw [executeBuilderGraph_checked gate r slots raw g accepted] at actual
    exact execute_audit actual

end RegexRel.OneReader.TimedWorker
