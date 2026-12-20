module

public import RegexRel.SourceMatch.NfaMethods
public import RegexRel.SourceMatch.NfaProfile
public import RegexRel.SourceMatch.SeenClock
public import RegexRel.SourceMatch.TimedReplay

/-!
# Translated execution and the original precompiled input

A decoded program is an option, independently of the checked execution's
fault channel. The register machine for validation has its own early exit.
The source worker never consumes that Boolean to compute its own report.
-/

@[expose] public section
namespace RegexRel.SourceMatch.NfaPin

open RustNfaArena (Resources NfaWF)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods pinnedMatches)
open MatchRelC3Timed (Invocation Execution Fault CallsAgree pinnedDefault)
open MatchRelC3Seen (Calls Laws LiveExecution)
open MatchSource (clock)

def workerImage (bytes : ByteArray) : Option MatchRelC3Timed.Program :=
  if checkMir bytes then workerCode body7 relation else none

def translated {T} (bytes : ByteArray) (seen : Calls T) (laws : Laws seen) (m : Methods)
    (x : Invocation) : Option (Except Fault Execution) := do
  let code ← workerImage bytes
  return (MatchRelC3Seen.execute seen pinnedDefault code m x).map (LiveExecution.project laws)

def sourceWorker (files : Files) (f : Service) (mem : Edges.Memory) (hash : Seen.Hash)
    (x : Invocation) : Option (Except Fault (Timed.Output Seen.Table)) :=
  (link files f mem).map fun m => Timed.run (Seen.calls hash) m x

theorem closed_on_mismatch {files : Files} (bad : load files = none)
    (f : Service) (mem : Edges.Memory) (hash : Seen.Hash) (x : Invocation) :
    sourceWorker files f mem hash x = none ∧
    validate files f mem x.graph x.slots x.subject = none := by
  exact ⟨by simp [sourceWorker, link, bad], validator_refusal bad x.subject⟩

theorem decode_link {files : Files} {p} (ok : load files = some p) :
    workerImage files.mir = some MatchRelC3Timed.pinnedWorker ∧
    pinnedMatches.mapM ValidatorCode.encode = some body6.code ∧
    seedCode body0 = MatchRelA4NfaBoundaryCaptured.start ∧
    closureCode body1 body2 = MatchRelA4Closure.capturedClosure ∧
    stepCode body3 = MatchRelA4StepCaptured.captured ∧
    acceptCode body4 body5 = MatchRelA4NfaBoundaryCaptured.accept := by
  exact ⟨by rw [workerImage, (load_iff.mp ok).2.2.2.1, ite_eq_left rfl, timed_code],
    ValidatorCode.matches_code, graph_operands⟩

/-- At the translated-body boundary the collection service and callees
are still parametric. The source result below constructs the callees. -/
theorem timed_body_exact {T} {bytes : ByteArray} (checked : checkMir bytes = true)
    (seen : Calls T) (laws : Laws seen) (m : Methods) (x : Invocation) {rs : Resources}
    (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : CallsAgree m x.graph x.slots)
    (width : (sourceWord x.subject).length < 2^64) :
    translated bytes seen laws m x =
      some ((Timed.run seen m x).map (fun o => o.live.project laws)) := by
  rw [translated, workerImage, checked, ite_eq_left rfl, timed_code, Timed.simulation seen laws m x wf room agree width]
  rfl

theorem source_replay {files : Files} {p} (pin : load files = some p) {f : Service}
    {mem : Edges.Memory} {hash : Seen.Hash} {x : Invocation} {r : RustNfaMatch.Report}
    {out : Timed.Output Seen.Table}
    (exec : Timed.run (Seen.calls hash) (Edges.methods f mem) x = .ok out)
    (good : Timed.Correct (Seen.laws hash) x 0 r out) (clocked : SeenClock x hash r out) :
    ∃ observed : Clock.Reads r.polls, observed.Agrees x.samples ∧
      out.trace.flatMap Timed.Action.reads = observed.events ∧
      ∀ t : MatchSource.Samples, observed.Agrees t →
        sourceWorker files f mem hash {x with samples := t} = some (.ok out) := by
  obtain ⟨tape, agrees, events, _⟩ := clocked.finite
  refine ⟨tape, agrees, events, fun t same => ?_⟩
  simp only [sourceWorker, link, pin, Option.map_some]
  exact congrArg some (Timed.finite_replay exec good agrees same)

end RegexRel.SourceMatch.NfaPin
