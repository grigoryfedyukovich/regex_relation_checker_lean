module

public import RegexRel.SourceMatch.TimedSimulation

/-!
# Timed NFA worker correctness on a precompiled graph

`run_exact` takes the independent logical execution and constructs the
physical run. `run_total` removes the logical execution premise. `simulation`
connects the result to the earlier captured program and its collection
interpreter. Source bytes and the three method proofs enter at composition.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open MatchRelC3Seen (Calls Laws LiveExecution)
open MatchRelC3Timed (Invocation expected CallsAgree Fault pinnedDefault pinnedWorker)
open MatchRelA4Matches (Methods)
open MatchSource (nanos clock)
open RustNfaArena (Resources NfaWF)
open RustNfaMatch (Report)
open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)

variable {T : Type}

theorem run_exact (seen : Calls T) (laws : Laws seen) (m : Methods) (x : Invocation)
    {rs : Resources} (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : CallsAgree m x.graph x.slots) (width : (sourceWord x.subject).length < 2^64)
    {r : Report}
    (model : RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) = some r) :
    ∃ out, run seen m x = .ok out ∧ Correct laws x 0 r out := by
  obtain ⟨start, started, canonical, _⟩ := RustNfaStep.start_semantic wf x.slots room
  have loop : RustNfaMatch.loop x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) (RustNfaMatch.initial start) = some r := by
    simpa [RustNfaMatch.run, started] using model
  have trace := (RustNfaMatch.loop_trace _ _ _ _ _ _ _ _).mp loop
  obtain ⟨valid, rep⟩ := MatchRelC3Seen.seed_exact seen laws start
  have result := drive_exact laws wf room agree trace canonical rfl
    (by simpa only [RustNfaMatch.initial, Nat.zero_add] using width) valid rep
  have len : (sourceWord x.subject).length = x.subject.length := by simp [sourceWord, String.length_toList]
  simp only [run, agree.start, started]
  rw [len] at result
  simpa only [RustNfaMatch.initial, header, MatchRelC3Seen.seed, (MatchRelA3ValidatorCalls.chars_start x.subject).1] using result

theorem run_total (seen : Calls T) (laws : Laws seen) (m : Methods) (x : Invocation)
    {rs : Resources} (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : CallsAgree m x.graph x.slots) (width : (sourceWord x.subject).length < 2^64) :
    ∃ r out, RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) = some r ∧ run seen m x = .ok out ∧ Correct laws x 0 r out := by
  obtain ⟨r, model⟩ := RustNfaMatch.run_total (cap := x.cap) (deadline := x.deadlineMs)
    (clock := clock x.samples) (word := sourceWord x.subject) wf room
  obtain ⟨out, ran, good⟩ := run_exact seen laws m x wf room agree width model
  exact ⟨r, out, model, ran, good⟩

theorem simulation (seen : Calls T) (laws : Laws seen) (m : Methods) (x : Invocation)
    {rs : Resources} (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : CallsAgree m x.graph x.slots) (width : (sourceWord x.subject).length < 2^64) :
    (run seen m x).map (fun o => o.live.project laws) =
      (MatchRelC3Seen.execute seen pinnedDefault pinnedWorker m x).map
        (LiveExecution.project laws) := by
  obtain ⟨r, out, model, ran, good⟩ := run_total seen laws m x wf room agree width
  rw [ran, (MatchRelC3Seen.execute_exact seen laws pinnedDefault pinnedWorker m x).1,
    MatchRelC3Timed.execute_default_forwards MatchRelC3Timed.pinned_default_forwards,
    MatchRelC3Timed.execute_timed_exact m x wf room agree width, model]
  exact congrArg Except.ok good.project

theorem Correct.observations {seen : Calls T} {laws : Laws seen} {x : Invocation}
    {r : Report} {out : Output T} (good : Correct laws x 0 r out) :
    out.live.report = MatchRelC3Timed.projectReport x.subject (clock x.samples r.polls) r ∧
    out.live.elapsedReads = r.polls + 1 ∧
    out.trace.flatMap Action.reads =
      (List.range' 0 r.polls).map (fun i => .poll (nanos x.samples i)) ++
        [.terminal (nanos x.samples r.polls)] ∧
    out.trace.filterMap Action.taken = (sourceWord x.subject).take r.polls ∧
    out.offset = currentOffset x.subject r.polls ∧
    (out.trace.filterMap Action.stepped).length = r.transitions ∧
    follows (blocks out.trace) = true := by
  exact ⟨congrArg MatchRelC3Timed.Execution.report good.project,
    congrArg MatchRelC3Timed.Execution.elapsedReads good.project,
    good.reads, good.inputs, good.offset, good.steps, good.path.control_flow⟩

end RegexRel.SourceMatch.Timed
