import RegexRel.OneReader.WorkerNfa
import RegexRel.OneReader.WorkerSpec
import RegexRel.MatchRelG3RawApiRefine

/-! The checked worker’s typed result is the exact timed NFA report.
The proof relates the worker’s duplicate-free list of subsets to the
mathematical seen set and preserves the position of each clock read. -/
namespace RegexRel.OneReader.TimedWorker

open RustNfaArena (Nfa NfaWF Resources)
open RustNfaSubset (Canonical)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples clock nanos)
open MatchRelG3RawNfa (observedRaw resultRecord)

abbrev Invocation := MatchRelC3Timed.Invocation

def ofInvocation (x : Invocation) : Args := ⟨x.subject, x.cap, x.deadlineMs, nanos x.samples⟩

def compiledOps (image : Array String) (graph : Nfa) (slots : Nat) : Ops where
  start := compiledStart image graph slots
  step := compiledStep image graph slots
  accept := compiledAccept image graph

def Output.projection (out : Output) : MatchReport.RawResult × Nat := (out.report, out.reads)

private def position (s : State) : RustNfaMatch.Position := ⟨s.subset, s.seen.toFinset, s.reads⟩

private theorem initial_position (ids : List Nat) : position (initial ids) = RustNfaMatch.initial ids := by
  simp [position, initial, RustNfaMatch.initial]

private theorem next_position (a : Args) (s : State) (next : List Nat) :
    position (advanceState (charge (poll a s)) next) = RustNfaMatch.advance (position s) next := by
  by_cases seen : next ∈ s.seen
  · have already : next ∈ s.seen.toFinset := List.mem_toFinset.mpr seen
    simp [position, advanceState, charge, poll, RustNfaMatch.advance, seen, Finset.insert_eq_of_mem already]
  · simp [position, advanceState, charge, poll, RustNfaMatch.advance, seen, List.toFinset_cons]

private theorem next_distinct (a : Args) (s : State) (next : List Nat) (distinct : s.seen.Nodup) :
    (advanceState (charge (poll a s)) next).seen.Nodup := by
  by_cases seen : next ∈ s.seen <;> simp [advanceState, charge, poll, seen, distinct]

set_option maxRecDepth 8000 in
private theorem loop_projection {image : Array String} (checked : NfaChecks image)
    (x : Invocation) {resources : Resources} (valid : NfaWF resources x.graph)
    (room : x.graph.states.length ≤ x.slots) (word : List Char) (s : State)
    (canonical : Canonical x.graph.states.length s.subset) (distinct : s.seen.Nodup)
    (count : s.generated = s.reads) (fits : s.reads + word.length < 2^64) :
    (loop (compiledOps image x.graph x.slots) (ofInvocation x) word s).map Output.projection =
      (RustNfaMatch.loop x.graph x.slots x.cap x.deadlineMs (clock x.samples)
        (word.map RustDebugChar.ofChar) (position s)).map
        (fun r => (observedRaw x.samples x.subject r, r.polls + 1)) := by
  induction word generalizing s with
  | nil =>
    have accept : (compiledOps image x.graph x.slots).accept s.subset = RustNfaSubset.accepting x.graph s.subset :=
      compiledAccept_exact checked x.graph s.subset canonical
    rw [loop, final, accept, List.map_nil, RustNfaMatch.loop]
    change _ = ((RustNfaSubset.accepting x.graph s.subset).map (RustNfaMatch.finish (position s))).map _
    cases accepted : RustNfaSubset.accepting x.graph s.subset with
    | none => rfl
    | some answer =>
      cases answer <;>
        simp [finish, ofInvocation, Output.projection, observedRaw, RustNfaMatch.finish, position,
          MatchOrient.nfaRaw, MatchOrient.nfaCode, MatchOrient.decision, MatchOrient.emit,
          MatchSource.clock, MatchSource.millis, List.toFinset_card_of_nodup distinct, count]
  | cons ch tail ih =>
    have cards := List.toFinset_card_of_nodup distinct
    have width : s.generated + 1 < 18446744073709551616 := by
      change s.generated + 1 < 2^64
      simp only [List.length_cons] at fits
      omega
    have samePoll : x.deadlineMs * 1000000 ≤ nanos x.samples s.reads ↔ x.deadlineMs ≤ clock x.samples s.reads :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).symm
    by_cases late : x.deadlineMs ≤ clock x.samples s.reads
    · have timeoutNow := samePoll.mpr late
      have lateAtPos : x.deadlineMs ≤ clock x.samples (position s).cursor := late
      rw [loop, List.map_cons, RustNfaMatch.loop, ite_eq_left lateAtPos]
      change Option.map Output.projection (if x.deadlineMs * 1000000 ≤ nanos x.samples s.reads then _ else _) = _
      rw [ite_eq_left timeoutNow]
      simp [position, timeout, poll, finish, Output.projection, observedRaw, MatchOrient.nfaRaw, MatchOrient.nfaCode,
        MatchOrient.emit, MatchSource.clock, MatchSource.millis, RustNfaMatch.expired, cards, count, ofInvocation]
    · have timely : ¬ x.deadlineMs * 1000000 ≤ nanos x.samples s.reads := fun stopped => late (samePoll.mp stopped)
      have timelyAtPos : ¬ x.deadlineMs ≤ clock x.samples (position s).cursor := late
      obtain ⟨next, stepped, nextCanonical, _⟩ :=
        RustNfaStep.step_semantic valid x.slots room s.subset (RustDebugChar.ofChar ch) canonical
      have actual : (compiledOps image x.graph x.slots).step s.subset ch = some next :=
        (compiledStep_exact checked valid x.slots room s.subset canonical ch).trans stepped
      have steppedAtPos : RustNfaStep.step x.graph x.slots (position s).subset (RustDebugChar.ofChar ch) = some next := stepped
      have denial : (next ∉ (position s).seen ∧ x.cap ≤ (position s).seen.card) ↔
          (next ∉ s.seen ∧ x.cap ≤ s.seen.length) := by simp [position, cards]
      have noOverflow : ¬ 18446744073709551616 ≤ s.generated + 1 := Nat.not_le_of_gt width
      rw [loop, List.map_cons, RustNfaMatch.loop, ite_eq_right timelyAtPos]
      change Option.map Output.projection (if x.deadlineMs * 1000000 ≤ nanos x.samples s.reads then _ else _) = _
      rw [ite_eq_right timely, ite_eq_right noOverflow]
      change Option.map Output.projection (((compiledOps image x.graph x.slots).step s.subset ch).bind _) = _
      rw [actual, steppedAtPos, Option.bind_some]
      change Option.map Output.projection (if next ∉ s.seen ∧ x.cap ≤ s.seen.length then _ else _) =
        Option.map (fun r => (observedRaw x.samples x.subject r, r.polls + 1))
          (if next ∉ (position s).seen ∧ x.cap ≤ (position s).seen.card then _ else _)
      by_cases denied : next ∉ s.seen ∧ x.cap ≤ s.seen.length
      · rw [ite_eq_left (denial.mpr denied), ite_eq_left denied]
        simp [limit, charge, poll, finish, Output.projection, observedRaw, MatchOrient.nfaRaw,
          MatchOrient.nfaCode, MatchOrient.emit, MatchSource.clock, MatchSource.millis,
          RustNfaMatch.atLimit, position, cards, count, ofInvocation]
      · rw [ite_eq_right (fun full => denied (denial.mp full)), ite_eq_right denied]
        let state := advanceState (charge (poll (ofInvocation x) s)) next
        have stateWidth : state.reads + tail.length < 2^64 := by
          change s.reads + 1 + tail.length < 2^64
          simp only [List.length_cons] at fits
          omega
        have stateCount : state.generated = state.reads := by
          change s.generated + 1 = s.reads + 1
          rw [count]
        have rest := ih state nextCanonical (next_distinct _ _ _ distinct) stateCount stateWidth
        have stepPosition : position state = RustNfaMatch.advance (position s) next := next_position _ _ _
        rw [stepPosition] at rest
        exact rest

theorem execute_compiled_exact {image : Array String} (checked : NfaChecks image)
    (x : Invocation) {resources : Resources} (valid : NfaWF resources x.graph)
    (room : x.graph.states.length ≤ x.slots) (width : (sourceWord x.subject).length < 2^64) :
    (execute (compiledOps image x.graph x.slots) (ofInvocation x)).map Output.projection =
      (RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples) (sourceWord x.subject)).map
        (fun r => (observedRaw x.samples x.subject r, r.polls + 1)) := by
  obtain ⟨ids, started, canonical, _⟩ := RustNfaStep.start_semantic valid x.slots room
  have compiled : (compiledOps image x.graph x.slots).start = some ids :=
    (compiledStart_exact checked valid x.slots room).trans started
  have wordWidth : (initial ids).reads + x.subject.toList.length < 2^64 := by
    simpa [initial, sourceWord] using width
  have exactLoop := loop_projection checked x valid room x.subject.toList (initial ids)
    canonical (by simp [initial]) rfl wordWidth
  rw [initial_position] at exactLoop
  simpa [execute, compiled, ofInvocation, RustNfaMatch.run, started, sourceWord] using exactLoop

theorem execute_compiled_on_run {image : Array String} (checked : NfaChecks image)
    (x : Invocation) {resources : Resources} (valid : NfaWF resources x.graph)
    (room : x.graph.states.length ≤ x.slots) (width : (sourceWord x.subject).length < 2^64)
    {worker : RustNfaMatch.Report}
    (ran : RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples) (sourceWord x.subject) =
      some worker) :
    ∃ out, execute (compiledOps image x.graph x.slots) (ofInvocation x) = some out ∧
      out.report = observedRaw x.samples x.subject worker ∧ out.reads = worker.polls + 1 := by
  have exactRun := execute_compiled_exact checked x valid room width
  rw [ran] at exactRun
  cases result : execute (compiledOps image x.graph x.slots) (ofInvocation x) with
  | none => simp [result] at exactRun
  | some out => exact ⟨out, rfl, by simpa [result, Output.projection] using exactRun⟩

/-- The compiled services produce a typed result on every admitted input. -/
theorem execute_compiled_total {image : Array String} (checked : NfaChecks image)
    (x : Invocation) {resources : Resources} (valid : NfaWF resources x.graph)
    (room : x.graph.states.length ≤ x.slots) (width : (sourceWord x.subject).length < 2^64) :
    ∃ worker out,
      RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples) (sourceWord x.subject) =
        some worker ∧
      execute (compiledOps image x.graph x.slots) (ofInvocation x) = some out ∧
      out.report = observedRaw x.samples x.subject worker ∧ out.reads = worker.polls + 1 := by
  obtain ⟨worker, ran⟩ := RustNfaMatch.run_total (cap := x.cap) (deadline := x.deadlineMs)
    (clock := clock x.samples) (word := sourceWord x.subject) valid room
  obtain ⟨out, executed, fields, reads⟩ := execute_compiled_on_run checked x valid room width ran
  exact ⟨worker, out, ran, executed, fields, reads⟩

/-- The interpreted worker and the C3 timed program agree with the compiled
NFA calls installed at the three method boundaries in both executions. -/
theorem execute_compiled_c3 {image : Array String} (checked : NfaChecks image)
    (x : Invocation) {resources : Resources} (valid : NfaWF resources x.graph)
    (room : x.graph.states.length ≤ x.slots) (width : (sourceWord x.subject).length < 2^64) :
    (execute (compiledOps image x.graph x.slots) (ofInvocation x)).map Output.projection =
      (MatchRelC3Timed.execute MatchRelC3Timed.pinnedWorker (compiledMethods image) x).toOption.map
        (fun result => (result.report.raw, result.elapsedReads)) := by
  rw [execute_compiled_exact checked x valid room width,
    MatchRelC3Timed.execute_timed_exact _ x valid room (compiledMethods_agree checked valid x.slots room) width]
  cases RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples) (sourceWord x.subject) with
  | none => rfl
  | some worker =>
    simp [MatchRelC3Timed.withTiming, MatchRelC3Timed.expected, MatchRelC3Timed.project_raw,
      Except.toOption, observedRaw]

/-- The terminal read selects the analysis time after all deadline polls.
Every earlier clock observation is bounded by the published time. -/
theorem published_time (x : Invocation) {out : Output} {worker : RustNfaMatch.Report}
    (fields : out.report = observedRaw x.samples x.subject worker) (reads : out.reads = worker.polls + 1) :
    out.report.analysis = clock x.samples worker.polls ∧
      (∀ i < out.reads, clock x.samples i ≤ out.report.analysis) := by
  have terminal : out.report.analysis = clock x.samples worker.polls := by rw [fields]; rfl
  exact ⟨terminal, fun i before => terminal ▸ MatchSource.clock_order x.samples (by omega)⟩

/-- The backend result supplies the whole report constructor input with
its witness, relation, counters and measured analysis time. -/
theorem result_record_exact (x : Invocation) (cfg : MatchRelG3RawNfa.NativeConfig)
    (timing : MatchJSON.Measured) {out : Output} {worker : RustNfaMatch.Report}
    (fields : out.report = observedRaw x.samples x.subject worker) :
    MatchReport.afterCheck (MatchRelG3RawNfa.parameters cfg timing x.graph)
      x.subject out.report timing.validationMs = resultRecord cfg timing x.graph x.samples x.subject worker := by
  rw [fields, resultRecord]

end RegexRel.OneReader.TimedWorker
