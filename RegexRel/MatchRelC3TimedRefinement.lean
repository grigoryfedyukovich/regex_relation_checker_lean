module

public import RegexRel.MatchRelC3TimedImage
public import RegexRel.MatchOrient

@[expose] public section

namespace RegexRel.MatchRelC3Timed

open RustNfaArena (Nfa NfaWF Resources)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods)
open MatchSource (Samples asNanos nanos millis clock timedNfa)
open RustNfaMatch (Position Report Stop)
open RustNfaSubset (Canonical)

def reportCode : Status → MatchReport.Code
  | .found => .found
  | .exhausted => .exhausted
  | .stateLimit => .limit
  | .timeout => .timeout

def BackendResult.raw (r : BackendResult) : MatchReport.RawResult :=
  ⟨reportCode r.status, r.witness, r.relation, r.visitedStates, r.generatedTransitions,
    r.analysisMs, r.witnessExtractionMs⟩

def projectReport (subject : String) (used : Nat) (r : Report) : BackendResult :=
  let visited := r.position.seen.card
  let transitions := r.transitions
  match r.stop with
  | .decided true => ⟨.found, some subject, some "in_language", visited, transitions, used, 0⟩
  | .decided false => ⟨.exhausted, none, none, visited, transitions, used, 0⟩
  | .timeout => ⟨.timeout, none, none, visited, transitions, used, 0⟩
  | .stateLimit _ => ⟨.stateLimit, none, none, visited, transitions, used, 0⟩

theorem project_raw (subject : String) (used : Nat) (r : Report) :
    (projectReport subject used r).raw = MatchOrient.nfaRaw subject used r := by
  unfold MatchOrient.nfaRaw
  cases reason : r.stop with
  | decided answer => cases answer <;> simp [projectReport, reason, BackendResult.raw, reportCode,
      MatchOrient.nfaCode, MatchOrient.decision, MatchOrient.emit]
  | timeout | stateLimit => simp [projectReport, reason, BackendResult.raw, reportCode,
      MatchOrient.nfaCode, MatchOrient.emit]

def expected (inputs : Invocation) (r : Report) (used : Nat) : Execution :=
  ⟨projectReport inputs.subject used r, r, r.polls + 1⟩

def withTiming (inputs : Invocation) : Option Report → Except Fault Execution
  | none => .error .callFailed
  | some r => .ok (expected inputs r (clock inputs.samples r.polls))

/-- Explicit call laws for the three NFA boundaries. The collection,
iterator, duration and string operations use their executable models. -/
structure CallsAgree (calls : Methods) (g : Nfa) (slots : Nat) : Prop where
  start : calls.start g slots = RustNfaStep.startSubset g slots
  advance : ∀ ids ch, Canonical g.states.length ids →
    calls.advance g slots ids ch = RustNfaStep.step g slots ids ch
  accept : ∀ ids, Canonical g.states.length ids → calls.accept g ids = RustNfaSubset.accepting g ids

theorem linked_calls_agree (g : Nfa) (slots : Nat) :
    CallsAgree MatchRelA4Linked.methods g slots :=
  ⟨MatchRelA4Linked.linked_start g slots, fun ids ch _ =>
    MatchRelA4Linked.linked_advance g slots ids ch, MatchRelA4Linked.linked_accept g⟩

theorem deadline_poll_exact (d sample : Nat) :
    Compare.ge.test sample (asNanos d) = true ↔ d ≤ millis sample := by
  change (decide (d * 1000000 ≤ sample) = true) ↔ d ≤ sample / 1000000
  rw [decide_eq_true_eq, Nat.le_div_iff_mul_le (by decide : 0 < 1000000)]

private theorem loop_fits_next
    {p : Position} {ch : Scalar} {tail : List Scalar} {next : RustNfaMatch.Key}
    (fits : p.cursor + (ch :: tail).length < 2^64) :
    (RustNfaMatch.advance p next).cursor + tail.length < 2^64 := by
  simp only [RustNfaMatch.advance, List.length_cons] at *
  omega

theorem run_timed_loop_exact (calls : Methods) (inputs : Invocation)
    {resources : Resources} (wf : NfaWF resources inputs.graph)
    (room : inputs.graph.states.length ≤ inputs.slots)
    (agrees : CallsAgree calls inputs.graph inputs.slots)
    (word : List Scalar) (p : Position) (canonical : Canonical inputs.graph.states.length p.subset)
    (fits : p.cursor + word.length < 2^64) :
    runLoop pinnedWorker calls inputs word ⟨p, p.cursor, p.cursor⟩ =
      withTiming inputs (RustNfaMatch.loop inputs.graph inputs.slots inputs.cap inputs.deadlineMs
        (clock inputs.samples) word p) := by
  induction word generalizing p with
  | nil =>
    rw [runLoop, RustNfaMatch.loop, agrees.accept p.subset canonical]
    cases accepted : RustNfaSubset.accepting inputs.graph p.subset with
    | none => rfl
    | some answer =>
      cases answer <;> rfl
  | cons ch tail ih =>
    have overflowSafe : p.cursor + 1 < 2^64 := by
      simp only [List.length_cons] at fits
      omega
    have inc : checkedIncrement 18446744073709551616 p.cursor 1 = .ok (p.cursor + 1) :=
      checked_increment_exact overflowSafe
    have deadlineTest : asNanos inputs.deadlineMs ≤ nanos inputs.samples p.cursor ↔
        inputs.deadlineMs ≤ clock inputs.samples p.cursor := by
      simpa [Compare.test, clock] using deadline_poll_exact inputs.deadlineMs (nanos inputs.samples p.cursor)
    by_cases deadline : inputs.deadlineMs ≤ clock inputs.samples p.cursor
    · have timeout := deadlineTest.mpr deadline
      simp [runLoop, RustNfaMatch.loop, deadline, timeout, pinnedWorker, Compare.test,
        withTiming, RustNfaMatch.expired, expected, projectReport, emit, Layout.pack,
        TextValue.read, Counter.read, Pure.pure, Except.pure]
      rfl
    · have timely : ¬ asNanos inputs.deadlineMs ≤ nanos inputs.samples p.cursor :=
        fun late => deadline (deadlineTest.mp late)
      cases moved : RustNfaStep.step inputs.graph inputs.slots p.subset ch with
      | none =>
        simp [runLoop, RustNfaMatch.loop, pinnedWorker, timely, deadline, Compare.test, inc,
          agrees.advance p.subset ch canonical, moved, requireCall, withTiming, Bind.bind, Except.bind]
      | some next =>
        by_cases disallowed : next ∉ p.seen ∧ inputs.cap ≤ p.seen.card
        · simp [runLoop, RustNfaMatch.loop, pinnedWorker, timely, deadline, disallowed, Compare.test,
            inc, agrees.advance p.subset ch canonical, moved, requireCall, withTiming,
            RustNfaMatch.atLimit, expected, projectReport, emit, Layout.pack, TextValue.read,
            Counter.read, Bind.bind, Except.bind, Pure.pure, Except.pure]
          rfl
        · obtain ⟨_, actual, ran, sorted, _, _⟩ :=
            RustNfaStep.step_contract wf inputs.slots room p.subset ch canonical
          have nextCanonical : Canonical inputs.graph.states.length next :=
            (Option.some.inj (ran.symm.trans moved)) ▸ sorted
          have continues := ih (RustNfaMatch.advance p next) nextCanonical (loop_fits_next fits)
          simpa [runLoop, RustNfaMatch.loop, pinnedWorker, timely, deadline, disallowed, Compare.test,
            inc, agrees.advance p.subset ch canonical, moved, requireCall,
            RustNfaMatch.advance, Bind.bind, Except.bind] using continues

theorem execute_timed_exact (calls : Methods) (inputs : Invocation)
    {resources : Resources} (wf : NfaWF resources inputs.graph)
    (room : inputs.graph.states.length ≤ inputs.slots)
    (agrees : CallsAgree calls inputs.graph inputs.slots)
    (width : (sourceWord inputs.subject).length < 2^64) :
    execute pinnedWorker calls inputs =
      withTiming inputs (RustNfaMatch.run inputs.graph inputs.slots inputs.cap inputs.deadlineMs
        (clock inputs.samples) (sourceWord inputs.subject)) := by
  obtain ⟨ids, selected, canonical, _⟩ := RustNfaStep.startSubset_contract wf inputs.slots room
  simp only [execute, RustNfaMatch.run, agrees.start, selected, requireCall, Bind.bind, Except.bind,
    Option.bind_some]
  exact run_timed_loop_exact calls inputs wf room agrees (sourceWord inputs.subject)
    (RustNfaMatch.initial ids) canonical (by simpa [RustNfaMatch.initial] using width)

theorem execute_default_exact (inputs : Invocation) {resources : Resources}
    (wf : NfaWF resources inputs.graph) (room : inputs.graph.states.length ≤ inputs.slots)
    (width : (sourceWord inputs.subject).length < 2^64) :
    executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs =
      withTiming inputs (RustNfaMatch.run inputs.graph inputs.slots inputs.cap inputs.deadlineMs
        (clock inputs.samples) (sourceWord inputs.subject)) := by
  rw [execute_default_forwards pinned_default_forwards,
    execute_timed_exact MatchRelA4Linked.methods inputs wf room (linked_calls_agree _ _) width]

/-- Runtime decoding, including the source method's default dispatch. -/
def defaultRaw (inputs : Invocation) : Option MatchReport.RawResult :=
  (executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs).toOption.map
    (fun result => result.report.raw)

theorem default_raw_exact (inputs : Invocation) {resources : Resources}
    (wf : NfaWF resources inputs.graph) (room : inputs.graph.states.length ≤ inputs.slots)
    (width : (sourceWord inputs.subject).length < 2^64) :
    defaultRaw inputs =
      (RustNfaMatch.run inputs.graph inputs.slots inputs.cap inputs.deadlineMs
        (clock inputs.samples) (sourceWord inputs.subject)).map
          (fun r => MatchOrient.nfaRaw inputs.subject (clock inputs.samples r.polls) r) := by
  rw [defaultRaw, execute_default_exact inputs wf room width]
  cases RustNfaMatch.run inputs.graph inputs.slots inputs.cap inputs.deadlineMs
    (clock inputs.samples) (sourceWord inputs.subject) <;> simp [withTiming, expected, Except.toOption, project_raw]

theorem default_terminal_read (inputs : Invocation) {resources : Resources}
    (wf : NfaWF resources inputs.graph) (room : inputs.graph.states.length ≤ inputs.slots)
    (width : (sourceWord inputs.subject).length < 2^64)
    {out : Execution}
    (ran : executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs = .ok out) :
    out.elapsedReads = out.worker.polls + 1 ∧
      out.report.analysisMs = clock inputs.samples out.worker.polls := by
  rw [execute_default_exact inputs wf room width] at ran
  cases h : RustNfaMatch.run inputs.graph inputs.slots inputs.cap inputs.deadlineMs
    (clock inputs.samples) (sourceWord inputs.subject) with
  | none => simp [h, withTiming] at ran
  | some report =>
    simp only [h, withTiming, Except.ok.injEq] at ran
    subst out
    cases why : report.stop with
    | decided answer => cases answer <;> simp [expected, projectReport, why]
    | timeout | stateLimit => simp [expected, projectReport, why]


end RegexRel.MatchRelC3Timed
