module

public import RegexRel.SourceMatch.Clock
public import RegexRel.SourceMatch.Seen
public import RegexRel.SourceMatch.Timed

/-!
# Service facts for an execution of the timed body

The worker trace determines the actual prefix of polls. Replaying just
those polls fixes its stop reason, key set, position and charges. A further
terminal read fixes the duration field.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchSource (Samples asNanos clock nanos)
open MatchRelC3Timed (Invocation expected)
open RustNfaMatch (Report)
open RustPublicParsedMatch (sourceWord)

def Clock.Reads.events {n : Nat} (reads : Clock.Reads n) : List Timed.Read :=
  (List.range n).map (fun i => .poll (reads.sample i - reads.start)) ++
    [.terminal (reads.terminal - reads.start)]

theorem Clock.Reads.trace_eq {n : Nat} {reads : Clock.Reads n} {x : Invocation}
    (agrees : reads.Agrees x.samples) :
    Timed.observed x 0 n = reads.events := by
  simp only [Timed.observed, Nat.sub_zero, List.range_eq_range', events, nanos,
    MatchSource.elapsed, agrees.1, agrees.2.2]
  refine congrArg (· ++ _) (List.map_congr_left ?_)
  intro i mem
  have inside : i < n := by
    rw [← List.range_eq_range'] at mem
    exact List.mem_range.mp mem
  have same : x.samples.stamps i = reads.polls ⟨i, inside⟩ := agrees.2.1 ⟨i, inside⟩
  rw [same, sample, dite_eq_left inside]

structure SeenClock (x : Invocation) (hash : Seen.Hash) (r : Report)
    (out : Timed.Output Seen.Table) : Prop where
  valid : Seen.Valid hash out.live.state.seen
  installed : Seen.project out.live.state.seen = r.position.seen
  exactLen : out.live.state.seen.rows.length = r.position.seen.card
  capacity : out.live.state.seen.capacity ≤ max 4 (2 * (x.subject.length + 1))
  visited : (UInt64.ofNat out.live.report.visitedStates).toNat = r.position.seen.card
  generated : (UInt64.ofNat out.live.report.generatedTransitions).toNat = r.transitions
  elapsed : (BitVec.ofNat 128 out.live.report.analysisMs).toNat = clock x.samples r.polls
  reads : out.live.elapsedReads = r.polls + 1
  finite : ∃ tape : Clock.Reads r.polls, tape.Agrees x.samples ∧
    out.trace.flatMap Timed.Action.reads = tape.events ∧
    (∀ i : Fin r.polls, Clock.late (tape.polls i - tape.start) x.deadlineMs = false ↔
      tape.polls i < tape.start + asNanos x.deadlineMs) ∧
    Clock.reportMs (Clock.splitNs (tape.terminal - tape.start)) = out.live.report.analysisMs ∧
    ∀ s : Samples, tape.Agrees s →
      RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock s) (sourceWord x.subject) = some r ∧
      clock s r.polls = out.live.report.analysisMs

private theorem raw_bounds {x : Invocation} {r : Report}
    (ran : RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) = some r) :
    r.position.seen.card ≤ x.subject.length + 1 ∧ r.transitions ≤ x.subject.length := by
  obtain ⟨start, _, trace⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨cursor, _, count, _, stop⟩ :=
    RustNfaMatch.trace_resource_contract ((RustNfaMatch.loop_trace ..).mp trace)
  simp only [RustNfaMatch.initial, Nat.zero_add, Nat.sub_zero, Finset.card_singleton] at cursor count stop
  rw [← MatchSubjectIdentity.source_length]
  cases e : r.stop <;> rw [e] at stop <;> omega

theorem seen_clock_invariants {x : Invocation} {hash : Seen.Hash} {r : Report}
    {out : Timed.Output Seen.Table}
    (ran : RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) = some r)
    (correct : Timed.Correct (Seen.laws hash) x 0 r out)
    (addressable : x.subject.utf8ByteSize < 2^63) (deadline : x.deadlineMs < 2^64)
    (duration : nanos x.samples r.polls < 2^64 * 1000000000) :
    SeenClock x hash r out := by
  have valid : Seen.Valid hash out.live.state.seen := correct.valid
  have installed : Seen.project out.live.state.seen = r.position.seen :=
    congrArg (fun z => z.worker.position.seen) correct.project
  have len : out.live.state.seen.rows.length = r.position.seen.card :=
    ((Seen.laws hash).lenExact _ correct.valid).trans (congrArg Finset.card installed)
  have fields := MatchRelC3Timed.expected_worker_fields x r (clock x.samples r.polls)
  have packed : out.live.report = (expected x r (clock x.samples r.polls)).report :=
    congrArg (fun z => z.report) correct.project
  have reads : out.live.elapsedReads = r.polls + 1 :=
    congrArg (fun z => z.elapsedReads) correct.project
  have elapsed : out.live.report.analysisMs = clock x.samples r.polls :=
    (congrArg (fun z => z.analysisMs) packed).trans fields.2.2.1
  obtain ⟨keys, steps⟩ := raw_bounds ran
  have size : x.subject.length ≤ x.subject.utf8ByteSize :=
    (MatchSubjectIdentity.source_length _).symm.le.trans (MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject)
  have cap := valid.2.2
  let tape := Clock.record x.samples r.polls duration
  have agrees : tape.Agrees x.samples := Clock.record_agrees _ _ _
  have terminal := Clock.Reads.terminal_exact agrees
  refine ⟨valid, installed, len, by omega, ?_, ?_, ?_, reads,
    tape, agrees, correct.reads.trans (Clock.Reads.trace_eq agrees),
    fun i => (Clock.Reads.poll_exact agrees i deadline).2.2.2,
    terminal.2.1.trans elapsed.symm, ?_⟩
  · rw [packed, fields.1, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)]
  · rw [packed, fields.2.1, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)]
  · rw [elapsed, ← terminal.2.1, terminal.2.2]
  · intro s same
    obtain ⟨result, eq⟩ := Clock.compatible_extension ran agrees same
    exact ⟨result, eq.trans elapsed.symm⟩

/-- Build the service certificate without a run or report premise. There
is space for every counted transition, including a refused successor. -/
theorem service_execution (hash : Seen.Hash) (m : MatchRelA4Matches.Methods)
    (x : Invocation) {rs : RustNfaArena.Resources}
    (wf : RustNfaArena.NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : MatchRelC3Timed.CallsAgree m x.graph x.slots)
    (addressable : x.subject.utf8ByteSize < 2^63) (deadline : x.deadlineMs < 2^64)
    (duration : ∀ i ≤ x.subject.length, nanos x.samples i < 2^64 * 1000000000) :
    ∃ r out, RustNfaMatch.run x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) = some r ∧
      Timed.run (Seen.calls hash) m x = .ok out ∧
      Timed.Correct (Seen.laws hash) x 0 r out ∧ SeenClock x hash r out := by
  have width : (sourceWord x.subject).length < 2^64 :=
    (MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject).trans_lt
      (addressable.trans (by decide))
  obtain ⟨r, out, ran, body, correct⟩ :=
    Timed.run_total (Seen.calls hash) (Seen.laws hash) m x wf room agree width
  have count := (RustNfaMatch.match_input_contract wf room ran).2.2.2.1
  rw [MatchSubjectIdentity.source_length] at count
  exact ⟨r, out, ran, body, correct,
    seen_clock_invariants ran correct addressable deadline (duration _ count)⟩

namespace ServiceExample

/-- The first read is timely by one nanosecond, followed by a tie. -/
def tape : Clock.Reads 2 where
  start := 37
  polls := fun i => 1000036 + i.val
  terminal := 3000037
  afterStart := by intro i; omega
  ordered := by intro i j h; exact Nat.add_le_add_left h _
  finalAfter := by intro i; omega
  finalStart := by decide
  duration := by decide

def hash : Seen.Hash := fun _ => 0

def input : Invocation := ⟨RustNfaMatch.Controls.one, 1, 2, 1, "xy", tape.schedule⟩

theorem witness (m : MatchRelA4Matches.Methods)
    (agree : MatchRelC3Timed.CallsAgree m input.graph input.slots) :
    ∃ r out, Timed.run (Seen.calls hash) m input = .ok out ∧ SeenClock input hash r out ∧
      r.stop = .timeout ∧ r.polls = 2 ∧ r.transitions = 1 ∧
      out.live.state.seen.rows.length = 2 ∧ out.live.report.analysisMs = 3 ∧
      out.trace.flatMap Timed.Action.reads = [.poll 999999, .poll 1000000, .terminal 3000000] := by
  have wf : RustNfaArena.NfaWF ⟨1, 1, 1⟩ input.graph :=
    (RustNfaArena.checkNfa_iff ..).mp (by decide +kernel)
  have duration : ∀ i ≤ input.subject.length,
      nanos input.samples i < 2^64 * 1000000000 := by
    intro i hi
    change i ≤ 2 at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨r, out, ran, body, correct, proven⟩ :=
    service_execution hash m input wf (by decide) agree (by decide) (by decide) duration
  have observed :
      (RustNfaMatch.run input.graph input.slots input.cap input.deadlineMs
        (clock input.samples) (sourceWord input.subject)).map
        (fun z => (z.stop, z.polls, z.transitions, z.position.seen.card)) =
        some (.timeout, 2, 1, 2) := by decide +kernel
  rw [ran, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at observed
  obtain ⟨stop, polls, steps, keys⟩ := observed
  refine ⟨r, out, body, proven, stop, polls, steps, proven.exactLen.trans keys, ?_, ?_⟩
  · rw [correct.observations.1,
      show (MatchRelC3Timed.projectReport input.subject (clock input.samples r.polls) r).analysisMs =
        clock input.samples r.polls from
        (MatchRelC3Timed.expected_worker_fields input r _).2.2.1, polls]
    decide +kernel
  · rw [correct.reads, polls]
    decide +kernel

end ServiceExample

end RegexRel.SourceMatch
