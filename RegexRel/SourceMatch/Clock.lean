module

public import RegexRel.MatchRelC3TimedControls
public import RegexRel.MatchRelB1Duration

/-!
# Typed duration observations for the timed NFA

An elapsed read is modeled by the difference of two ordered timestamps.
The terminal read is a distinct event, even if its timestamp equals a poll.
A finite event record can be extended to a schedule. Agreement only up to
the last real poll suffices for the worker result.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Clock

open MatchSource (Samples asNanos clock elapsed millis nanos)
open MatchRelC3Timed (Invocation CallsAgree pinnedWorker expected)
open RustNfaMatch (Report Trace run)
open RustPublicParsedMatch (sourceWord)

abbrev Parts := UInt64 × UInt32

def splitNs (ns : Nat) : Parts :=
  (UInt64.ofNat (ns / 1000000000), UInt32.ofNat (ns % 1000000000))

def total (p : Parts) : Nat := p.1.toNat * 1000000000 + p.2.toNat

def reportMs (p : Parts) : Nat := p.1.toNat * 1000 + p.2.toNat / 1000000

def reached (p limit : Parts) : Bool :=
  decide (limit.1.toNat < p.1.toNat ∨
    (p.1.toNat = limit.1.toNat ∧ limit.2.toNat ≤ p.2.toNat))

theorem split_exact {ns : Nat} (bound : ns < 2^64 * 1000000000) :
    total (splitNs ns) = ns ∧ (splitNs ns).2.toNat < 1000000000 ∧
    reportMs (splitNs ns) = millis ns ∧ reportMs (splitNs ns) < 2^128 := by
  have secs : ns / 1000000000 < 2^64 := by omega
  have sub : ns % 1000000000 < 2^32 := by omega
  simp only [splitNs, total, reportMs, millis, UInt64.toNat_ofNat_of_lt' secs,
    UInt32.toNat_ofNat_of_lt' sub]
  omega

theorem deadline_exact {d : Nat} (width : d < 2^64) :
    let p := MatchRelB1.durationParts (UInt64.ofNat d)
    total p = asNanos d ∧ p.2.toNat < 1000000000 := by
  by_cases zero : d = 0
  · subst d
    decide
  · have h := MatchRelB1.deadline_duration d (Nat.pos_of_ne_zero zero) width
    exact ⟨h.2.2.2.2.1, h.2.2.2.1⟩

theorem reached_exact {p limit : Parts}
    (norm : p.2.toNat < 1000000000) (normD : limit.2.toNat < 1000000000) :
    reached p limit = true ↔ total limit ≤ total p := by
  rw [reached, decide_eq_true_eq, total, total]
  omega

def late (ns d : Nat) : Bool :=
  reached (splitNs ns) (MatchRelB1.durationParts (UInt64.ofNat d))

theorem late_exact {ns d : Nat} (bound : ns < 2^64 * 1000000000)
    (width : d < 2^64) :
    late ns d = pinnedWorker.deadlineTest.test ns (asNanos d) ∧
    (late ns d = false ↔ ns < asNanos d) := by
  obtain ⟨a, b, _⟩ := split_exact bound
  obtain ⟨c, f⟩ := deadline_exact width
  have iffLate : late ns d = true ↔ asNanos d ≤ ns := by
    rw [late, reached_exact b f, a, c]
  have same : late ns d = decide (asNanos d ≤ ns) :=
    Bool.eq_iff_iff.mpr (by rw [iffLate, decide_eq_true_eq])
  exact ⟨same, by rw [same, decide_eq_false_iff_not, not_le]⟩

/-- Only timestamps indexed by the finite poll prefix and the terminal
measurement are supplied by the service. Monotonicity allows ties. -/
structure Reads (n : Nat) where
  start : Nat
  polls : Fin n → Nat
  terminal : Nat
  afterStart : ∀ i, start ≤ polls i
  ordered : ∀ ⦃i j⦄, i ≤ j → polls i ≤ polls j
  finalAfter : ∀ i, polls i ≤ terminal
  finalStart : start ≤ terminal
  duration : terminal - start < 2^64 * 1000000000

variable {n : Nat}

def Reads.sample (r : Reads n) (i : Nat) : Nat :=
  if h : i < n then r.polls ⟨i, h⟩ else r.terminal

def Reads.schedule (r : Reads n) : Samples where
  start := r.start
  stamps := r.sample
  ordered := by
    intro i j h
    by_cases hj : j < n
    · simp only [Reads.sample, dite_eq_left hj, dite_eq_left (h.trans_lt hj)]
      exact r.ordered h
    · rw [Reads.sample, Reads.sample, dite_eq_right hj]
      split
      · exact r.finalAfter _
      · exact Nat.le_refl _
  afterStart := by
    intro i
    rw [Reads.sample]
    split
    · exact r.afterStart _
    · exact r.finalStart

def Reads.Agrees (r : Reads n) (s : Samples) : Prop :=
  s.start = r.start ∧ (∀ i : Fin n, s.stamps i.val = r.polls i) ∧ s.stamps n = r.terminal

theorem Reads.construct (r : Reads n) : r.Agrees r.schedule := by
  refine ⟨rfl, fun i => ?_, ?_⟩
  · simp [Reads.schedule, Reads.sample, i.isLt]
  · simp [Reads.schedule, Reads.sample]

def record (s : Samples) (n : Nat) (fits : nanos s n < 2^64 * 1000000000) : Reads n where
  start := s.start
  polls := fun i => s.stamps i.val
  terminal := s.stamps n
  ordered := fun _ _ h => s.ordered h
  afterStart := fun i => s.afterStart i.val
  finalAfter := fun i => s.ordered (Nat.le_of_lt i.isLt)
  finalStart := s.afterStart n
  duration := fits

theorem record_agrees (s : Samples) (n : Nat) (fits : nanos s n < 2^64 * 1000000000) :
    (record s n fits).Agrees s :=
  ⟨rfl, fun _ => rfl, rfl⟩

theorem Reads.poll_exact {r : Reads n} {s : Samples} (agrees : r.Agrees s) (i : Fin n)
    {d : Nat} (width : d < 2^64) :
    let dt := r.polls i - r.start
    dt = nanos s i.val ∧ dt < 2^64 * 1000000000 ∧
      late dt d = pinnedWorker.deadlineTest.test (nanos s i.val) (asNanos d) ∧
      (late dt d = false ↔ r.polls i < r.start + asNanos d) := by
  have bound := (Nat.sub_le_sub_right (r.finalAfter i) r.start).trans_lt r.duration
  have start := r.afterStart i
  obtain ⟨same, timely⟩ := late_exact bound width
  dsimp only [nanos, elapsed]
  rw [agrees.1, agrees.2.1 i]
  exact ⟨rfl, bound, same, by rw [timely]; omega⟩

theorem Reads.terminal_exact {r : Reads n} {s : Samples} (agrees : r.Agrees s) :
    let duration := splitNs (r.terminal - r.start)
    total duration = nanos s n ∧ reportMs duration = clock s n ∧
    (BitVec.ofNat 128 (reportMs duration)).toNat = reportMs duration := by
  obtain ⟨h, _, report, bound⟩ := split_exact r.duration
  dsimp only [clock, nanos, elapsed]
  rw [agrees.1, agrees.2.2]
  exact ⟨h, report, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]⟩

theorem trace_lower {g slots cap d clk w p r} (trace : Trace g slots cap d clk w p r) :
    p.cursor ≤ r.polls := by
  induction trace with
  | finish => exact Nat.le_refl _
  | timeout | limit => exact Nat.le_succ _
  | take _ _ _ _ ih => exact (Nat.le_succ _).trans ih

/-- None of the unread suffix, including the instant measured for final
reporting, can affect a poll-based stop, key set or transition count. -/
theorem trace_extension {g slots cap d clk w p r} (trace : Trace g slots cap d clk w p r)
    {other : Nat → Nat} (same : ∀ i < r.polls, clk i = other i) :
    Trace g slots cap d other w p r := by
  induction trace with
  | finish accepted => exact .finish accepted
  | @timeout pos _ _ expired =>
    exact .timeout (by rw [← same pos.cursor (Nat.lt_succ_self _)]; exact expired)
  | @limit pos _ _ _ early moved fresh full =>
    exact .limit (by rw [← same pos.cursor (Nat.lt_succ_self _)]; exact early) moved fresh full
  | @take pos _ _ _ _ early moved room tail ih =>
    refine .take ?_ moved room (ih same)
    rw [← same pos.cursor (trace_lower tail)]
    exact early

theorem run_extension {g slots cap d w r} {s t : Samples}
    (ran : run g slots cap d (clock s) w = some r)
    (same : ∀ i < r.polls, nanos s i = nanos t i) :
    run g slots cap d (clock t) w = some r := by
  obtain ⟨start, first, more⟩ := Option.bind_eq_some_iff.mp ran
  refine Option.bind_eq_some_iff.mpr ⟨start, first, (RustNfaMatch.loop_trace ..).mpr ?_⟩
  exact trace_extension ((RustNfaMatch.loop_trace ..).mp more)
    (fun i h => congrArg millis (same i h))

theorem compatible_extension {g slots cap d w r} {s t : Samples} {events : Reads r.polls}
    (ran : run g slots cap d (clock s) w = some r)
    (left : events.Agrees s) (right : events.Agrees t) :
    run g slots cap d (clock t) w = some r ∧
    clock t r.polls = clock s r.polls := by
  refine ⟨run_extension ran ?_, ?_⟩
  · intro i hi
    have eq1 : s.stamps i = events.polls ⟨i, hi⟩ := left.2.1 ⟨i, hi⟩
    have eq2 : t.stamps i = events.polls ⟨i, hi⟩ := right.2.1 ⟨i, hi⟩
    rw [nanos, nanos, eq1, eq2, right.1, left.1]
  · rw [clock, clock, nanos, nanos, left.2.2, right.2.2, left.1, right.1]

/-- A finite tape, replayed by the timed image, permits any monotone
continuation beyond the final measurement. The input need not be consumed. -/
theorem replay {x : Invocation} {m : MatchRelA4Matches.Methods} {rs : RustNfaArena.Resources}
    (wf : RustNfaArena.NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : CallsAgree m x.graph x.slots) (width : (sourceWord x.subject).length < 2^64)
    {r : Report} (ran : run x.graph x.slots x.cap x.deadlineMs (clock x.samples)
      (sourceWord x.subject) = some r) {events : Reads r.polls}
    (left : events.Agrees x.samples) {s : Samples} (right : events.Agrees s) :
    MatchRelC3Timed.execute pinnedWorker m {x with samples := s} =
      .ok (expected x r (reportMs (splitNs (events.terminal - events.start)))) := by
  obtain ⟨same, _⟩ := compatible_extension ran left right
  have result := MatchRelC3Timed.execute_timed_exact m {x with samples := s} wf room agree width
  dsimp only at result
  rw [result, same, (Reads.terminal_exact right).2.1]
  rfl

theorem strict_boundary_control :
    late 999999 1 = false ∧ late 1000000 1 = true ∧
    late 999999999 1000 = false ∧ late 1000000000 1000 = true ∧
    late 0 0 = true ∧ reportMs (splitNs 1999999) = 1 := by
  decide +kernel

theorem no_poll_control :
    ∃ r : Reads 0, r.Agrees r.schedule ∧ nanos r.schedule 0 = 1234567 ∧
      clock r.schedule 0 = 1 := by
  let r : Reads 0 := ⟨10, Fin.elim0, 1234577,
    (fun i => Fin.elim0 i), fun i => Fin.elim0 i, fun i => Fin.elim0 i, by decide, by decide⟩
  exact ⟨r, r.construct, rfl, by change 1234567 / 1000000 = 1; decide⟩

end RegexRel.SourceMatch.Clock
