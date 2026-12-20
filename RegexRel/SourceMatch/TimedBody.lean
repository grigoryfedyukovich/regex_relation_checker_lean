module

public import RegexRel.SourceMatch.TimedBlocks
public import RegexRel.SourceMatch.Subject

/-!
# Execution of the pinned timed worker

The source parameters are carried by `x`. Physical collection and graph
services stay abstract in this file. Each call uses the same arguments as
its MIR block. The word counter is represented by a natural with explicit
modular addition and an overflow flag. Immutable references are interpreted
as reads, moves as rebinding, and infallible drops erase the old owner.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open RustNfaMatch (Key Stop)
open MatchRelA4Matches (Methods)
open MatchRelC3Seen (Calls LiveRunning LiveExecution)
open MatchRelC3Timed (Invocation Fault BackendResult)
open MatchSource (nanos asNanos millis)

variable {T : Type}

/-- The offset has already advanced at bb12, even on the timeout path. -/
structure Output (T : Type) where
  live : LiveExecution T
  offset : Nat
  trace : List Action

def Output.prepend (a : Action) (out : Output T) : Output T :=
  {out with trace := a :: out.trace}

/-- bb13, bb35–46, bb49. The elapsed read precedes the acceptance call. -/
def eof (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) : Except Fault (Output T) :=
  let ns := nanos x.samples s.reads
  let analysis := millis ns
  match m.accept x.graph s.subset with
  | none => .error .callFailed
  | some answer =>
    let result : BackendResult :=
      if answer then
        ⟨.found, some x.subject, some "in_language", seen.len s.seen, s.generated, analysis, 0⟩
      else
        ⟨.exhausted, none, none, seen.len s.seen, s.generated, analysis, 0⟩
    .ok ⟨⟨result, s, .decided answer, s.reads + 1⟩, offset, [.done ns answer]⟩

/-- bb16–19 and bb27–30. The terminal read has a fresh index. A refused
successor is retained only as a diagnostic, never as the current subset. -/
def abortLoop (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (p : Nat) (refused : Option Key) : Output T :=
  let visited := seen.len s.seen
  let generated := s.generated
  let t := nanos x.samples s.reads
  let result : BackendResult :=
    ⟨if refused.isSome then .stateLimit else .timeout, none, none, visited, generated, millis t, 0⟩
  let reason := match refused with | none => Stop.timeout | some k => Stop.stateLimit k
  let action := match refused with | none => Action.timeout ch p t | some k => Action.limit ch k p t
  ⟨⟨result, s, reason, s.reads + 1⟩, offset, [action]⟩

def addOne (n : Nat) : Nat × Bool := ((n + 1) % 2^64, decide (2^64 ≤ n + 1))

theorem addOne_safe {n : Nat} (width : n + 1 < 2^64) : addOne n = (n + 1, false) := by
  unfold addOne
  rw [Nat.mod_eq_of_lt width, decide_eq_false (Nat.not_le_of_gt width)]

theorem addOne_aborts {n : Nat} (bad : 2^64 ≤ n + 1) : (addOne n).2 = true :=
  decide_eq_true bad

/-- bb23–34. The hit arm bypasses the length test and both clone and
insert. The continuation consumes the moved successor of bb34. -/
def retainKey (seen : Calls T) (x : Invocation) (offset : Nat) (s : LiveRunning T)
    (ch : Scalar) (p : Nat) (next : Key) (k : LiveRunning T → Except Fault (Output T)) :
    Except Fault (Output T) :=
  if seen.contains s.seen next then
    (k {s with subset := next, cursor := s.cursor + 1}).map
      (Output.prepend (.pass ch next false p))
  else if seen.len s.seen ≥ x.cap then
    .ok (abortLoop seen x offset s ch p (some next))
  else
    let owned := seen.cloneKey next
    let installed := (seen.insert s.seen owned).2
    (k {s with subset := next, seen := installed, cursor := s.cursor + 1}).map
      (Output.prepend (.pass ch next true p))

/-- bb12, bb14–15, bb20–22. The comparison acts on nanoseconds. -/
def attempt (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (k : LiveRunning T → Except Fault (Output T)) :
    Except Fault (Output T) :=
  let sample := nanos x.samples s.reads
  let polled := {s with reads := s.reads + 1}
  if sample ≥ asNanos x.deadlineMs then
    .ok (abortLoop seen x offset polled ch sample none)
  else
    let pair := addOne s.generated
    if pair.2 then .error .overflow
    else
      let charged := {polled with generated := pair.1}
      match m.advance x.graph x.slots s.subset ch with
      | none => .error .callFailed
      | some next => retainKey seen x offset charged ch sample next k

/-- bb9–10. Fuel counts iterator calls, including the final EOF call.
Neither a malformed iterator state nor exhausted fuel yields a verdict. -/
def drive (seen : Calls T) (m : Methods) (x : Invocation) :
    Nat → Nat → LiveRunning T → Except Fault (Output T)
  | 0, _, _ => .error .callFailed
  | fuel + 1, offset, s =>
    match Subject.read x.subject.toByteArray offset with
    | none => .error .callFailed
    | some none => eof seen m x offset s
    | some (some (ch, after)) =>
      attempt seen m x after s ch (drive seen m x fuel after)

/-- bb0–8. `x.samples.start` is the single Instant origin. The duration
conversion is pure. Both are shared by every call of `attempt`. -/
def run (seen : Calls T) (m : Methods) (x : Invocation) : Except Fault (Output T) :=
  match m.start x.graph x.slots with
  | none => .error .callFailed
  | some initial =>
    let empty := seen.new
    let owned := seen.cloneKey initial
    let table := (seen.insert empty owned).2
    drive seen m x (x.subject.length + 1) 0 ⟨initial, table, 0, 0, 0⟩

theorem late_before_add (seen : Calls T) (m : Methods) (x : Invocation)
    (offset : Nat) (s : LiveRunning T) (ch : Scalar) (k : LiveRunning T → Except Fault (Output T))
    (late : asNanos x.deadlineMs ≤ nanos x.samples s.reads) :
    attempt seen m x offset s ch k =
      .ok (abortLoop seen x offset {s with reads := s.reads + 1} ch (nanos x.samples s.reads) none) := by
  exact ite_eq_left late

theorem add_before_step (seen : Calls T) (m : Methods) (x : Invocation)
    (offset : Nat) (s : LiveRunning T) (ch : Scalar) (k : LiveRunning T → Except Fault (Output T))
    (timely : nanos x.samples s.reads < asNanos x.deadlineMs) (bad : 2^64 ≤ s.generated + 1) :
    attempt seen m x offset s ch k = .error .overflow := by
  simp only [attempt, ge_iff_le, ite_eq_right (Nat.not_le_of_gt timely), addOne_aborts bad, ite_true]

end RegexRel.SourceMatch.Timed
