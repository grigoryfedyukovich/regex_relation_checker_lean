module

public import RegexRel.SourceMatch.TimedTrace

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open MatchRelC3Seen (Calls Laws LiveRunning LiveExecution)
open MatchRelC3Timed (Invocation expected CallsAgree Fault)
open MatchRelA4Matches (Methods)
open MatchSource (nanos clock asNanos)
open RustNfaArena (Resources NfaWF)
open RustNfaMatch (Key Stop Position Report Trace finish expired atLimit advance)
open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)

variable {T : Type} {seen : Calls T} {x : Invocation} {p : Position} {m : Methods}

/-- At the loop header the three counts agree. After the poll the counts
can differ, and on a refusal the iterator has advanced past the position. -/
def header (p : Position) (table : T) : LiveRunning T :=
  ⟨p.subset, table, p.cursor, p.cursor, p.cursor⟩

theorem deadline {i : Nat} :
    asNanos x.deadlineMs ≤ nanos x.samples i ↔ x.deadlineMs ≤ clock x.samples i := by
  simpa [MatchRelC3Timed.Compare.test, clock] using
    MatchRelC3Timed.deadline_poll_exact x.deadlineMs (nanos x.samples i)

theorem eof_exact (laws : Laws seen) {table : T} (valid : laws.valid table)
    (rep : laws.project table = p.seen) {answer : Bool}
    (accept : m.accept x.graph p.subset = some answer) :
    ∃ out, eof seen m x (currentOffset x.subject p.cursor) (header p table) = .ok out ∧
      Correct laws x p.cursor (finish p answer) out := by
  unfold eof
  simp only [header, accept]
  refine ⟨_, rfl, valid, ?_, rfl, le_rfl, le_rfl, ?_, ?_, ?_, .done _ _⟩
  · rw [laws.lenExact table valid]
    cases answer <;> simp only [LiveExecution.project, rep] <;> rfl
  · simp [finish, Action.taken]
  · simp [finish, Action.stepped]
  · simp [finish, Action.reads, observed]

theorem timeout_exact (laws : Laws seen) {table : T} (valid : laws.valid table)
    (rep : laws.project table = p.seen) {ch : Scalar} {tail : List Scalar}
    (word : (sourceWord x.subject).drop p.cursor = ch :: tail)
    (late : x.deadlineMs ≤ clock x.samples p.cursor)
    (k : LiveRunning T → Except Fault (Output T)) :
    ∃ out, attempt seen m x (currentOffset x.subject (p.cursor+1)) (header p table) ch k = .ok out ∧
      Correct laws x p.cursor (expired p) out := by
  rw [late_before_add seen m x _ _ _ _ (deadline.mpr late)]
  refine ⟨_, rfl, valid, ?_, rfl, Nat.le_succ _, le_rfl, ?_, ?_, ?_, .timeout _ _ _⟩
  · simp only [abortLoop, header, laws.lenExact table valid, LiveExecution.project,
      rep]
    rfl
  · simp [expired, abortLoop, Action.taken, word]
  · simp [expired, abortLoop, Action.stepped]
  · simp [expired, abortLoop, header, Action.reads, observed]

def charged (p : Position) (table : T) : LiveRunning T :=
  ⟨p.subset, table, p.cursor, p.cursor + 1, p.cursor + 1⟩

theorem step_exact {ch : Scalar} {next : Key}
    (timely : clock x.samples p.cursor < x.deadlineMs)
    (width : p.cursor + 1 < 2^64)
    (step : m.advance x.graph x.slots p.subset ch = some next)
    (table : T) (k : LiveRunning T → Except Fault (Output T)) (offset : Nat) :
    attempt seen m x offset (header p table) ch k =
      retainKey seen x offset (charged p table) ch (nanos x.samples p.cursor) next k := by
  have early : ¬ asNanos x.deadlineMs ≤ nanos x.samples p.cursor :=
    fun late => Nat.not_le_of_gt timely (deadline.mp late)
  simp only [attempt, header, ge_iff_le, ite_eq_right early, addOne_safe width,
    Bool.false_eq_true, ite_false, step]
  rfl

theorem limit_exact (laws : Laws seen) {table : T} (valid : laws.valid table)
    (rep : laws.project table = p.seen) {ch : Scalar} {tail : List Scalar}
    (word : (sourceWord x.subject).drop p.cursor = ch :: tail)
    {next : Key} (fresh : next ∉ p.seen) (full : x.cap ≤ p.seen.card)
    (k : LiveRunning T → Except Fault (Output T)) :
    ∃ out, retainKey seen x (currentOffset x.subject (p.cursor+1)) (charged p table)
        ch (nanos x.samples p.cursor) next k = .ok out ∧
      Correct laws x p.cursor (atLimit p next) out := by
  have miss : seen.contains table next = false := by
    rw [laws.containsExact table valid, rep, decide_eq_false fresh]
  have denied : seen.len table ≥ x.cap := by rw [laws.lenExact table valid, rep]; exact full
  unfold charged retainKey
  simp only [miss, Bool.false_eq_true, ite_false]
  rw [ite_eq_left denied]
  refine ⟨_, rfl, valid, ?_, rfl, Nat.le_succ _, Nat.le_succ _, ?_, ?_, ?_, .limit _ _ _ _⟩
  · simp only [abortLoop, laws.lenExact table valid, LiveExecution.project,
      rep]
    rfl
  · simp [atLimit, abortLoop, Action.taken, word]
  · simp [atLimit, abortLoop, Action.stepped]
  · simp [atLimit, abortLoop, Action.reads, observed]

/-- The hit arm never checks capacity. A miss inserts a clone of _37
while _37 itself is moved into _7. -/
theorem pass_exact (laws : Laws seen) {table : T} (valid : laws.valid table)
    (rep : laws.project table = p.seen) (ch : Scalar) {next : Key}
    (room : next ∈ p.seen ∨ p.seen.card < x.cap)
    (k : LiveRunning T → Except Fault (Output T)) (offset : Nat) :
    ∃ table', laws.valid table' ∧ laws.project table' = (advance p next).seen ∧
      retainKey seen x offset (charged p table) ch (nanos x.samples p.cursor) next k =
        (k (header (advance p next) table')).map
          (Output.prepend (.pass ch next (decide (next ∉ p.seen)) (nanos x.samples p.cursor))) := by
  by_cases yes : next ∈ p.seen
  · refine ⟨table, valid, ?_, ?_⟩
    · rw [rep, advance, Finset.insert_eq_of_mem yes]
    · unfold charged retainKey
      simp only [laws.containsExact table valid, rep, decide_eq_true yes, ite_true,
        decide_eq_false (not_not.mpr yes)]
      rfl
  · have enough : p.seen.card < x.cap := room.resolve_left yes
    have put := laws.insertExact table valid next
    refine ⟨(seen.insert table next).2, put.1, ?_, ?_⟩
    · rw [put.2.1, rep]; rfl
    · unfold charged retainKey
      have small : ¬ seen.len table ≥ x.cap := by
        rw [laws.lenExact table valid, rep]
        exact Nat.not_le_of_gt enough
      simp only [laws.containsExact table valid, rep, decide_eq_false yes,
        Bool.false_eq_true, ite_false, ite_eq_right small, laws.cloneExact, decide_eq_true yes]
      rfl

/-- The iterator call consumes the next UTF-8 scalar before the poll.
The induction follows the independently specified worker's logical path. -/
theorem drive_exact (laws : Laws seen) {rs : Resources} (wf : NfaWF rs x.graph)
    (room : x.graph.states.length ≤ x.slots) (agree : CallsAgree m x.graph x.slots)
    {word : List Scalar} {r : Report}
    (trace : Trace x.graph x.slots x.cap x.deadlineMs (clock x.samples) word p r)
    (canonical : RustNfaSubset.Canonical x.graph.states.length p.subset)
    (suffix : (sourceWord x.subject).drop p.cursor = word)
    (width : p.cursor + word.length < 2^64)
    {table : T} (valid : laws.valid table) (rep : laws.project table = p.seen) :
    ∃ out, drive seen m x (word.length + 1) (currentOffset x.subject p.cursor) (header p table) =
      .ok out ∧ Correct laws x p.cursor r out := by
  induction trace generalizing table with
  | @finish p b accepted =>
    rw [drive, Subject.read_nil suffix]
    exact eof_exact laws valid rep ((agree.accept _ canonical).trans accepted)
  | @timeout p ch tail late =>
    rw [drive, Subject.read_cons suffix]
    exact timeout_exact laws valid rep suffix late _
  | @limit p ch tail next early moved fresh full =>
    have inc : p.cursor + 1 < 2^64 := by simp only [List.length_cons] at width; omega
    rw [drive, Subject.read_cons suffix]
    simp only
    rw [step_exact early inc ((agree.advance _ _ canonical).trans moved)]
    exact limit_exact laws valid rep suffix fresh full _
  | @take p ch tail next r early moved allowed rest ih =>
    have inc : p.cursor + 1 < 2^64 := by simp only [List.length_cons] at width; omega
    have fits : (advance p next).cursor + tail.length < 2^64 := by
      simp only [List.length_cons, advance] at *
      omega
    have more : (sourceWord x.subject).drop (advance p next).cursor = tail := by
      change (sourceWord x.subject).drop (p.cursor + 1) = _
      rw [← List.drop_drop, suffix]
      rfl
    obtain ⟨ids, ran, ordered, _⟩ := RustNfaStep.step_semantic wf x.slots room p.subset ch canonical
    obtain rfl := Option.some.inj (ran.symm.trans moved)
    let after := currentOffset x.subject (p.cursor + 1)
    obtain ⟨updated, safe, proj, path⟩ := pass_exact laws valid rep ch allowed
      (drive seen m x (tail.length+1) after) after
    obtain ⟨out, ok, corr⟩ := ih ordered more fits safe proj
    have continued : drive seen m x (tail.length+1) after (header (advance p ids) updated) =
        .ok out := ok
    rw [drive, Subject.read_cons suffix]
    simp only
    rw [step_exact early inc ((agree.advance _ _ canonical).trans moved)]
    change ∃ out', retainKey seen x after (charged p table) ch (nanos x.samples p.cursor) ids
      (drive seen m x (tail.length+1) after) = .ok out' ∧ Correct laws x p.cursor r out'
    rw [path, continued]
    exact ⟨_, rfl, Correct.pass suffix ids _ corr⟩

end RegexRel.SourceMatch.Timed
