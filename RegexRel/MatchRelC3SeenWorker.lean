module

public import RegexRel.MatchRelC3Seen

@[expose] public section
namespace RegexRel.MatchRelC3Seen

open RustNfaMatch (Key Position Stop)
open RustPublicParsedMatch (sourceWord)
open MatchSource (asNanos nanos)
open MatchRelC3Timed (Program Layout DefaultEntry Invocation Running Execution
  BackendResult Fault checkedIncrement requireCall runLoop pinnedWorker pinnedDefault defaultRaw)

/-- The physical hit takes the continuation without testing the cap or
    changing the collection. A miss compares the old physical length. -/
def retain {T : Type} (calls : Calls T) (code : Program) (cap : Nat) (s : T) (key : Key) : Option T :=
  if calls.contains s key then some s
  else if code.capacityTest.test (calls.len s) cap = code.refusesWhen then none
  else some (calls.insert s (calls.cloneKey key)).2

theorem retain_exact {T : Type} (calls : Calls T) (laws : Laws calls) (code : Program) (cap : Nat)
    (s : T) (valid : laws.valid s) (key : Key) :
    match retain calls code cap s key with
    | none => key ∉ laws.project s ∧ code.capacityTest.test (laws.project s).card cap = code.refusesWhen
    | some next =>
      (¬ (key ∉ laws.project s ∧ code.capacityTest.test (laws.project s).card cap = code.refusesWhen)) ∧
      laws.valid next ∧ laws.project next = insert key (laws.project s) := by
  unfold retain
  rw [laws.containsExact s valid key, laws.lenExact s valid, laws.cloneExact]
  by_cases hit : key ∈ laws.project s
  · simp [hit, valid, Finset.insert_eq_of_mem hit]
  · by_cases full : code.capacityTest.test (laws.project s).card cap = code.refusesWhen
    · simp [hit, full]
    · have inserted := laws.insertExact s valid key
      simpa [hit, full] using (And.intro inserted.1 inserted.2.1)

structure LiveRunning (T : Type) where
  subset : Key
  seen : T
  cursor : Nat
  generated : Nat
  reads : Nat

abbrev LiveRunning.project {T : Type} {seenCalls : Calls T} (laws : Laws seenCalls) (s : LiveRunning T) : Running :=
  ⟨⟨s.subset, laws.project s.seen, s.cursor⟩, s.generated, s.reads⟩

structure LiveExecution (T : Type) where
  report : BackendResult
  state : LiveRunning T
  stop : Stop
  elapsedReads : Nat

def LiveExecution.project {T : Type} {seenCalls : Calls T} (laws : Laws seenCalls) (out : LiveExecution T) : Execution :=
  let s := out.state.project laws
  ⟨out.report, ⟨out.stop, s.position, s.reads, s.generated⟩, out.elapsedReads⟩

def emitLive {T : Type} (seenCalls : Calls T) (code : Program) (layout : Layout)
    (inputs : Invocation) (s : LiveRunning T) (stop : Stop) (duration : Nat) : LiveExecution T :=
  ⟨layout.pack code.relation inputs.subject (seenCalls.len s.seen) s.generated duration,
    s, stop, s.reads + 1⟩

theorem emit_live_exact {T : Type} (seenCalls : Calls T) (laws : Laws seenCalls)
    (code : Program) (layout : Layout) (inputs : Invocation)
    (s : LiveRunning T) (valid : laws.valid s.seen) (stop : Stop) (duration : Nat) :
    (emitLive seenCalls code layout inputs s stop duration).project laws =
      MatchRelC3Timed.emit code layout inputs (s.project laws) stop duration := by
  simp only [emitLive, LiveExecution.project, MatchRelC3Timed.emit, laws.lenExact _ valid]

def walk {T : Type} (seen : Calls T) (code : Program) (calls : MatchRelA4Matches.Methods)
    (inputs : Invocation) : List Scalar → LiveRunning T → Except Fault (LiveExecution T)
  | [], s => do
    let duration := nanos inputs.samples s.reads
    let answer ← requireCall (calls.accept inputs.graph s.subset)
    let layout := if answer = code.findsWhen then code.found else code.exhausted
    return emitLive seen code layout inputs s (.decided answer) duration
  | ch :: tail, s => do
    let sampled := nanos inputs.samples s.reads
    let polled := {s with reads := s.reads + 1}
    if code.deadlineTest.test sampled (asNanos inputs.deadlineMs) = code.expiresWhen then
      return emitLive seen code code.timeout inputs polled .timeout (nanos inputs.samples polled.reads)
    else
      let generated ← checkedIncrement (2^64) s.generated code.increment
      let next ← requireCall (calls.advance inputs.graph inputs.slots s.subset ch)
      let charged := {polled with generated}
      match retain seen code inputs.cap s.seen next with
      | none =>
        return emitLive seen code code.limit inputs charged (.stateLimit next)
          (nanos inputs.samples charged.reads)
      | some newSeen =>
        walk seen code calls inputs tail {charged with subset := next, seen := newSeen, cursor := s.cursor + 1}

theorem walk_exact {T : Type} (seen : Calls T) (laws : Laws seen)
    (code : Program) (calls : MatchRelA4Matches.Methods) (inputs : Invocation)
    (word : List Scalar) (s : LiveRunning T) (valid : laws.valid s.seen) :
    (walk seen code calls inputs word s).map (LiveExecution.project laws) =
      runLoop code calls inputs word (s.project laws) ∧
    ∀ out, walk seen code calls inputs word s = .ok out → laws.valid out.state.seen := by
  induction word generalizing s with
  | nil =>
    rw [walk, runLoop]
    cases selected : calls.accept inputs.graph s.subset with
    | none => simp [requireCall, bind, Except.bind, Except.map]
    | some answer =>
      simp only [LiveRunning.project, requireCall, bind, Except.bind, Pure.pure, Except.pure,
        Except.map, Except.ok.injEq]
      exact ⟨emit_live_exact seen laws code _ inputs s valid _ _, fun out same =>
        (congrArg (fun x => x.state.seen) same) ▸ valid⟩
  | cons ch tail ih =>
    let polled := {s with reads := s.reads + 1}
    by_cases late : code.deadlineTest.test (nanos inputs.samples s.reads) (asNanos inputs.deadlineMs) =
        code.expiresWhen
    · simp only [walk, runLoop, late, ite_true, Pure.pure, Except.pure,
        Except.map, Except.ok.injEq]
      exact ⟨emit_live_exact seen laws code _ inputs polled valid _ _, fun out same =>
        (congrArg (fun x => x.state.seen) same) ▸ valid⟩
    · by_cases overflow : 2^64 ≤ s.generated + code.increment
      · have inc : checkedIncrement 18446744073709551616 s.generated code.increment = .error .overflow :=
          MatchRelC3Timed.checked_increment_aborts overflow
        simp [walk, runLoop, late, inc, bind, Except.bind, Except.map]
      · have inc : checkedIncrement 18446744073709551616 s.generated code.increment =
            .ok (s.generated + code.increment) :=
          MatchRelC3Timed.checked_increment_exact (Nat.lt_of_not_ge overflow)
        cases step : calls.advance inputs.graph inputs.slots s.subset ch with
        | none =>
          simp [walk, runLoop, late, inc, step, requireCall, bind, Except.bind, Except.map]
        | some next =>
          let charged := {polled with generated := s.generated + code.increment}
          have incNative : checkedIncrement (2^64) s.generated code.increment =
              .ok (s.generated + code.increment) := inc
          have retained := retain_exact seen laws code inputs.cap s.seen valid next
          cases changeSeen : retain seen code inputs.cap s.seen next with
          | none =>
            rw [changeSeen] at retained
            have exhausted : next ∉ laws.project s.seen ∧
                code.capacityTest.test (laws.project s.seen).card inputs.cap = code.refusesWhen := retained
            simp only [walk, runLoop, late, ite_false, incNative, step, requireCall,
              bind, Except.bind, changeSeen, Pure.pure, Except.pure, Except.map]
            rw [ite_eq_left exhausted, Except.ok.injEq]
            exact ⟨emit_live_exact seen laws code _ inputs charged valid _ _, fun out same =>
              (congrArg (fun x => x.state.seen) (Except.ok.inj same)) ▸ valid⟩
          | some nextSeen =>
            rw [changeSeen] at retained
            let nextState := {charged with subset := next, seen := nextSeen, cursor := s.cursor + 1}
            have continued := ih nextState retained.2.1
            have affordable : ¬ (next ∉ laws.project s.seen ∧
                code.capacityTest.test (laws.project s.seen).card inputs.cap = code.refusesWhen) := retained.1
            simp only [walk, runLoop, late, ite_false, incNative, step, requireCall,
              bind, Except.bind, changeSeen]
            rw [ite_eq_right affordable]
            simpa only [LiveRunning.project, RustNfaMatch.advance, nextState, charged, polled, retained.2.2]
              using continued

def execute {T : Type} (seen : Calls T) (entry : DefaultEntry) (code : Program)
    (calls : MatchRelA4Matches.Methods) (inputs : Invocation) : Except Fault (LiveExecution T) := do
  if entry.forwards then
    let initial ← requireCall (calls.start inputs.graph inputs.slots)
    walk seen code calls inputs (sourceWord inputs.subject) ⟨initial, seed seen initial, 0, 0, 0⟩
  else .error .unsupportedEntry

theorem execute_exact {T : Type} (seen : Calls T) (laws : Laws seen) (entry : DefaultEntry) (code : Program)
    (calls : MatchRelA4Matches.Methods) (inputs : Invocation) :
    (execute seen entry code calls inputs).map (LiveExecution.project laws) =
      MatchRelC3Timed.executeDefault entry code calls inputs ∧
    ∀ out, execute seen entry code calls inputs = .ok out → laws.valid out.state.seen := by
  unfold execute MatchRelC3Timed.executeDefault MatchRelC3Timed.execute
  by_cases forwards : entry.forwards = true
  · simp only [forwards, ite_true]
    cases ran : calls.start inputs.graph inputs.slots with
    | none => simp [requireCall, bind, Except.bind, Except.map]
    | some initial =>
      have initialRep := seed_exact seen laws initial
      have mapped := walk_exact seen laws code calls inputs (sourceWord inputs.subject)
        ⟨initial, seed seen initial, 0, 0, 0⟩ initialRep.1
      simpa only [ran, requireCall, bind, Except.bind, LiveRunning.project, RustNfaMatch.initial,
        initialRep.2] using mapped
  · simp [forwards, Except.map]

def raw {T : Type} (seen : Calls T) (inputs : Invocation) : Option MatchReport.RawResult :=
  (execute seen pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs).toOption.map
    (fun result => result.report.raw)

theorem raw_exact {T : Type} (seen : Calls T) (laws : Laws seen) (inputs : Invocation) :
    raw seen inputs = defaultRaw inputs := by
  have projection := (execute_exact seen laws pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs).1
  unfold raw defaultRaw
  rw [← projection]
  cases execute seen pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs <;> rfl

end RegexRel.MatchRelC3Seen
