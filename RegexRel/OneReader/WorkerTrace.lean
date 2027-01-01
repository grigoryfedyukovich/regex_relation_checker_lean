import RegexRel.OneReader.WorkerSpec

/-! Audit every elapsed sample and drop. The prefix contains precisely
one poll and one retired subset per completed transition. A state-limit
transition charges the candidate without committing it. A timeout polls
without charging any transition. No clock monotonicity is required. -/
namespace RegexRel.OneReader.TimedWorker

inductive Event where
  | elapsed (nanos : Nat)
  | drop (slot : Nat)
  | unknown
  deriving DecidableEq, Repr

def classify : Val → Event
  | .node "elapsed" [.nat n] => .elapsed n
  | .node "drop" [.nat i,_] => .drop i
  | _ => .unknown

def schedule (a : Args) : Nat → List Event
  | 0 => []
  | n+1 => schedule a n ++ [.elapsed (a.nanos n), .drop 7]

def expired (a : Args) (i : Nat) := a.deadline * 1000000 ≤ a.nanos i

def onTime (a : Args) (n : Nat) := ∀ i < n, ¬ expired a i

structure Prefix (a : Args) (word : List Char) (s : State) : Prop where
  paid : s.generated = s.reads
  size : s.reads + word.length = a.subject.toList.length
  events : s.trace.map classify = schedule a s.reads
  before : onTime a s.reads
  unique : s.seen.Nodup
  member : s.subset ∈ s.seen
  bounded : s.seen.length ≤ max 1 a.cap
  visits : s.seen.length ≤ s.reads + 1

theorem prefix_start (a : Args) (key : Key) : Prefix a a.subject.toList (initial key) := by
  constructor <;> simp [initial, schedule, onTime]

theorem Prefix.advance {a : Args} {s : State} {c : Char} {cs : List Char}
    (p : Prefix a (c::cs) s) (next : Key) (early : ¬ expired a s.reads)
    (ok : ¬ (next ∉ s.seen ∧ a.cap ≤ s.seen.length)) :
    Prefix a cs (advanceState (charge (poll a s)) next) := by
  have size := p.size
  rw [List.length_cons] at size
  have more : onTime a (s.reads+1) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact p.before i lt
    · exact eq ▸ early
  have visits := p.visits
  have bounded := p.bounded
  by_cases seen : next ∈ s.seen
  · constructor <;>
      simp [advanceState,charge,poll,seen,p.paid,p.events,schedule,elapsedEvent,
        dropEvent,classify,more,p.unique,bounded] <;> omega
  · have fits : s.seen.length < a.cap := Nat.lt_of_not_le (fun h => ok ⟨seen,h⟩)
    constructor <;>
      simp [advanceState,charge,poll,seen,p.paid,p.events,schedule,elapsedEvent,
        dropEvent,classify,more,p.unique] <;> omega

def tailEvents (a : Args) (n : Nat) : List Event :=
  [.elapsed (a.nanos n),.drop 8,.drop 7]

/-- Ordered, exhaustive alternatives. n counts committed steps. A terminal
sample is distinct from the poll which may have stopped the loop. -/
inductive EndSchedule (a : Args) (o : Output) (n : Nat) : Prop where
  | complete (consumed : n = a.subject.toList.length)
      (code : o.report.code = .found ∨ o.report.code = .exhausted)
      (generated : o.report.generated = n) (reads : o.reads = n+1)
      (events : o.trace.map classify = schedule a n ++ tailEvents a n)
  | timeout (remaining : n < a.subject.toList.length)
      (deadline : expired a n) (code : o.report.code = .timeout)
      (generated : o.report.generated = n) (reads : o.reads = n+2)
      (events : o.trace.map classify = schedule a n ++
        [.elapsed (a.nanos n)] ++ tailEvents a (n+1))
  | limit (remaining : n < a.subject.toList.length) (early : ¬expired a n)
      (full : a.cap ≤ o.report.visited) (code : o.report.code = .limit)
      (generated : o.report.generated = n+1) (reads : o.reads = n+2)
      (events : o.trace.map classify = schedule a n ++
        [.elapsed (a.nanos n), .elapsed (a.nanos (n+1)), .drop 37, .drop 8, .drop 7])

structure Audit (a : Args) (o : Output) : Prop where
  bounded : o.report.visited ≤ max 1 a.cap
  terminal : o.report.analysis = a.nanos (o.reads - 1) / 1000000
  path : ∃ n, onTime a n ∧ o.report.visited ≤ n+1 ∧ EndSchedule a o n

private theorem audit_final (a : Args) (s : State) (p : Prefix a [] s)
    (status : MatchReport.Code) (w r : Option String)
    (code : status = .found ∨ status = .exhausted) :
    Audit a (finish a s status w r []) := by
  refine ⟨p.bounded, rfl, s.reads, p.before, p.visits, .complete ?_ code p.paid rfl ?_⟩
  · simpa using p.size
  · simp [finish, p.events, elapsedEvent, dropEvent, classify, tailEvents]

private theorem audit_loop (m : Ops) (a : Args) (cs : List Char) (s : State) (o : Output)
    (p : Prefix a cs s) (ran : loop m a cs s = some o) : Audit a o := by
  induction cs generalizing s with
  | nil =>
    cases h : m.accept s.subset with
    | none => simp [loop,final,h] at ran
    | some b =>
      cases b <;> simp [loop,final,h] at ran <;> subst o
      · exact audit_final a s p _ _ _ (.inr rfl)
      · exact audit_final a s p _ _ _ (.inl rfl)
  | cons c cs ih =>
    have size := p.size
    rw [List.length_cons] at size
    have left : s.reads < a.subject.toList.length := by omega
    by_cases late : a.deadline * 1000000 ≤ a.nanos s.reads
    · simp [loop,late] at ran
      subst o
      refine ⟨p.bounded,rfl,s.reads,p.before,p.visits,.timeout left late rfl p.paid rfl ?_⟩
      simp [timeout,finish,poll,p.events,elapsedEvent,dropEvent,classify,tailEvents]
    by_cases overflow : 18446744073709551616 ≤ s.generated+1
    · simp [loop,late,overflow] at ran
    cases step : m.step s.subset c with
    | none => simp [loop,late,overflow,step] at ran
    | some next =>
      by_cases denied : next ∉ s.seen ∧ a.cap ≤ s.seen.length
      · simp [loop,late,overflow,step,denied.1,denied.2] at ran
        subst o
        refine ⟨p.bounded,rfl,s.reads,p.before,p.visits,
          .limit left late denied.2 rfl (congrArg Nat.succ p.paid) rfl ?_⟩
        simp [limit,finish,charge,poll,p.events,elapsedEvent,dropEvent,classify]
      · apply ih _ (p.advance next late denied)
        simpa only [loop, ite_eq_right late, ite_eq_right overflow, step, Option.bind_some,
          bind, Option.bind, ite_eq_right denied] using ran

theorem execute_audit {m : Ops} {a : Args} {o : Output} (ran : execute m a = some o) :
    Audit a o := by
  obtain ⟨key,_,loopRan⟩ := Option.bind_eq_some_iff.mp ran
  exact audit_loop _ _ _ _ _ (prefix_start a key) loopRan

def sample : Event → Option Nat
  | .elapsed n => some n
  | _ => none

def retired : Event → Option Nat
  | .drop i => some i
  | _ => none

theorem schedule_samples (a : Args) (n : Nat) :
    (schedule a n).filterMap sample = (List.range n).map a.nanos := by
  induction n with
  | zero => rfl
  | succ n ih => simp [schedule, sample, ih, List.range_succ]

theorem schedule_drops (a : Args) (n : Nat) :
    (schedule a n).filterMap retired = List.replicate n 7 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [schedule, List.filterMap_append, ih, List.replicate_succ']
    rfl

theorem Audit.samples {a : Args} {o : Output} (h : Audit a o) :
    (o.trace.map classify).filterMap sample = (List.range o.reads).map a.nanos := by
  obtain ⟨n,_,_,ending⟩ := h.path
  cases ending with
  | complete _ _ _ reads events | timeout _ _ _ _ reads events | limit _ _ _ _ _ reads events =>
    rw [events,reads]
    simp [tailEvents, sample, schedule_samples, List.range_succ]

theorem Audit.drops {a : Args} {o : Output} (h : Audit a o) :
    (o.trace.map classify).filterMap retired =
      if o.report.code = .limit then List.replicate (o.report.generated - 1) 7 ++ [37,8,7]
      else List.replicate o.report.generated 7 ++ [8,7] := by
  obtain ⟨n,_,_,ending⟩ := h.path
  cases ending with
  | complete _ code gen _ events =>
    rcases code with h | h <;> simp [events,h,gen,tailEvents,schedule_drops,retired] <;> rfl
  | timeout _ _ code gen _ events | limit _ _ _ code gen _ events =>
    simp [events,code,gen,tailEvents,schedule_drops,retired]; rfl

/-- Only a poll can cause a timeout. The publication sample may overshoot
the deadline, even on successful completion. -/
theorem Audit.timeout_iff {a : Args} {o : Output} (h : Audit a o) :
    o.report.code = .timeout ↔ ∃ i < o.reads - 1, expired a i := by
  obtain ⟨n,early,_,ending⟩ := h.path
  cases ending with
  | complete _ code _ reads _ =>
    constructor
    · rcases code with h | h <;> simp [h]
    · rintro ⟨i,lt,late⟩
      exact False.elim (early i (by omega) late)
  | timeout _ late code _ reads _ => exact ⟨fun _ => ⟨n,by omega,late⟩,fun _ => code⟩
  | limit _ ok _ code _ reads _ =>
    constructor
    · simp [code]
    · rintro ⟨i,lt,late⟩
      by_cases eq : i = n
      · exact False.elim (ok (eq ▸ late))
      · exact False.elim (early i (by omega) late)

theorem Audit.cost {a : Args} {o : Output} (h : Audit a o) :
    o.report.generated ≤ a.subject.toList.length ∧ o.reads ≤ a.subject.toList.length + 1 ∧
    o.reads = o.report.generated + (if o.report.code = .timeout then 2 else 1) := by
  obtain ⟨n,_,_,ending⟩ := h.path
  cases ending with
  | complete _ code _ _ _ =>
    rcases code with h | h <;> rw [h] <;> simp <;> omega
  | timeout _ _ code _ _ _ | limit _ _ _ code _ _ _ =>
    rw [code]; simp; omega

end RegexRel.OneReader.TimedWorker
