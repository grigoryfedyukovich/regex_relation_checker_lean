module

public import RegexRel.SourceRelation.Rendering
public import RegexRel.SourceMatch.Trust.Timings

/-! One stream of absolute monotonic nanosecond reads for the ordinary
successfully prepared, forward Automata route. Origins and elapsed reads
are distinct events, with a backend terminal read after the last guard.
A witness introduces extraction and successful validation spans. Rendering
measures the initial formatter call and finishes before the total refresh,
timing patches and final write. The Rust Instant origin, Duration
representation and successful converter/formatter calls are service
contracts. Parse failures, unsupported replies, invalid witnesses, and
failing formatters have different timing paths. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Clock

open RustSearchMachine (Query)
open RustSearchDriver (Report Stop)
open RustSearchExpand (ObservationSupply)

inductive GuardSite where
  | head | edge
  deriving DecidableEq, Repr

inductive Site where
  | parseStart | parseEnd | buildStart | buildEnd | searchStart
  | poll (guard : GuardSite)
  | stoppedEnd | foundEnd
  | extractStart | extractEnd | validateStart | validateEnd
  | renderStart | renderEnd
  deriving DecidableEq, Repr

structure Event where
  site : Site
  ticks : Nat
  deriving DecidableEq, Repr

structure Span where
  origin : Nat
  read : Nat
  deriving DecidableEq, Repr

def millis (origin read : Nat) : Nat := (read - origin) / 1000000

def Span.millis (s : Span) : Nat := Clock.millis s.origin s.read

structure Prefix where
  parsing : Span
  building : Span
  searchOrigin : Nat
  deriving DecidableEq, Repr

structure Poll where
  site : GuardSite
  ticks : Nat
  deriving DecidableEq, Repr

structure WitnessSpans where
  extract : Span
  validate : Span
  deriving DecidableEq, Repr

structure Terminal where
  backendRead : Nat
  witness : Option WitnessSpans
  render : Span
  deriving DecidableEq, Repr

structure Trace where
  frontend : Prefix
  polls : List Poll
  terminal : Terminal
  deriving DecidableEq, Repr

def Prefix.events (frontend : Prefix) : List Event :=
  [⟨.parseStart, frontend.parsing.origin⟩, ⟨.parseEnd, frontend.parsing.read⟩,
   ⟨.buildStart, frontend.building.origin⟩, ⟨.buildEnd, frontend.building.read⟩,
   ⟨.searchStart, frontend.searchOrigin⟩]

def Poll.event (poll : Poll) : Event := ⟨.poll poll.site, poll.ticks⟩

def witnessEvents : Option WitnessSpans → List Event
  | none => []
  | some spans =>
    [⟨.extractStart, spans.extract.origin⟩, ⟨.extractEnd, spans.extract.read⟩,
     ⟨.validateStart, spans.validate.origin⟩, ⟨.validateEnd, spans.validate.read⟩]

def Terminal.events (terminal : Terminal) : List Event :=
  ⟨(if terminal.witness.isSome then .foundEnd else .stoppedEnd), terminal.backendRead⟩ ::
    witnessEvents terminal.witness ++
      [⟨.renderStart, terminal.render.origin⟩, ⟨.renderEnd, terminal.render.read⟩]

def Trace.events (trace : Trace) : List Event :=
  trace.frontend.events ++ trace.polls.map Poll.event ++ trace.terminal.events

def Trace.phases (trace : Trace) : MatchJSON.Phases where
  parse := trace.frontend.parsing.millis
  build := trace.frontend.building.millis
  backend := millis trace.frontend.searchOrigin trace.terminal.backendRead
  extract := (trace.terminal.witness.map (·.extract.millis)).getD 0
  validate := (trace.terminal.witness.map (·.validate.millis)).getD 0

def Trace.rendering (trace : Trace) : Nat := trace.terminal.render.millis

def Trace.total (trace : Trace) : Nat := MatchJSON.sum trace.phases trace.rendering

def Trace.valid (trace : Trace) : Bool :=
  decide ((trace.events.map Event.ticks).Pairwise (· ≤ ·)) &&
    decide (trace.total < 2 ^ 128)

def supply (origin : Nat) (polls : List Poll) : ObservationSupply := fun index =>
  match polls[index]? with
  | none => 0
  | some poll => millis origin poll.ticks

def Trace.clock (trace : Trace) : ObservationSupply := supply trace.frontend.searchOrigin trace.polls

def readEvent (expected : Site) : List Event → Option (Nat × List Event)
  | [] => none
  | event :: rest => if event.site == expected then some (event.ticks, rest) else none

def readSpan (first last : Site) (events : List Event) : Option (Span × List Event) := do
  let (origin, afterOrigin) ← readEvent first events
  let (observed, afterRead) ← readEvent last afterOrigin
  pure (⟨origin, observed⟩, afterRead)

def readPrefix (events : List Event) : Option (Prefix × List Event) := do
  let (parsing, afterParse) ← readSpan .parseStart .parseEnd events
  let (building, afterBuild) ← readSpan .buildStart .buildEnd afterParse
  let (origin, remaining) ← readEvent .searchStart afterBuild
  pure (⟨parsing, building, origin⟩, remaining)

def readPolls : List Event → List Poll × List Event
  | ⟨.poll kind, ticks⟩ :: rest =>
    let (polls, remaining) := readPolls rest
    (⟨kind, ticks⟩ :: polls, remaining)
  | rest => ([], rest)

def readWitness (found : Bool) (events : List Event) : Option (Option WitnessSpans × List Event) :=
  if found then do
    let (extract, afterExtract) ← readSpan .extractStart .extractEnd events
    let (validate, afterValidate) ← readSpan .validateStart .validateEnd afterExtract
    pure (some ⟨extract, validate⟩, afterValidate)
  else some (none, events)

def readTerminal (found : Bool) (events : List Event) : Option (Terminal × List Event) := do
  let (backendRead, afterBackend) ← readEvent (if found then .foundEnd else .stoppedEnd) events
  let (witness, afterWitness) ← readWitness found afterBackend
  let (render, remaining) ← readSpan .renderStart .renderEnd afterWitness
  pure (⟨backendRead, witness, render⟩, remaining)

def Stop.hasWitness : Stop → Bool
  | .found _ => true
  | _ => false

structure Result (query : Query) where
  worker : Report query
  trace : Trace
  remaining : List Event

/-- Use one event prefix to supply deadline polls and recover timings. Validate
that the report consumed every declared poll, then consume its actual
terminal-read shape. Remaining events are left for the caller. -/
def run {query : Query} (events : List Event)
    (worker : ObservationSupply → Option (Report query)) : Option (Result query) := do
  let (frontend, afterPrefix) ← readPrefix events
  let (polls, afterPolls) := readPolls afterPrefix
  let report ← worker (supply frontend.searchOrigin polls)
  guard (report.after.observations == polls.length)
  let (terminal, remaining) ← readTerminal (Stop.hasWitness report.reason) afterPolls
  let trace : Trace := ⟨frontend, polls, terminal⟩
  guard trace.valid
  pure ⟨report, trace, remaining⟩

theorem deadline_iff_ticks (deadline origin observed : Nat) :
    deadline ≤ millis origin observed ↔ deadline * 1000000 ≤ observed - origin := by
  exact Nat.le_div_iff_mul_le (by decide)

theorem poll_observation (trace : Trace) (index : Nat) (poll : Poll)
    (read : trace.polls[index]? = some poll) :
    trace.clock index = millis trace.frontend.searchOrigin poll.ticks := by
  simp [Trace.clock, supply, read]

theorem poll_at_deadline (trace : Trace) (index deadline : Nat) (poll : Poll)
    (read : trace.polls[index]? = some poll)
    (exactTick : poll.ticks - trace.frontend.searchOrigin = deadline * 1000000) :
    deadline ≤ trace.clock index := by
  rw [poll_observation trace index poll read, deadline_iff_ticks, exactTick]

theorem readPrefix_events (frontend : Prefix) (tail : List Event) :
    readPrefix (frontend.events ++ tail) = some (frontend, tail) := by
  cases frontend with
  | mk parsing building origin => cases parsing; cases building; rfl

theorem readTerminal_events (terminal : Terminal) (tail : List Event) :
    readTerminal terminal.witness.isSome (terminal.events ++ tail) = some (terminal, tail) := by
  cases terminal with
  | mk backend witness render =>
    cases render
    cases witness with
    | none => rfl
    | some spans =>
      cases spans with
      | mk extract validate => cases extract; cases validate; rfl

theorem readPolls_events (polls : List Poll) (terminal : Terminal) (tail : List Event) :
    readPolls (polls.map Poll.event ++ terminal.events ++ tail) = (polls, terminal.events ++ tail) := by
  induction polls with
  | nil =>
    cases terminal with
    | mk backend witness render => cases witness <;> rfl
  | cons poll rest ih =>
    cases poll
    simp only [List.map_cons, List.cons_append, Poll.event, readPolls, ih]

/-- Each measured duration and the deadline observations come from the
same ordered events. Suffix events do not affect the report or timings. -/
theorem phase_trace_agrees {query : Query} (trace : Trace) (remaining : List Event)
    (worker : ObservationSupply → Option (Report query)) (report : Report query)
    (computed : worker trace.clock = some report)
    (count : report.after.observations = trace.polls.length)
    (branch : Stop.hasWitness report.reason = trace.terminal.witness.isSome)
    (valid : trace.valid = true) :
    run (trace.events ++ remaining) worker = some ⟨report, trace, remaining⟩ := by
  have read : readPrefix (trace.events ++ remaining) =
      some (trace.frontend, trace.polls.map Poll.event ++ trace.terminal.events ++ remaining) := by
    rw [Trace.events, List.append_assoc, List.append_assoc, readPrefix_events, List.append_assoc]
  have workerRead := computed
  unfold Trace.clock at workerRead
  unfold run
  rw [read]
  simp only [Bind.bind, Option.bind, readPolls_events, workerRead, count, guard,
    branch, readTerminal_events]
  cases trace
  simp [valid]

theorem readEvent_exact {site : Site} {events tail : List Event} {ticks : Nat}
    (read : readEvent site events = some (ticks, tail)) :
    events = ⟨site, ticks⟩ :: tail := by
  cases events with
  | nil => contradiction
  | cons event rest =>
    obtain ⟨actual, value⟩ := event
    by_cases equal : actual = site
    · subst actual
      simp [readEvent] at read
      obtain ⟨rfl, rfl⟩ := read
      rfl
    · simp [readEvent, beq_iff_eq, equal] at read

theorem readSpan_exact {first last : Site} {events tail : List Event} {span : Span}
    (read : readSpan first last events = some (span, tail)) :
    events = ⟨first, span.origin⟩ :: ⟨last, span.read⟩ :: tail := by
  unfold readSpan at read
  obtain ⟨⟨origin, afterOrigin⟩, atOrigin, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨observed, afterRead⟩, atRead, read⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj read
  rw [readEvent_exact atOrigin, readEvent_exact atRead]

theorem readPrefix_exact {events tail : List Event} {frontend : Prefix}
    (read : readPrefix events = some (frontend, tail)) :
    events = frontend.events ++ tail := by
  unfold readPrefix at read
  obtain ⟨⟨parsing, afterParse⟩, parse, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨building, afterBuild⟩, build, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨origin, remaining⟩, search, read⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj read
  rw [readSpan_exact parse, readSpan_exact build, readEvent_exact search]
  rfl

theorem readPolls_exact (events : List Event) :
    events = (readPolls events).1.map Poll.event ++ (readPolls events).2 := by
  induction events with
  | nil => rfl
  | cons event tail ih =>
    obtain ⟨site, tick⟩ := event
    cases site <;> try rfl
    unfold readPolls
    simp only [List.map_cons, List.cons_append, Poll.event]
    rw [← ih]

theorem readWitness_exact {found : Bool} {events tail : List Event} {witness : Option WitnessSpans}
    (read : readWitness found events = some (witness, tail)) :
    found = witness.isSome ∧
    events = witnessEvents witness ++ tail := by
  cases found with
  | false =>
    cases Option.some.inj read
    exact ⟨rfl, rfl⟩
  | true =>
    change (readSpan .extractStart .extractEnd events >>= _) = _ at read
    obtain ⟨⟨extract, afterExtract⟩, extracted, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨validate, afterValidate⟩, validated, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    exact ⟨rfl, by rw [readSpan_exact extracted, readSpan_exact validated]; rfl⟩

theorem readTerminal_exact {found : Bool} {events tail : List Event} {terminal : Terminal}
    (read : readTerminal found events = some (terminal, tail)) :
    found = terminal.witness.isSome ∧ events = terminal.events ++ tail := by
  unfold readTerminal at read
  obtain ⟨⟨backend, afterBackend⟩, backendRead, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨witness, afterWitness⟩, witnessRead, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨render, remaining⟩, renderRead, read⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj read
  obtain ⟨foundExact, witnessExact⟩ := readWitness_exact witnessRead
  refine ⟨foundExact, ?_⟩
  rw [readEvent_exact backendRead, witnessExact, readSpan_exact renderRead, foundExact]
  cases witness <;> rfl

theorem run_exact {query : Query} {events : List Event}
    {worker : ObservationSupply → Option (Report query)} {result : Result query}
    (ran : run events worker = some result) :
    events = result.trace.events ++ result.remaining ∧
    worker result.trace.clock = some result.worker ∧
    result.worker.after.observations = result.trace.polls.length ∧
    Stop.hasWitness result.worker.reason = result.trace.terminal.witness.isSome ∧
    result.trace.valid = true := by
  unfold run at ran
  cases hp : readPrefix events with
  | none => simp [hp] at ran
  | some parsed =>
    obtain ⟨frontend, afterPrefix⟩ := parsed
    cases hps : readPolls afterPrefix with
    | mk polls afterPolls =>
      cases hw : worker (supply frontend.searchOrigin polls) with
      | none => simp [hp, hps, hw] at ran
      | some report =>
        by_cases count : report.after.observations = polls.length
        · cases ht : readTerminal (Stop.hasWitness report.reason) afterPolls with
          | none => simp [hp, hps, hw, count, ht, guard] at ran
          | some ended =>
            obtain ⟨terminal, remaining⟩ := ended
            let trace : Trace := ⟨frontend, polls, terminal⟩
            by_cases valid : trace.valid = true
            · have equal : some (Result.mk report trace remaining) = some result := by
                simpa [hp, hps, hw, count, ht, guard, ← show trace = ⟨frontend, polls, terminal⟩ from rfl,
                  valid] using ran
              obtain rfl := Option.some.inj equal
              obtain ⟨branch, terminalInput⟩ := readTerminal_exact ht
              have suffix : afterPrefix = polls.map Poll.event ++ afterPolls := by
                simpa [hps] using readPolls_exact afterPrefix
              refine ⟨?_, hw, count, branch, valid⟩
              rw [readPrefix_exact hp, suffix, terminalInput]
              simp [trace, Trace.events, List.append_assoc]
            · simp [hp, hps, hw, count, ht, guard, ← show trace = ⟨frontend, polls, terminal⟩ from rfl,
                valid] at ran
        · simp [hp, hps, hw, count, guard] at ran

theorem valid_clock (trace : Trace) (h : trace.valid = true) :
    (trace.events.map Event.ticks).Pairwise (· ≤ ·) ∧ MatchJSON.Fits128 trace.phases trace.rendering := by
  obtain ⟨ordered, fit⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true ordered, ?_⟩
  change trace.total < 2 ^ 128
  exact of_decide_eq_true fit

theorem changed_unread_suffix {query : Query} (trace : Trace) (first second : List Event)
    (worker : ObservationSupply → Option (Report query)) (report : Report query)
    (computed : worker trace.clock = some report)
    (count : report.after.observations = trace.polls.length)
    (branch : Stop.hasWitness report.reason = trace.terminal.witness.isSome)
    (valid : trace.valid = true) :
    (run (trace.events ++ first) worker).map (fun result => (result.worker, result.trace)) =
      (run (trace.events ++ second) worker).map (fun result => (result.worker, result.trace)) := by
  rw [phase_trace_agrees _ first _ _ computed count branch valid,
    phase_trace_agrees _ second _ _ computed count branch valid]
  rfl

theorem no_witness_phases (trace : Trace) (absent : trace.terminal.witness = none) :
    trace.phases.extract = 0 ∧ trace.phases.validate = 0 := by
  simp [Trace.phases, absent]

theorem rendering_refresh (trace : Trace) (request : RelationModel.Request)
    (settings : MatchJSON.Settings) (prepared : RegexAbsenceCertificate.Prepared)
    (report : RustNfaBackend.BackendReport) :
    MatchJSON.finalize trace.phases 0 trace.rendering
      (Rendering.prettyJSON request settings prepared report trace.phases 0) =
      some (Rendering.prettyJSON request settings prepared report trace.phases trace.rendering) :=
  Rendering.refreshed request settings prepared report trace.phases 0 trace.rendering

/-- Connect the trace's final total to the five checked u128 additions in
the admitted refresh_total body. The previous total is ignored by the body. -/
theorem checked_refresh_total {rows : List String} (cert : SourceMatch.Trust.TimingCertificate rows)
    (trace : Trace) (valid : trace.valid = true) (previous : Nat) :
    SourceMatch.Trust.refreshFromTimings cert trace.phases trace.rendering previous = some trace.total := by
  have fits := (valid_clock trace valid).2
  rw [SourceMatch.Trust.certified_refresh_service, MatchRelA4ReportLeaves.refresh_total_exact]
  exact ite_eq_left fits

namespace Controls

def timedStop : Trace :=
  ⟨⟨⟨100000, 1100000⟩, ⟨1300000, 3500000⟩, 3620000⟩,
    [⟨.head, 4620000⟩, ⟨.edge, 5620000⟩], ⟨6820000, none, ⟨7110000, 10220000⟩⟩⟩

theorem elapsed_is_rounded_after_subtraction :
    millis 950000 1040000 = 0 := rfl

theorem head_and_edge_read_from_search_origin :
    timedStop.clock 0 = 1 ∧ timedStop.clock 1 = 2 := ⟨rfl, rfl⟩

theorem shifted_origin_changes_edge_deadline :
    ({timedStop with frontend := {timedStop.frontend with searchOrigin := 3620001}} : Trace).clock 1 = 1 := rfl

theorem terminal_read_and_refresh :
    timedStop.phases.backend = 3 ∧ timedStop.rendering = 3 ∧ timedStop.total = 9 := ⟨rfl, rfl, rfl⟩

theorem missing_terminal_rejected :
    readTerminal false [⟨.renderStart, 7110000⟩, ⟨.renderEnd, 10220000⟩] = none := rfl

end Controls

end RegexRel.SourceRelation.Checked.Clock
