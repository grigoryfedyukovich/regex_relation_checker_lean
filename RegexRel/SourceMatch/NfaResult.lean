module

public import RegexRel.SourceMatch.NfaExecution
public import RegexRel.SourceMatch.TimedAccounting
public import RegexRel.SourceMatch.SeenBounds

/-!
# Pinned timed NFA execution and independent validation

This boundary takes an already compiled graph and the original UTF-8
subject. There is no parser, configuration selection or publication step.
The named frontend interprets the admitted bodies and external primitives.
The allocation envelope is per object and assumes successful services.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustNfaArena (Resources NfaWF edgeCount interpret)
open RustPublicParsedMatch (sourceWord)
open MatchRelC3Timed (Invocation)
open MatchSource (clock nanos)
open NfaPin (Files sourceWorker validate)
open NfaProfile (Fit Definite Unknown Runs)

/-- Independent entry conditions. The table stride is a service bound
including its metadata. Physical availability, simultaneous lifetimes,
platform layout and progress of the library calls are external. -/
structure Platform (rs : Resources) (x : Invocation) (stride : Nat) : Prop where
  wf : NfaWF rs x.graph
  slots : x.graph.states.length ≤ x.slots
  plan : MatchRelC1NfaResource.PlanLayouts x.graph.states.length (edgeCount x.graph.states)
  bytes : x.subject.utf8ByteSize < 2^63
  table : Seen.Fits stride x
  cap : x.cap < 2^64
  deadline : x.deadlineMs < 2^64
  duration : ∀ i ≤ x.subject.length, nanos x.samples i < 2^64 * 1000000000

variable {files : Files} {p : MatchRelA1MirDecode.Lookup} {f : Service} {mem : Edges.Memory}
  {rs : Resources} {x : Invocation} {stride : Nat}

structure NfaEvidence (files : Files) (f : Service) (mem : Edges.Memory) (hash : Seen.Hash)
    (x : Invocation) (stride : Nat) (r : RustNfaMatch.Report)
    (out : Timed.Output Seen.Table) (o : MatchRelA4.Observation) : Prop where
  storage : Graph.Represented x.graph x.subject
  growth : Seen.GrowthSafe hash (Edges.methods f mem) x stride
  executed : sourceWorker files f mem hash x = some (.ok out)
  lowered : NfaPin.translated files.mir (Seen.calls hash) (Seen.laws hash) (Edges.methods f mem) x =
    some (.ok (out.live.project (Seen.laws hash)))
  model : Runs x r
  exactStop : NfaProfile.Exact x r
  timed : Timed.Correct (Seen.laws hash) x 0 r out
  services : SeenClock x hash r out
  insertions : out.live.report.visitedStates = 1 + (out.trace.filterMap Timed.Action.installed).length
  refusal : ∀ key, r.stop = .stateLimit key →
    key ∉ Seen.project out.live.state.seen ∧ x.cap ≤ out.live.report.visitedStates
  tape : ∃ tape : Clock.Reads r.polls, tape.Agrees x.samples ∧
    out.trace.flatMap Timed.Action.reads = tape.events ∧
    ∀ t : MatchSource.Samples, tape.Agrees t →
      sourceWorker files f mem hash {x with samples := t} = some (.ok out)
  validation : validate files f mem x.graph x.slots x.subject =
    some (Validator.record x.subject 0 (sourceWord x.subject) o)
  reason : ∃ initial, Epsilon.start x.graph x.slots = some initial ∧
    MatchRelA4.Reason x.graph x.slots (sourceWord x.subject) initial o
  cursor : Validator.Observed x.subject o
  agrees : ∀ answer, r.stop = .decided answer → o.exit.bit = answer

/-- No worker, validation, method-equivalence or successful execution
premise. The key path in Fit is computed without polling or charging. -/
theorem timed_nfa_source_iff (pin : NfaPin.load files = some p)
    (valid : Service.Valid f) (rep : Edges.Represents mem x.graph)
    (platform : Platform rs x stride) (hash : Seen.Hash) :
    ∃ r out o, NfaEvidence files f mem hash x stride r out o ∧
      let member := sourceWord x.subject ∈ (interpret x.graph platform.wf).toMathlib.accepts
      (o.exit.bit = true ↔ member) ∧
      (Definite out.live.report ↔ Fit x) ∧
      (out.live.report.status = .found ↔ Fit x ∧ member) ∧
      (out.live.report.status = .exhausted ↔ Fit x ∧ ¬ member) ∧
      (Unknown out.live.report ↔ ¬ Fit x) := by
  obtain ⟨linked, agree⟩ := NfaPin.methods_linked pin valid rep x.slots
  have wf := platform.wf
  have room := platform.slots
  obtain ⟨r, out, ran, body, correct, clocked⟩ :=
    service_execution hash _ x wf room agree platform.bytes platform.deadline platform.duration
  obtain ⟨o, ⟨obs, _, member, reason, cursor⟩, _⟩ :=
    matches_source_trace pin valid rep wf room x.subject
  have width := (MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject).trans_lt
    (platform.bytes.trans (by decide : 2^63 < 2^64))
  have exactStop := NfaProfile.exact_stop wf room (r := r) ran
  have accounting := Timed.seen_accounting body correct
  refine ⟨r, out, o, ⟨Graph.represent wf platform.plan platform.bytes,
    Seen.growth_safe _ _ _ _ platform.table, ?_, ?_, ran, exactStop, correct, clocked,
    accounting.1, accounting.2.2, NfaPin.source_replay pin body correct clocked,
    obs, reason, cursor, fun _ h => NfaProfile.agrees_on_decision wf room ran member h⟩, member, ?_⟩
  · rw [sourceWorker, linked, Option.map_some, body]
  · rw [NfaPin.timed_body_exact (NfaPin.load_iff.mp pin).2.2.2.1 _ _ _ _ wf room agree width, body]
    rfl
  · rw [correct.observations.1]
    exact NfaProfile.verdict wf room ran exactStop _

/-- Concrete label representation and a terminating binary-search service
for either layout. No graph-index, table contents or label-result oracle. -/
theorem timed_nfa_concrete (pin : NfaPin.load files = some p) (platform : Platform rs x stride)
    (hash : Seen.Hash) (swapped : Bool) :
    ∃ r out o, NfaEvidence files binary (Edges.packed swapped) hash x stride r out o ∧
      NfaProfile.Verdict x
        (sourceWord x.subject ∈ (interpret x.graph platform.wf).toMathlib.accepts) out.live.report := by
  obtain ⟨r, out, o, evidence, _, verdict⟩ :=
    timed_nfa_source_iff pin binary_valid (Edges.packed_valid platform.wf swapped) platform hash
  exact ⟨r, out, o, evidence, verdict⟩

end RegexRel.SourceMatch
